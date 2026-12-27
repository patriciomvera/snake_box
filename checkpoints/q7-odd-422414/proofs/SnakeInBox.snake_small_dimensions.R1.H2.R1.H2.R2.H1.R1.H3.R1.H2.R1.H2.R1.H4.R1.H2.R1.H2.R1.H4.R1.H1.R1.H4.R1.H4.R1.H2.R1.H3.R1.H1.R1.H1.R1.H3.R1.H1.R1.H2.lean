import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2577892 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 319523) (lf 1876173) (lf 9150634525732254580904)) (node (node (lf 95118293082253) (lf 16912769148) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 114912858267791) (lf 112434676557187076642734132)) (node (node (lf 10182981059645553156114) (lf 126457662455886) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622741) (lf 14564253847) (lf 3522841)) (node (lf 120407060603027) (lf 846779546229620890) (lf 139103322218709) (lf 3342691))) (node (node (node (lf 9597689991) (lf 123155772080156) (lf 9597689991) (lf 9597689991)) (lf 1876141) (lf 7047028745) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 105565599039546) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 132505178595533) (lf 1693419988130136120)) (node (node (lf 100615582834835) (lf 15033253984) (lf 100615582834835) (lf 100615582834835)) (lf 101717107859607) (lf 16711885013) (lf 3244331)) (node (lf 1286173) (lf 106115557187741) (lf 1585320401054597152) (lf 3342709))) (node (node (node (lf 110511187370119) (lf 119857371365406) (lf 110511187370119) (lf 110511187370119)) (lf 3825541159) (lf 58829979639883) (lf 7583965233)) (node (node (lf 97316511015053) (lf 119859653066816) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607913) (lf 8855378520966094717072) (lf 138554707230906)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 1794139) (lf 3375425)) (node (lf 990895282651824268) (lf 9298023808194401632412) (lf 1908965) (lf 3383707))) (node (node (node (lf 10403029131) (lf 13825064995) (lf 10403029131) (lf 10403029131)) (lf 10994736873683535806474) (lf 14027432139) (lf 1666395641519685682)) (node (node (lf 3422724115) (lf 1876163) (lf 3422724115) (lf 3422724115)) (lf 133603213631667) (lf 7852433491) (lf 3219847)) (node (lf 7969822186296669536392) (lf 9150449853405433594024) (lf 53332555817037) (lf 3244369)) (node (lf 18144022437905) (lf 614467) (lf 127008761233574) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 13893181639) (lf 7315742763)) (node (node (lf 918828891648401546) (lf 13087719478) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218125) (lf 114363102478478) (lf 134706483601589)) (node (node (lf 117108525670547) (lf 136353267253326) (lf 117108525670547) (lf 117108525670547)) (lf 16443154581) (lf 14497235094) (lf 3359007)) (node (lf 102815008776339) (lf 35738222026781) (lf 139103322218653) (lf 3359083))) (node (node (node (lf 10134610055) (lf 10469851164) (lf 10134610055) (lf 10134610055)) (lf 56628540153895) (lf 15638012103) (lf 925803)) (node (node (lf 113810124972175) (lf 119859250413626) (lf 113810124972175) (lf 113810124972175)) (lf 11879686289) (lf 114912858284177) (lf 136904835801273)) (node (node (lf 10671562903) (lf 138553498501216) (lf 10671562903) (lf 10671562903)) (lf 101167352037526) (lf 15101272217) (lf 3359031)) (node (lf 103914386186389) (lf 103916399599773) (lf 15101296848) (lf 3424633))) (node (node (node (lf 900812294115631238) (lf 10604068894) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653543) (lf 120410416455883) (lf 132506789224625)) (node (node (lf 114910844559503) (lf 12885770304) (lf 114910844559503) (lf 114910844559503)) (lf 1466419) (lf 63228026183699) (lf 1711436585662906428)) (node (node (lf 84122774184073) (lf 16107044970) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719513) (lf 1558296054712647706) (lf 3522881)) (node (lf 1288047087694561294) (lf 35738222010417) (lf 7047274595) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 1335397) (lf 11476787339) (lf 11476787339)) (lf 837764100167843978) (lf 14832771277) (lf 134706483716307)) (node (node (lf 10134659219) (lf 1597546) (lf 10134659219) (lf 10134659219)) (lf 8929061900174174208146) (lf 14832804051) (lf 3350935)) (node (lf 32437673631771) (lf 9150449853405299277976) (lf 68725987057749) (lf 3391835)) (node (lf 53328528793617) (lf 1663171) (lf 66527500509225) (lf 85772107743256)))) (node (node (node (node (lf 1597579) (lf 10940022812) (lf 1597579) (lf 1597579)) (lf 10773348927599370633250) (lf 15503843527) (lf 7181262891)) (node (node (lf 17043571204107) (lf 12214640694) (lf 17043571204107) (lf 17043571204107)) (lf 11879637135) (lf 53331750412365) (lf 139104664330421)) (node (node (lf 117110136348821) (lf 126458467762266) (lf 117110136348821) (lf 117110136348821)) (lf 31339772698647) (lf 1777753) (lf 3490079)) (node (lf 120409073901723) (lf 68723570860061) (lf 8265136760400524181660) (lf 3162479))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (lf 15503532199) (lf 14027399305) (lf 876623)) (node (node (lf 13892706443) (lf 12483117114) (lf 13892706443) (lf 13892706443)) (lf 16174686377) (lf 132506252353741) (lf 136904768684216)) (node (node (lf 100615985488019) (lf 1876074) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558569) (lf 136904298930389) (lf 3522871)) (node (lf 103914386137229) (lf 106115557073053) (lf 106993846205060452603936802) (lf 3187075))) (node (node (node (lf 2885787659) (lf 138549069316126) (lf 2885787659) (lf 2885787659)) (lf 11879653513) (lf 927853687049044106) (lf 132506990543024)) (node (node (lf 792713258540826760) (lf 138551351017536) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225610002451) (lf 16309199059) (lf 16980549853)) (node (node (lf 119307280507017) (lf 133057014022256) (lf 119307280507017) (lf 119307280507017)) (lf 106115288703129) (lf 14832853203) (lf 3227973)) (node (lf 10671571094) (lf 1441187618644951072) (lf 128108608643271) (lf 9664225296))) (node (node (node (lf 13624500363) (lf 868387) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 14832738445) (lf 1099011914909499570)) (node (node (lf 10403111059) (lf 16643981379) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 16443449557) (lf 3383707)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 68725987057693) (lf 3318163)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 132506789404841) (lf 102264782405656)))) (node (node (node (node (lf 1006706695) (lf 10469531676) (lf 1006706695) (lf 1006706695)) (lf 1417385) (lf 8486430125394151096454) (lf 110016382146554406048989228)) (node (node (lf 9961593089371192508422) (lf 131953610063926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11812552846) (lf 53331750363153) (lf 9298276040562678857908)) (node (node (lf 30238650343447) (lf 136354072559706) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501730326) (lf 53332287234073) (lf 3227941)) (node (lf 8043618172539944263826) (lf 68723570745373) (lf 1843297) (lf 3391859))) (node (node (node (lf 9740205152083120300038) (lf 105563719991326) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15503515783) (lf 8560262142083443769480) (lf 7584194665)) (node (node (lf 13892837519) (lf 138550948364346) (lf 13892837519) (lf 13892837519)) (lf 106114751766673) (lf 123709085524113) (lf 2072763)) (node (node (lf 10671546503) (lf 16643981413) (lf 10671546503) (lf 10671546503)) (lf 66524279136281) (lf 123709622395033) (lf 3506491)) (node (lf 990878240020267148) (lf 139100905906333) (lf 860261) (lf 3416479))) (node (node (node (lf 2885902347) (lf 12885426211) (lf 2885902347) (lf 2885902347)) (lf 15637749897) (lf 7315497035) (lf 64329148424243)) (node (node (lf 936845489248239752) (lf 14631329882) (lf 936845489248239752) (lf 936845489248239752)) (lf 100617462112403) (lf 14698569875) (lf 139104664527037)) (node (node (lf 119309428007049) (lf 138554706460786) (lf 119309428007049) (lf 119309428007049)) (lf 136902151184553) (lf 14698504347) (lf 3424585)) (node (lf 18144022470681) (lf 12953551032) (lf 127558852821190) (lf 123154966773776))) (node (node (node (lf 95117487743115) (lf 16241279011) (lf 95117487743115) (lf 95117487743115)) (lf 12684992683) (lf 5436465167) (lf 66528306159669)) (node (node (lf 14161240211) (lf 119860592590926) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 16443416725) (lf 3277077)) (node (lf 87421711769739) (lf 12685107371) (lf 123709890977949) (lf 3490145)) (node (lf 35736342700049) (lf 1679561) (lf 136905372803241) (lf 113259898847256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201415704) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 352291) (lf 1876181) (lf 9150666052578913616040)) (node (node (lf 112710479126669) (lf 102266795671606) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 113813078204559) (lf 139104933028083)) (node (node (lf 86321931657363) (lf 13825294414) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 14161600663) (lf 3391773)) (node (lf 102814874558603) (lf 1548349) (lf 123709890928797) (lf 3359079))) (node (node (node (lf 10134560903) (lf 10469810204) (lf 10134560903) (lf 10134560903)) (lf 1876149) (lf 99135754527527676485877768) (lf 1135039063399366828)) (node (node (lf 9731956871) (lf 12482797626) (lf 9731956871) (lf 9731956871)) (lf 35737416572945) (lf 114912858316945) (lf 1693419987324829752)) (node (node (lf 10268893331) (lf 131956428636256) (lf 10268893331) (lf 10268893331)) (lf 100617327796375) (lf 14564368537) (lf 3326251)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 123709890961617) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 123155906297886) (lf 92919001391241) (lf 92919001391241)) (lf 7046766631) (lf 50033081278475) (lf 132507057856721)) (node (node (lf 114908697059469) (lf 123158187999296) (lf 114908697059469) (lf 114908697059469)) (lf 132503030800529) (lf 8855446076609772716176) (lf 2072701)) (node (node (lf 84628054252200188107210772) (lf 133056342933606) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974297) (lf 51133398278219) (lf 3408193)) (node (lf 1302559) (lf 9298010295745849426076) (lf 1941733) (lf 83572547584016))) (node (node (node (lf 11476770955) (lf 13825761358) (lf 11476770955) (lf 11476770955)) (lf 12550774955) (lf 14832738507) (lf 1666395090623021106)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 133602945163411) (lf 6241820693) (lf 3227907)) (node (lf 972878684850667656) (lf 9150449853405433594008) (lf 68725987057755) (lf 3162451)) (node (lf 35736342749209) (lf 680003) (lf 1908841) (lf 133050571571216)))) (node (node (node (node (lf 1597575) (lf 138548666662936) (lf 1597575) (lf 1597575)) (lf 1400995) (lf 127007486189767) (lf 59930565173323)) (node (node (lf 918828892453707914) (lf 113261912113206) (lf 918828892453707914) (lf 918828892453707914)) (lf 8707709976289488486540) (lf 114363102445710) (lf 139104933028053)) (node (node (lf 117110136283283) (lf 138552290541646) (lf 117110136283283) (lf 117110136283283)) (lf 9002857885867424759956) (lf 118761350283414) (lf 3408159)) (node (lf 120407194820755) (lf 68723839311931) (lf 139103053717661) (lf 3244397))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 10847144904496058220550) (lf 13490512009) (lf 925799)) (node (node (lf 13892722831) (lf 123157785346106) (lf 13892722831) (lf 13892722831)) (lf 16174686381) (lf 132506252353743) (lf 136905574121688)) (node (node (lf 100615582834823) (lf 15435874405) (lf 100615582834823) (lf 100615582834823)) (lf 100617260679318) (lf 16711885001) (lf 3408183)) (node (lf 121506572230805) (lf 139100906021021) (lf 15101264080) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 131951999451166) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524455) (lf 113813212455051) (lf 132506990739664)) (node (node (lf 97316510998665) (lf 131954281152576) (lf 97316510998665) (lf 97316510998665)) (lf 32439284441139) (lf 12470404363979179180050) (lf 1711436585126035516)) (node (node (lf 101715094462613) (lf 16241279082) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184567) (lf 1558296054712582170) (lf 3547567)) (node (lf 87421577519247) (lf 1441187618913452080) (lf 7047274535) (lf 100065222246416))) (node (node (node (lf 13624270987) (lf 1876131) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 15906513101) (lf 16309313747)) (node (node (lf 10403094675) (lf 16107044931) (lf 10403094675) (lf 10403094675)) (lf 8929061901273685835922) (lf 16443416787) (lf 3449251)) (node (lf 50029859676187) (lf 1531963) (lf 53332555767837) (lf 3440987)) (node (lf 53330676293663) (lf 1728707) (lf 108807456308923179341512744) (lf 86871619387416)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 1384611) (lf 13893165191) (lf 13355929156955920744490)) (node (node (lf 17043571204103) (lf 15369420854) (lf 17043571204103) (lf 17043571204103)) (lf 11476983951) (lf 53331750412361) (lf 9298276040563618513108)) (node (node (lf 954862087250813074) (lf 14630600794) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437233557518980268054) (lf 66526963769429) (lf 3522847)) (node (lf 120409073868947) (lf 68723839311925) (lf 9298167940976811344028) (lf 3285391))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 15638143177) (lf 843855)) (node (node (lf 10671480967) (lf 131953878499386) (lf 10671480967) (lf 10671480967)) (lf 12953460881) (lf 123709085556881) (lf 1121530463204868280)) (node (node (lf 10671546515) (lf 16107044965) (lf 10671546515) (lf 10671546515)) (lf 35737953558553) (lf 123709622493337) (lf 3359035)) (node (lf 121506572181645) (lf 139101174472877) (lf 1035953273856082082) (lf 3219847))) (node (node (node (lf 1812062219) (lf 12215148598) (lf 1812062219) (lf 1812062219)) (lf 15637815465) (lf 981896882577490058) (lf 132506722107568)) (node (node (lf 936828446616682632) (lf 13825065027) (lf 936828446616682632) (lf 936828446616682632)) (lf 92487031301390908245950482) (lf 14295916691) (lf 16980484317)) (node (node (lf 119309428007063) (lf 136355548954736) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184565) (lf 121510733439131) (lf 3260741)) (node (lf 10671571086) (lf 106115557171377) (lf 128108608643239) (lf 13087408144))) (node (node (node (lf 7453250302387237781643) (lf 1335402) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 15906480269) (lf 2007157)) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 14564368533) (lf 3211529)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 123709890978005) (lf 3375457)) (node (lf 35736342732817) (lf 1646787) (lf 136904835915977) (lf 105563317338136)))) (node (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (lf 1482921) (lf 5973352521) (lf 139104396091597)) (node (node (lf 87420906365067) (lf 133053121708086) (lf 87420906365067) (lf 87420906365067)) (lf 11812520078) (lf 62128917192721) (lf 2039929)) (node (node (lf 30238650327059) (lf 138553095848026) (lf 30238650327059) (lf 30238650327059)) (lf 1396146124410372118) (lf 66526963769369) (lf 3309861)) (node (lf 8043618172539944263818) (lf 95509714830349899516968988) (lf 1585320401323098192) (lf 3424627))) (node (node (node (lf 84122371432583) (lf 10603749406) (lf 84122371432583) (lf 84122371432583)) (lf 127005875298439) (lf 1663051) (lf 7584194641)) (node (node (lf 7600770206283894702214) (lf 12885450816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132504104607917) (lf 132505178546321) (lf 1990875)) (node (node (lf 12282224791) (lf 16644874360) (lf 12282224791) (lf 12282224791)) (lf 66524816023605) (lf 136904298930329) (lf 3522875)) (node (lf 990895282651873428) (lf 7084401006900703232156) (lf 893029) (lf 3441021))) (node (node (node (lf 5033385995) (lf 12886237248) (lf 5033385995) (lf 5033385995)) (lf 1400875) (lf 6241787981) (lf 63228563054643)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 133602945179827) (lf 16309182611) (lf 1139544861982818492)) (node (node (lf 828746454143238280) (lf 138555109113976) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184537) (lf 990912328639266970) (lf 3162443)) (node (lf 18144022470673) (lf 12953551024) (lf 127558852821158) (lf 15369109520))) (node (node (node (lf 112709673787531) (lf 16241680498) (lf 112709673787531) (lf 112709673787531)) (lf 11611234445) (lf 5302214671) (lf 68727329415253)) (node (node (lf 14161436819) (lf 123159127523406) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 9003002018649834406036) (lf 3375385)) (node (lf 102815008792731) (lf 12685107355) (lf 121510733455517) (lf 3514795)) (node (lf 53328528744465) (lf 1745097) (lf 132506789159081) (lf 119856968712216))))) (node (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 417827) (lf 1026937276964864194) (lf 7315742819)) (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 114363102478534) (lf 136905641320661)) (node (node (lf 117108257235091) (lf 131955220676686) (lf 117108257235091) (lf 117108257235091)) (lf 12685058197) (lf 14497235142) (lf 3490077)) (node (lf 120407060603019) (lf 35738222026805) (lf 139103322218701) (lf 3211625))) (node (node (node (lf 11208302727) (lf 15369207836) (lf 11208302727) (lf 11208302727)) (lf 1026919682631073954) (lf 14027399367) (lf 1080994217999302828)) (node (node (lf 113809185431687) (lf 13087752250) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446929) (lf 123709085573321) (lf 136905641238745)) (node (node (lf 87421443301511) (lf 133055940280416) (lf 87421443301511) (lf 87421443301511)) (lf 101167352135846) (lf 15101272265) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 123709823844560) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 15369224222) (lf 110511187435657) (lf 110511187435657)) (lf 3825606697) (lf 58829979607051) (lf 132507057856689)) (node (node (lf 97316511015049) (lf 15369502784) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607889) (lf 1728595) (lf 1711436585663037532)) (node (node (lf 84628054252200188107210760) (lf 136354877866086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297269) (lf 51133398212635) (lf 3440961)) (node (lf 1288047087694594070) (lf 9298023808193998979228) (lf 2007269) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 14631067738) (lf 13624254603) (lf 13624254603)) (lf 11611234443) (lf 15906480331) (lf 16443662547)) (node (node (lf 5570224147) (lf 15436636262) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 7852433429) (lf 3293443)) (node (lf 972878684850651272) (lf 9150418326558640242840) (lf 53332555816989) (lf 3211609)) (node (lf 53328528793625) (lf 811075) (lf 66527500755017) (lf 136349106503696)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 15503794375) (lf 59930564976683)) (node (node (lf 918828892453732493) (lf 119858981978166) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879669927) (lf 113813011087502) (lf 139104933028021)) (node (node (lf 99516339658901) (lf 123159932829786) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 14497136790) (lf 3440927)) (node (lf 102815008776331) (lf 33539064504349) (lf 139103053652125) (lf 3309933))) (node (node (node (lf 13355835527) (lf 133051376877596) (lf 13355835527) (lf 13355835527)) (lf 12282306727) (lf 14564335817) (lf 925775)) (node (node (lf 10671480971) (lf 12483076154) (lf 10671480971) (lf 10671480971)) (lf 12953460905) (lf 123709085573265) (lf 136905574121656)) (node (node (lf 10268893319) (lf 15436914790) (lf 10268893319) (lf 10268893319)) (lf 1515577) (lf 14564270233) (lf 3424567)) (node (lf 103914386186381) (lf 106115557138589) (lf 123709823844560) (lf 3506553))) (node (node (node (lf 1138699) (lf 133051511095326) (lf 1138699) (lf 1138699)) (lf 15637749927) (lf 120410282221707) (lf 132506990739632)) (node (node (lf 114910844559501) (lf 133053792796736) (lf 114910844559501) (lf 114910844559501)) (lf 63225878454323) (lf 12470512450370236071954) (lf 14020088509751603462204)) (node (node (lf 119307280507029) (lf 16643981418) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297257) (lf 1558295504352788506) (lf 3178821)) (node (lf 87421510402190) (lf 1441187618913452064) (lf 6913024039) (lf 102264245534736))) (node (node (node (lf 11476885643) (lf 15435874339) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 14027432077) (lf 16309313715)) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 14295916693) (lf 3514795)) (node (lf 50031738724379) (lf 33539064487979) (lf 68725987057741) (lf 3490139)) (node (lf 18143888220177) (lf 1859779) (lf 136905372803303) (lf 10939990040)))) (node (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 127007486173319) (lf 1941613)) (node (node (lf 43432789811215) (lf 126456051843126) (lf 43432789811215) (lf 43432789811215)) (lf 96768433111182) (lf 53331750412305) (lf 9150688575524852891828)) (node (node (lf 954862087519248530) (lf 131956025983066) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828646) (lf 53332287332377) (lf 3178789)) (node (lf 120409073868939) (lf 68723839311917) (lf 9298167940976811278492) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 100066161770526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12282290311) (lf 14564270217) (lf 1648379043383132238)) (node (node (lf 113810124955783) (lf 133053390143546) (lf 113810124955783) (lf 113810124955783)) (lf 16174817457) (lf 132505178579089) (lf 2072819)) (node (node (lf 12282159251) (lf 16108003440) (lf 12282159251) (lf 12282159251)) (lf 66524816023607) (lf 136903762026649) (lf 3391803)) (node (lf 121508719730837) (lf 139101174472861) (lf 1089996469384528034) (lf 3375485))) (node (node (node (lf 2885804043) (lf 12482723875) (lf 2885804043) (lf 2885804043)) (lf 12416524425) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 936845489248256140) (lf 13826023502) (lf 936845489248256140) (lf 936845489248256140)) (lf 92487031319405306755432466) (lf 133604958691475) (lf 16980484285)) (node (node (lf 101715094446217) (lf 138554572243056) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 120410684874907) (lf 3293509)) (node (lf 10671538318) (lf 106115490054320) (lf 128108608413863) (lf 113259361976336))) (node (node (node (lf 42333143965709) (lf 16107044899) (lf 42333143965709) (lf 42333143965709)) (lf 7315234829) (lf 1695823) (lf 68727597867123)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 16443482325) (lf 3244303)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 123709890977997) (lf 3408225)) (node (lf 53328528777233) (lf 1679555) (lf 136904835915945) (lf 10201096216)))) (node (node (node (node (lf 1543626759) (lf 113260167282716) (lf 1543626759) (lf 1543626759)) (lf 1876137) (lf 7047094345) (lf 139104396091565)) (node (node (lf 9731956875) (lf 136351656640566) (lf 9731956875) (lf 9731956875)) (lf 11409866894) (lf 101553901283135817486237712) (lf 1693419988130267224)) (node (node (lf 30238650327047) (lf 15369764960) (lf 30238650327047) (lf 30238650327047)) (lf 101717107957927) (lf 12691900403601361141784) (lf 3326245)) (node (lf 8043618171440365453450) (lf 106115557187765) (lf 1585320401323098144) (lf 3539315))) (node (node (node (lf 110510650499207) (lf 13087522846) (lf 110510650499207) (lf 110510650499207)) (lf 8486322021408760414342) (lf 50033081294923) (lf 7584161873)) (node (node (lf 44533509398543) (lf 13087801408) (lf 44533509398543) (lf 44533509398543)) (lf 132503030833297) (lf 132506252353681) (lf 1990843)) (node (node (lf 12282159239) (lf 16913309820) (lf 12282159239) (lf 12282159239)) (lf 66524816023593) (lf 136903761928345) (lf 3244349)) (node (lf 990895282651873420) (lf 9298023808194401697964) (lf 958565) (lf 3506557))) (node (node (node (lf 5033517067) (lf 548899) (lf 5033517067) (lf 5033517067)) (lf 58827831877675) (lf 7315529805) (lf 1666395641519816786)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 102816485367955) (lf 8929206032956583854226) (lf 3162371)) (node (lf 972861642219094152) (lf 136901614182553) (lf 1810525) (lf 3342667)) (node (lf 35736342749213) (lf 12953518256) (lf 1044962122311188646) (lf 126453501706256))) (node (node (node (lf 95118293049483) (lf 16643981347) (lf 95118293049483) (lf 95118293049483)) (lf 15906218155) (lf 12322785372643846045710) (lf 112434528969722038816768052)) (node (node (lf 7748434236364146507923) (lf 13825253454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 14564352199) (lf 3424537)) (node (lf 120407194837147) (lf 12550824107) (lf 121510733389981) (lf 3539297)) (node (lf 53330676293657) (lf 1876169) (lf 9150666052579048063144) (lf 123155503644696))))) (node (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 811043) (lf 1630279) (lf 7315742795)) (node (node (lf 918820095555379338) (lf 12214362166) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906349229) (lf 936862535504150670) (lf 136905641320629)) (node (node (lf 99516339626131) (lf 133054732320846) (lf 99516339626131) (lf 99516339626131)) (lf 16443220149) (lf 118761350283414) (lf 3522845)) (node (lf 120409073885339) (lf 35738222026797) (lf 123709890863261) (lf 3309929))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 14564270279) (lf 1135037413527748780)) (node (node (lf 10671497359) (lf 113262180548666) (lf 10671497359) (lf 10671497359)) (lf 12953460909) (lf 132505178595529) (lf 136905641107641)) (node (node (lf 100615985504407) (lf 136354475212896) (lf 100615985504407) (lf 100615985504407)) (lf 101167352135830) (lf 16711950553) (lf 3309875)) (node (lf 86322065875085) (lf 139100906021045) (lf 15101296856) (lf 3408249))) (node (node (node (lf 110512261177481) (lf 126454441230366) (lf 110512261177481) (lf 110512261177481)) (lf 7046832169) (lf 99740291179273090748661770) (lf 132507057660081)) (node (node (lf 114908697059465) (lf 126456722931776) (lf 114908697059465) (lf 114908697059465)) (lf 8855301943827363070096) (lf 63228026200147) (lf 1711436585663037500)) (node (node (lf 84628054252200188107194376) (lf 138553901154406) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288719529) (lf 1558296054712647754) (lf 3506497)) (node (lf 1288047087694594062) (lf 1581121) (lf 1892455) (lf 86871082516496))) (node (node (node (lf 10403045515) (lf 15033720928) (lf 10403045515) (lf 10403045515)) (lf 12550758539) (lf 13758980237) (lf 16443662515)) (node (node (lf 3422773267) (lf 868419) (lf 3422773267) (lf 3422773267)) (lf 8929043885775664726162) (lf 14564368595) (lf 3326211)) (node (lf 1269787) (lf 9150449853405433495704) (lf 68725718605853) (lf 3359067)) (node (lf 35736342749201) (lf 1630403) (lf 66527500754985) (lf 138548129792016)))) (node (node (node (node (lf 1335435) (lf 10469269532) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 13490512007) (lf 7181459499)) (node (node (lf 1171471) (lf 123157516910646) (lf 1171471) (lf 1171471)) (lf 11879669903) (lf 1712209) (lf 136905641074869)) (node (node (lf 117108525703317) (lf 15369715802) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796951) (lf 14094483606) (lf 3473695)) (node (lf 120407194820747) (lf 33539064438813) (lf 9298167940976811344076) (lf 3342701))) (node (node (node (lf 11208417415) (lf 136349911810076) (lf 11208417415) (lf 11208417415)) (lf 11342766215) (lf 15638077641) (lf 876647)) (node (node (lf 113810124955787) (lf 126456320278586) (lf 113810124955787) (lf 113810124955787)) (lf 11879653521) (lf 132505178595473) (lf 136905573990584)) (node (node (lf 12282175639) (lf 868453) (lf 12282175639) (lf 12282175639)) (lf 35737953558581) (lf 16711884953) (lf 3506487)) (node (lf 121508719730843) (lf 139101174472885) (lf 1859683) (lf 3539321))) (node (node (node (lf 1006739467) (lf 136350046027806) (lf 1006739467) (lf 1006739467)) (lf 12416589993) (lf 120410416439435) (lf 1085497268139327664)) (node (node (lf 114910844559497) (lf 136352327729216) (lf 114910844559497) (lf 114910844559497)) (lf 63225878470707) (lf 14698586323) (lf 16980549869)) (node (node (lf 101715094462601) (lf 16912449642) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297241) (lf 121510733439179) (lf 3195205)) (node (lf 87421510402190) (lf 1441187618913386528) (lf 13208337187768711561254) (lf 105562780467216))) (node (node (node (lf 13624369291) (lf 15436374118) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 15906611405) (lf 16309182643)) (node (node (lf 14161191059) (lf 16241942642) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 14832836821) (lf 3547567)) (node (lf 32437673615379) (lf 1414163272303001642) (lf 53332555702301) (lf 3539291)) (node (lf 35736342732825) (lf 598083) (lf 132506789404873) (lf 100065759117336)))) (node (node (node (node (lf 873787397950750854) (lf 105563585773596) (lf 873787397950750854) (lf 873787397950750854)) (lf 1482915) (lf 15503777927) (lf 68727060930667)) (node (node (lf 43432789794827) (lf 12214681654) (lf 43432789794827) (lf 43432789794827)) (lf 11812552870) (lf 53331750395921) (lf 9298262528114529304756)) (node (node (lf 1237015) (lf 133055537627226) (lf 1237015) (lf 1237015)) (lf 1396146674501828630) (lf 66526963769417) (lf 3195173)) (node (lf 8043492070650799079562) (lf 68723839311901) (lf 9298154428528259072156) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 102265185058846) (lf 40134926016521) (lf 40134926016521)) (lf 15503646887) (lf 15638012041) (lf 1974385)) (node (node (lf 13892706439) (lf 136351925076026) (lf 13892706439) (lf 13892706439)) (lf 16174686353) (lf 132506252353737) (lf 2072795)) (node (node (lf 100615985488007) (lf 16242221170) (lf 100615985488007) (lf 100615985488007)) (lf 66524279136297) (lf 136904298930377) (lf 3440955)) (node (lf 846763051944411276) (lf 139100905971869) (lf 827491) (lf 3391869))) (node (node (node (lf 5033287691) (lf 12483584058) (lf 5033287691) (lf 5033287691)) (lf 15637881001) (lf 5436448843) (lf 1990771)) (node (node (lf 936845489248256136) (lf 14630469699) (lf 936845489248256136) (lf 936845489248256136)) (lf 102816619602099) (lf 16309248211) (lf 16980353213)) (node (node (lf 119309428007061) (lf 136355683172466) (lf 119309428007061) (lf 119309428007061)) (lf 106115288604825) (lf 14698569883) (lf 3342661)) (node (lf 87421510402190) (lf 106115490054320) (lf 127008828350631) (lf 119856431841296))) (node (node (node (lf 86321394720907) (lf 16107462768) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 5436465227) (lf 66528306159701)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 14832803989) (lf 3178773)) (node (lf 87421711769747) (lf 12685107379) (lf 139103322218715) (lf 3440993)) (node (lf 53330676293661) (lf 1745091) (lf 136905372803273) (lf 13087473688)))) (node (node (node (node (lf 2617368583) (lf 119857237147676) (lf 2617368583) (lf 2617368583)) (lf 1482925) (lf 5436416009) (lf 132507057627309)) (node (node (lf 113809185431691) (lf 138550679928886) (lf 113809185431691) (lf 113809185431691)) (lf 1450033) (lf 123709085573325) (lf 1693419988130267192)) (node (node (lf 87421443301523) (lf 126458870415456) (lf 87421443301523) (lf 87421443301523)) (lf 101717107957911) (lf 15101272277) (lf 3162407)) (node (lf 8043618172539877081226) (lf 106115557187757) (lf 1585320401323032608) (lf 3309941))) (node (node (node (lf 92919001325703) (lf 113260301500446) (lf 92919001325703) (lf 92919001325703)) (lf 3288670247) (lf 58829979623499) (lf 7584161841)) (node (node (lf 79724190736521) (lf 113262583201856) (lf 79724190736521) (lf 79724190736521)) (lf 106114751733905) (lf 8265082710607389065360) (lf 1794235)) (node (node (lf 6715326495144419672198) (lf 15435907174) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023577) (lf 9150593986187708924056) (lf 3350935)) (node (lf 8117414155484147122316) (lf 9298023808194401697948) (lf 1876195) (lf 3539325))) (node (node (node (lf 9597722763) (lf 1597603) (lf 9597722763) (lf 9597722763)) (lf 58827831861259) (lf 5436448781) (lf 1666395641519816754)) (node (node (lf 1812111379) (lf 1597541) (lf 1812111379) (lf 1812111379)) (lf 102816619585683) (lf 1744981) (lf 3187075)) (node (lf 972878684850667668) (lf 7084382990303170461848) (lf 53332555817045) (lf 3457359)) (node (lf 53328528793629) (lf 1597507) (lf 127558852591782) (lf 9664544784))) (node (node (node (lf 112710479093899) (lf 16644333688) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 114912858300615) (lf 112434676543674628493180980)) (node (node (lf 1220629) (lf 15369617486) (lf 1220629) (lf 1220629)) (lf 12685090997) (lf 14564352151) (lf 3490073)) (node (lf 102814874558611) (lf 12550758555) (lf 139103053766813) (lf 3162467)) (node (lf 53330676293649) (lf 1745101) (lf 8855486620552901755048) (lf 15369175064))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24024aec4d70a09 0x10124afc62b0c5a 0x10942444961885a 0x1f043c14963891a) (w 0x1c263e087088f07 0x259e0e289658e82 0x20124b4c51b1001 0x25ae4a989230a36)) (q (w 0x12224b6c1750389 0x1d224b7c0ab0946 0x25c61e887498dde 0x25a64a28969123d) (w 0x1c441e886ed0e8d 0x25d63d587a892e7 0xf4434f89778e8a 0x25ee296840492f3))) (q (q (w 0x25f63d487ab0eed 0x22ba4bfc6a10b42 0x1dca4c0c91102ea 0x1f043d249838e12) (w 0x1bac3d486a0930b 0x1cce3e087328f53 0x1dc438d49878ee6 0x1c6e1f882110eaa)) (q (w 0x180a4c2c9850e51 0xa42454989849a 0x263623089609317 0x12a4202498f8916) (w 0x1bbc38949918946 0x264e1c4882a8e27 0x26560ea80f103a5 0x14324cbc117064d)))) (q (q (q (w 0x18bc4a04999825a 0x5d40e3499b8c52 0x12324cfc1eb133b 0x79c3ec498f931e) (w 0x10443ee49a183d6 0x269620889109347 0x1c54392c7b10e49 0x75a169c21105a6)) (q (w 0xcd418a49a78276 0x10a42ea86009353 0x26b61c583ca9357 0x19324d7c3030d31) (w 0x14324d8c65308d6 0x10124d9c425085a 0x109420c89b58942 0x79408c81c8936f))) (q (q (w 0x26ee17b82e49373 0xdbc4dec7330e81 0x7ac1c583cd137f 0x270e11b85da9383) (w 0x7224e2c52f0d61 0x16aa4e3c3cf12ca 0x1ee43ba49c98a72 0x12ac2d549cb8f6e)) (q (w 0x1b843b2851c939b 0x1b8609481d08a3b 0x74a3b2c12903a9 0x2e444549cf8172) (w 0x4a4296815c93a3 0x1de63bd877893a7 0x275e2cf89d58e8e 0xf723afc7950ebd))))) (q (q (q (q (w 0x12dc2d547958582 0x1bae375872c93b3 0x1d0a396c9830b3d 0xf3c4edc7b70f72) (w 0x277e3e0876693bb 0x1bb439c49e18ee6 0x1cd63dc873493c7 0x278c3b649e58e16)) (q (w 0x2364432801693c7 0x23664ef87b490cb 0x5a4f3c9d7079d 0x5a4f4c88111ee) (w 0x5a42dc8bd10b6 0x5a4f5c86711ba 0xf0a42bc8a510ae 0x27b61ec83dd04fe))) (q (q (w 0x16044f7c4a50809 0x169c2d589f18b0a 0x27d6208848493e7 0x169a4f7c57513dd) (w 0x127c2d449f78a52 0x14e429984050b0a 0x160420249f993e6 0x148c4bd49fb8b0a)) (q (w 0x27f64ea83ce92f7 0x6660cd800d0331 0x5a0cdc49f0809 0x27fe202886b90d6) (w 0x1a82394c7c10e51 0x1ca43a04a0192ee 0x1c32502c3191407 0x214c00b4a078dd6)))) (q (q (q (w 0x99414c48539112 0x282e15383da9413 0x8dc1954a0d8766 0x1ede3dc87b6941f) (w 0x1aba376c6ed0e21 0x2bc0e947118a5e 0x284e15382249423 0xfc250ac0b90531)) (q (w 0x22041124a178e9a 0xecc1ed4881927a 0x212c316883e927b 0x844374871c9433) (w 0x1c7605681d28dd3 0x62450dc11f03a1 0x284e1568a12943b 0xcaa50fc4d90a11))) (q (q (w 0x75a510c209041a 0xfac2874a23815a 0x2e40eb4a2587ce 0x28a615a83d6944f) (w 0x742515c7350e55 0x12dc4fd4a2d8316 0x28c63dc8768945f 0x2262519c4090915)) (q (w 0x2224449889f145e 0x28d634186aa945f 0x28de11885f10bbd 0x24a41128a131279) (w 0x16a2433c867123a 0x2e424f848908c6 0x28e615d83da927b 0x14743a74a3b8766)))))) (q (q (q (q (q (w 0x834192451d87e2 0x6d408a4a3d8412 0xc920dac30509ee 0x18ac4764a3f85f2) (w 0x3a40da4a4191ca 0x8dc51f8a12836b 0x6a408a4a13947a 0x18a44244a3d81d6)) (q (w 0x8dc2ef4a3f9096 0x291611b829c9487 0x291e4238633107d 0x292641f86311091) (w 0x292e1c583891061 0x29364578389104d 0x293e41683891169 0x29464148397129d))) (q (q (w 0x294e1f383ed0bc1 0x5a52ac9730391 0x452510ca251442 0x6ae07584f70356) (w 0x218e46a8863002d 0x243252bc2fb0229 0xa6252cc82102d6 0x29760588a5b84ce)) (q (w 0x142252fc9b70ca5 0x298e2918a6189a6 0x1944326842f0c01 0x18bc315894894cb) (w 0x17042e286ac94cf 0x10b4219865294d3 0x10b423084c294d7 0x2432536c48b091a)))) (q (q (q (w 0x29be41089290ace 0x29c61fd83ff0985 0x122a3c4c7c10f11 0x86c1b14a73882a) (w 0x87c1b2436386ce 0x1eac3cd43678432 0x1e5e3e087968f37 0x194c326846b0c4d)) (q (w 0xd823e0c21d04ae 0x141a53ac219043e 0xf3253bc3e707d6 0x133c2024a7993b6) (w 0x29f612b843894f7 0x189a53fc2ff0785 0x1edc3d34a818b86 0x2a1634f86c51507))) (q (q (w 0xf34543c9bd06e1 0x2a2e3d886dc9513 0x2a3610880030e2a 0x1a8233bc6770d41) (w 0x19d44274a8f8a36 0x1e663dc87989523 0x56a549c7970f49 0x10d40244a95818a)) (q (w 0x253419a88c8952f 0x2a4654888509533 0x1b7636f86dd0005 0x122a36fc7a90f75) (w 0x19d433047a98062 0x2a6e0c589ea8cc3 0x2a7618c89850d45 0x202254fc27704d1))))) (q (q (q (q (w 0xf32550c333066a 0x26f41b94aa3937a 0xb041e183d6954b 0x220a553c2190436) (w 0x129c2024aa98666 0x1bbe377873a9557 0x1ed239dc339151d 0x2d40ea4a8f8e66)) (q (w 0x2abe1e888c2955b 0x1934328842f097d 0x2ace19a83d09563 0xa7255ac97d0d45) (w 0xc5255bc22704b6 0xcd441c4ab99456 0x22f419a88f29577 0x2afe2788694957b))) (q (q (w 0x2b061e68a03062d 0x2b0e13c827f0531 0xdc2562c2490531 0xafc0684ac7859e) (w 0x2b2e32386249593 0x1d8a566c5ef0c95 0x2b3e3a687638f62 0x27ba3adc7b10eb5)) (q (w 0x12ac2d249ef8ae6 0x2b4e21a80d895a3 0xc9a56ac6170d95 0xce44674ad78592) (w 0x2d401781d695b3 0x102428f840495b7 0x143256ec50f0a12 0x123256fc5250812)))) (q (q (q (w 0x15d42024ae18822 0x2b961c8881695c7 0x2b9e01780330a1d 0x1424574c4ef0809) (w 0x1222575c4691366 0x10242424aed8172 0xbc019850c95df 0x2bce213850895e3)) (q (w 0x180257ac51f0a19 0x2bde325865104a6 0x101257cc4f10809 0x143a57dc51f0a4a) (w 0x3e40ce4afd8826 0x2c0629b840495ff 0x1a5a581c4e90809 0x2c1635586b10606))) (q (q (w 0x17fa571c57315c5 0x2c1e35586af04ae 0x66a584c6730d3d 0x2e4246419b894a) (w 0x2c3625584849617 0x1fb63fb87ed002d 0x2c3e1ee82ff07b5 0x1bc637887b50d95)) (q (w 0xfc40018a8b0e99 0xb9417c83d88e9b 0xec40db4a8b9376 0x13a42d3407d80fa) (w 0x84c00b4b118a12 0xf6412783648427 0x12dc2024b1387b6 0x1aac2e28b04962b))))))) (q (q (q (q (q (q (w 0x2c6604d81d2962f 0x2c6e2d584690b4d 0x75258ec32d0649 0x9fc1ec4b1f81e2) (w 0x10b42d34b2187ba 0x16fc2d94b238b52 0x87402384048b67 0x27f64fe859c808f)) (q (w 0x164e2c983ff0b29 0x26622cac4d70a11 0x95c357499992f6 0x2bcc2874b258d56) (w 0x2c9e4c1859c95e7 0xb641934b29838a 0x2cb63dc870a9657 0x79c1b889e5038d))) (q (q (w 0x12cc2d44b2f8716 0x10f4221874c9663 0x10bc21285de887b 0xc5c50381c88887) (w 0x2cd61cb83cc9667 0x189a500ca010799 0x1bc43b3462788de 0xb0432646f18a8e)) (q (w 0x2cde2f686528ecf 0x25b43b4cb2d0ed1 0x1012596c1750a96 0x194a59cc5390a66) (w 0x1a8c59dc29f0bc6 0x2cfe19f83d1167b 0x2c52580c5311601 0x5ac2a54b158962)))) (q (q (q (w 0xa0c3134b418882 0x8925a1c6530c96 0x8e4118801704ca 0x193430f8404968b) (w 0x260c2d04b4794d6 0x12545a5c1c71693 0x5a40e24b4d812a 0x1f0c0ed87e8969f)) (q (w 0x354010804a96a3 0x10442874b5381b2 0x2d5e2b1854a96ab 0x1222562cac50539) (w 0x16725acc06f00ce 0x1225adc54913c2 0x5f40e94b5d84aa 0x2d8604d81cc96bf))) (q (q (w 0x7125b1ca07062d 0x17c42ed4b499692 0x124c2d04b658466 0x2d9e15f83dc8927) (w 0xf625b4c3b507b1 0x1d5c1f84b6b8742 0x2db605781d68eaf 0x167a4edc9db0d95)) (q (w 0x2dbe2448773091e 0x2cd25b8c6430d55 0x1cc25b9c77d0e92 0xc428447318e96) (w 0xb42424b758a0a 0xa42464b778912 0x2dee1c8837096f3 0x2df65ba84190a09))))) (q (q (q (q (w 0x260e2cf8983038d 0x2c1a5bfc34d0d61 0x149c2d24b818a4e 0x2e1628885a49707) (w 0x167a5c3c5110a11 0x1dc43cf4b8993c2 0x19fe1f8867f0eaa 0xc9a5c5c24f0651)) (q (w 0x92c3584b8d81ea 0x176a5c7c5f50bb6 0x1d441f84b918466 0x2e4e20a85e08ea3) (w 0x26262ec89890bc1 0x34a5cac5ed0d55 0x9342ff4b978076 0x2e6e0ba854a9733))) (q (q (w 0x1414287812f0a7d 0x1d563aa83f0973b 0xfc25cfc52716f9 0x14d43574acf959e) (w 0x1db63bd876c9743 0xf325b9cb730b39 0xe0c1eb4ba392ee 0x16a427785aa974b)) (q (w 0x2ea624785a0974f 0x1b225d5c4110a09 0x17b43254bad951e 0x2ec604a81c6975f) (w 0x16ca52bc0ed14ad 0x83417445b3841e 0x1a4e2e2869285d3 0x1a5a34ac5c50d29)))) (q (q (q (w 0x83c2da46978b8a 0xb9e10682e68b6b 0x9a226ec3eb09b9 0x82411e42698416) (w 0xbae10682ea847b 0x10624d5c5c11355 0x834172441987ce 0x26be2e289ae85cb)) (q (w 0x114a34cc5c50d31 0x170c312445387d2 0x11461f484508c4b 0x17f24c6c3e91319) (w 0x17042ff45fd8b82 0x180e2e086028bff 0x1802311c5c30c45 0x8344dd46018b82))) (q (q (w 0x2afe2e28abe9377 0x98254fc20b153d 0x16e42f542618406 0x111e1f084468bd7) (w 0x19f2340c5bd0d01 0x81416a467d8b7a 0x18662dd861885ab 0x1332265c3e30995)) (q (w 0x80411544cd87c6 0x8ae10385b08403 0x2b2a2d8c12314c5 0xf9c4db4a638b86) (w 0x2a2e1068a8a936f 0x284a169c20505a5 0x28945754a1387a6 0x2bae1058b449597)))))) (q (q (q (q (q (w 0x10f256eca2515b9 0xf9c52f443d87c2 0x1b96372800294bf 0xa373c6e70005) (w 0x1c5410840038dc6 0x1c5638b82108dc7 0xfc2108c7190421 0x1d4c1f847178e9e)) (q (w 0x108e3ac842287e3 0x1c0a31ac7910c69 0x1eac37e47038f72 0x108e3d584228dfb) (w 0x1c1237fc77b0dfd 0x1d2c38047058ef6 0x1c1e3a587068e03 0x1c7a38cc7b10efd))) (q (q (w 0x1ec431a471f8f62 0x1c563d987148c6b 0xa38bc7b30e2d 0x1e8c10840038f46) (w 0x1d2e3d187508423 0x1b921f8c79307e1 0x1dc43aa46e58ee2 0x1c8e39f87228e9f)) (q (w 0x5a373c73f0dcd 0x85c00b42098412 0x83e1078016842f 0x5a105c20b002d) (w 0x85400b420d841a 0x1cfe4348016842b 0x5a3a8c833002d 0x21ec00b475390de)))) (q (q (q (w 0x1d6643b80168eab 0x5a3b8c811002d 0x21cc00b477b90fe 0x5e3e480168eff) (w 0x892004c0090449 0x4c112400f801e 0x89642f82248027 0x8ae2db83e50455)) (q (w 0x16ca3c8c8e110d5 0x16fc2da45b387da 0x1e4e12689aa8b6b 0x1cfa107c3ed041d) (w 0x2384112473f91be 0x1e8e2358a62844b 0x1d4a3a8c83d0ea1 0x23bc3aa475391ca))) (q (q (w 0x1d6647687588eab 0x1dea3b8c81b0ee1 0x23a43bf477b91e6 0x5e3e980168eff) (w 0x194a3d5c1e91699 0x2a0414182190c02 0x1ece0b68b7a8f63 0x8323dcc02d0831)) (q (w 0xf323e4c00f0012 0x11bc32848118712 0x17942f3871a9067 0x217e27f83268e37) (w 0xdcc2a5860d0d99 0x1b3639a8a310f6e 0x1c9a434c769038d 0x186c57b47278dca))))) (q (q (q (q (w 0x21be035845290d7 0x2a02439c48b090a 0x21de32586530506 0x5b436588d90a95) (w 0x2e5243dc3910ace 0x17c0dc487f8d0a 0xf6a46fc17903a6 0x159c5a048e18762)) (q (w 0x298e4ed83ce9357 0x6f407483050225 0x2cc25a2c1d10372 0x25dc3514b4d8b0e) (w 0xa7c2f18b7b87a2 0xb4a5d9c6510c96 0x1c4c0e44bb584ba 0x2ee6003819c976f))) (q (q (w 0x298a5ddc5ed1685 0x192c3298615053e 0xcb45d24a638bda 0x2ef6298887e974b) (w 0xa7c36586150ca1 0x197430586c4977f 0x1522305c7b70a8e 0x19643644bc193be)) (q (w 0xe5c4ee86c89787 0x14324eec6750ace 0xac1044bc5822e 0x265e1648996978f) (w 0x2f2630c874f0f19 0x1e142f5427384e6 0x2840ea47158e2a 0x2f2e02481608f0b)))) (q (q (q (w 0x1c244ba8741167d 0x147c2d34bcd8e1a 0xaec1cf83da979f 0x2f4e262850897a3) (w 0x2f5619686730d5d 0x15225ebc34b0d61 0x1daa5ecc16b0ace 0xb4287476b8f36)) (q (w 0x2f762f1864a97b7 0x13325efc1f713f9 0x4a428444cd959e 0x162c2c68404959f) (w 0x14343dc81d497c3 0x3d426e47b98252 0x18625f1c50d0a0a 0x17bc2ec478b8f16))) (q (q (w 0x152a5f3c40d17cb 0xf6a434c16b10d2 0x10943254be9858a 0x10bc3264beb8852) (w 0x4a40e74bed8ca2 0x1146232845097df 0xf725f8c3ad001d 0x272c2ce4bf3858a)) (q (w 0x16725fbc6c917eb 0x176a5fcc3cd13aa 0x2f7a5fdc5e10852 0xc1c34c4bdf8712) (w 0x2ffe20b850c97fb 0xc9a600c72d0389 0x2c542d44c0381ee 0x301e30a8654980b)))))))) (q (q (q (q (q (q (q (w 0xf640b181b502c9 0x30265e78c04836b 0xfec605c42517c5 0xfec2068be2981b) (w 0xfe42f78876981f 0x304e17083249823 0x30562be857b0809 0x1b2419686730d59)) (q (w 0x1dd43a487b7079a 0x298c247859f0efa 0x844390826094c7 0x298e2f68a628e43) (w 0xba25eacbd50d91 0x305e195832905ee 0x263260cc5110d5d 0x17dc202498d89ce))) (q (q (w 0x14ac29084049837 0x307e2f985d8983b 0x14d629e85350809 0x2c1229ec35b07b9) (w 0x17b45ca8c2189ea 0x13bc23489609847 0xfec2fb8b0492c3 0x309e1ad86b0984b)) (q (w 0xca2614c38b0799 0xf3a615c50d0baa 0xd143564c2d8716 0x10bc5824c2f8d1a) (w 0xb7c1954c3187f6 0x1aba61ac1351867 0xe2c4fe4c37868a 0x30de3438c369873)))) (q (q (q (w 0x195253cca790d91 0xe2c5314c3b857a 0x30fe08c81c4987b 0x74a620c2810381) (w 0x10442ec4c438152 0x311e02e8374988b 0x1432624c68f0d5d 0x2c1a4c5c4131316)) (q (w 0x1012625c3fb0d16 0xaf43284c4d89d6 0x1a7431c86c4989f 0x10245f146398cea) (w 0x1a42444c5187f6 0x1edc4ba863898a7 0x166e2cd87750eee 0x18e6351863f07a1))) (q (q (w 0x2d5256bcad70cbd 0x41407e4c55826a 0x315e33a86c8820b 0x1a724bec97d0b39) (w 0x18ec31e86c51506 0xb4a2cdc6750b36 0xd2c1ec42ef85de 0x1d3c3cf867c8c77)) (q (w 0x1e7e1ad83d88cfb 0x142262cc46315d1 0x192a62dc4db026a 0x17b44fa8c5d88ca) (w 0x12845554c5f8942 0x2bbe2538aee9557 0x194a630c4db0a11 0x21bc2454c63849e))))) (q (q (q (q (w 0x74a437c41113ea 0x319e2468c6580de 0x21ca603cc070d95 0x11943d84c698812) (w 0xb9617c82e48f63 0x21da635c28707b5 0x1ec457b4c5d98ba 0x31b621d848c8f63)) (q (w 0x3112581c4631605 0x120c2ad4c6f8bda 0x122639c50f18e3 0x129c53d4c75818a) (w 0xb3c5604a7b8942 0x8ec5c94c778716 0x31ee27384dc98f3 0x104428680f51755))) (q (q (w 0x3e40788b5498fb 0x3206230845298ff 0x2622641c3210d5d 0x1ac2642c5d90866) (w 0x307a643c5f506ba 0x178c622440b8816 0x280633a8a00983f 0x16a2644c12302b9)) (q (w 0x4c40e84c8b8336 0x323e1d681b6991b 0xdca648cafb0b55 0x153c28249e393c6) (w 0x324e20485048a9f 0x21ca64ac33f1765 0x307264bc3f9084e 0x14dc4fd4c998c36)))) (q (q (q (w 0x2cca64dc5ab0b52 0x14944fd4c9d8232 0x1014237864a993f 0x328e2f685d89943) (w 0x2c12652c49f1601 0xd643584b058d76 0x32a62788696994f 0xc1c3564cab8d5a)) (q (w 0x32be2b88bf6995b 0x2fde2b881f517ed 0x222658c0a903a9 0x5b42a44cb388ce) (w 0xbc07a8208996b 0x32e6209850c996f 0x222a65dc13310a5 0x32fe44b8cbd8c62))) (q (q (w 0x214a61cc5631871 0x14a42864cc182ee 0x2dce2b88b729987 0x33161cb857113f9) (w 0x30b2663c33f1139 0x114a664c56313ae 0x1b2a665c48d0946 0x139c4c74ccd8722)) (q (w 0x333e57e84130a1a 0x30b2660c1791981 0xcfc5fc4cd193b6 0xe4c1e64bf98a36) (w 0xbd43644cd38676 0x30b217ac393079a 0x10121c9c38b154a 0x1694552c5870b06)))))) (q (q (q (q (q (w 0x2f7e2b28bde99ab 0x224c009800f10a5 0x197633a865c99af 0x22242ec86b50b69) (w 0x10cc44b862f112a 0x10cc1fc8877084e 0x225c3148899085a 0x336e317889699b3)) (q (w 0x226432982910bbd 0x225c31788950c52 0x225c318888b0916 0x204c1c88bf699bb) (w 0x19d41448287037e 0x156444f8a811106 0x13bc27986b70d7e 0x1944232840510e6))) (q (q (w 0x144444985e10522 0x2ac3e5848519b2 0x2274318888b0916 0x18a444c8cdd0bda) (w 0x226c44b862f112a 0x2fde44788890b6a 0x2bea66fc2b5052d 0x1784148865108ca)) (q (w 0x224c44485b517ee 0x18bc44a86291132 0x18c4445848b090a 0x1aec4394bf7912e) (w 0x2ed41c94ce187fe 0x194414f8bb3067a 0x220c0ba8b2f03ce 0xbb435a86bd113e)))) (q (q (q (w 0xaac15a8cd7110a 0x1124232888d0ca2 0x2fdc32b8ce1080a 0x33742f685f1113a) (w 0x20d442987cb01b6 0x23c4e880b70156 0x2224242848b00d6 0x336428888911126)) (q (w 0x18bc44a86291132 0x224644b86311116 0xa6a5dac00919ad 0x5d43d54bf78146) (w 0x335e1c58c568f57 0x66a66ec2b70531 0x45c5aa4ce18a3e 0xa64038845299c7))) (q (q (w 0x17640478649091a 0x1ad444185b5133a 0x18bc44a88890d72 0x1df438985410942) (w 0x12bc3e581e90b42 0x2264255888f0a22 0x225c318888b0c52 0x1a72672c891091e)) (q (w 0x17b444e8ce78cea 0x226c2da85d90bc6 0x225431488991112 0x31b2674c8970c5e) (w 0x220c4ce8b9b011e 0x18c44458ce90d7a 0x192414d4c6d912e 0xa62676c5d319d7))))) (q (q (q (q (w 0x158c6364cef8556 0x1ddc4ba8ce5113e 0x1df4389877313be 0x1f2c0f4848f0b42) (w 0x2264255888f095e 0x18c444588910c52 0x114a636c511112e 0x20d44e88b0b18ca)) (q (w 0x2264250854118da 0x225c318888b0c52 0x4e465d49d19122 0x139c585844f0a1e) (w 0x18a444c84a1080a 0x22244498cd91122 0x18c444589d1111a 0x1adc44f4c65912e))) (q (q (w 0x1ddc4ba86bb19d2 0x319441a81e90b42 0x223c28884af0f96 0x2744446848f0956) (w 0x18a444c86311116 0x1232448c891112e 0x104444a49d18162 0x2b1411e829c98cb)) (q (w 0x16be2d7861298db 0x184e44b862f18c9 0xa72632c6090d8d 0x224254fc29b153e) (w 0x8c42ed46138c26 0x184e3098cbe9123 0x122a65dc17b03a5 0x27842a34cd98172)))) (q (q (q (w 0x2ed64498bb493c3 0xf72672c4ad0b51 0x33c615f8ce986ae 0x2382679c35107b1) (w 0x5fc0dd4cf58572 0x33e61d683d899ef 0x2ed267dc0ab0535 0x33da67ec3b1075a)) (q (w 0x3ac0e04cf7820e 0x93411e4cff837a 0x754016850c9a03 0x341611882969a07) (w 0x341e1cf839d1769 0x6e40dd82850111 0xd441ab8bb49a13 0x34360b581c69a17))) (q (q (w 0x156a687c1f51019 0x1214246896100ce 0x30843554d11889e 0x141465b850c9843) (w 0x178c1138a9c9a27 0x299254ec5d90bc2 0x26d268ac2190556 0xf424dac48515de)) (q (w 0x31ec2864a05940a 0x3466079820c9a2f 0x31b411e821904d1 0x346e636806d153e) (w 0x2c2c640cc810915 0xa740368a9e9a3b 0x122c4c6850c9a3f 0x104c57e8b0b131b))))))) (q (q (q (q (q (q (w 0x28b60998a2c9a43 0x1424691c4270831 0x349e26c8d258a1e 0x156a694c2370651) (w 0x82414e4d2b88d2 0xfa45854d2d8416 0x4e46904b0b87ce 0x1c46364d218172)) (q (w 0x34be24584890822 0x319a502c3331409 0x179c5464c67815e 0x2bf4273850c951b) (w 0x63c54d4d318826 0x2ae655c83709537 0x1fb2699c13303a1 0x10442f04d358266))) (q (q (w 0x34e60c781d29a6f 0x143a69dc40d0809 0x29a449d4d3d9a2e 0x350616783149a7f) (w 0x17046a1cc451259 0x26345aa4d458b7e 0x263a4c6c41115c2 0x177a27ec4e709fa)) (q (w 0x10a42864d478822 0xb46914d498866 0x1782691c50f0a12 0x19826a5c02b005a) (w 0x13bc2844d4d8592 0x26cc6344d4f89a6 0x4dc68c4c6987f2 0x1b1a6a8c329064a)))) (q (q (q (w 0x10a42454a839506 0x176a6a9c4a710ee 0x160c0cd4d558bda 0x3a6acc5ab1aaf) (w 0x17dc3254d5b8516 0x357e1cb88209abb 0x230c41c81e90f9d 0x20fc0b4881c9ac3)) (q (w 0x5a44154d63914e 0x16726b2c8b31096 0xacc4664d678ae2 0x243aa4d698fc6) (w 0x226b5c937001e 0x1f226b6c2ad054e 0x9a26b7c2ad054e 0x7526b8c29704f2))) (q (q (w 0x286a6b9c1250166 0x82414b4d758316 0x89400780090416 0xa5c0338bc69aef) (w 0x1af41734bc78532 0x4c6bb4d798702 0x154c27484dc9aef 0x2400787508aa7)) (q (w 0x35ee4228013108a 0x216a541ca830d3d 0x2314004800f0026 0x35fe1558bc69afb) (w 0x2a026c0c0b310b5 0x360e326865308d6 0x361605680b3042d 0x1a826c0c0ad1b01))))) (q (q (q (q (w 0x63442d497d92fa 0x92c14b4d878312 0x1040ae4d89849e 0x362e07b832a8083) (w 0x20c26c6c61d1a29 0x27aa6c7c5630aca 0x3646455818d0312 0x364e417851b0fd1)) (q (w 0x194a6a4cd490c01 0x159440a4d95962a 0x5dc6994d979156 0x16a423681c09b33) (w 0x6246994d9b8b0e 0x29c05680169a67 0x2cc0eb4d9d8166 0x19d44be4d9f8272))) (q (q (w 0x368e09d8a209b43 0x31126d2c2350655 0x10126d3cc7d0d52 0x2845104da989a6) (w 0x246a6d5c13b0136 0x363e6c7881f0ae2 0x165a69ec6bd1a79 0x35e26d6c5a71636)) (q (w 0x22a6bcc38101e6 0x36be06880d708da 0x56a6d8c37f0539 0xde46c44db384a2) (w 0x36de23880889b6b 0x36e61fc83fb0b2d 0x2c8a537cd8f14dd 0xd641ee4dbb9b72)))) (q (q (q (w 0x14245ba813e9b7b 0x370611c829a9b7f 0x8bc5fb4dc39a96 0x98c133820b1af6) (w 0x2741044dc5907a 0x371414c82970146 0x16d42ed4dc5907a 0x12e42024dc78d7a)) (q (w 0xbc14d4dc98966 0x373668c8dcb8052 0x373e15882ab1af5 0x37463178237108d) (w 0x1ab435784331731 0xfec5cc86b09ba7 0x2e666e9869709e2 0xc926eac3ff097d))) (q (q (w 0x1a41344dd7851a 0x92c10c8d890536 0x1140ae4dd9849e 0xfcc58a8c109bb7) (w 0x17b43264ddd87f6 0x211c31788489bbf 0x378e58a85a49bc3 0x3796422883d1931)) (q (w 0x92c2ed862f108d 0x20f435888490b6a 0x1a0e59286830bf2 0x37826f3c68b1649) (w 0x1a0c6bd868d172a 0x37a62f68de08d07 0x192a6f5c2ff0d59 0x20f442289611bca)))))) (q (q (q (q (q (w 0x19326f2cde90d06 0x211441e8dcf1932 0x1b6a6f6cde90d06 0x32646f5c68d1bd6) (w 0x1a0c6f48de51bda 0x152a341c845107a 0x12ec2024c998882 0x25c614f89709bcb)) (q (w 0x37a62d384f51b59 0x13745f180070831 0x37be2fa85da9bdb 0x12226f8c06f033d) (w 0xf026f9c4ad0156 0x1b6a1dfc3bf043e 0xc921e0cbe10772 0x10bc3014df58696))) (q (q (w 0x8841438a649bef 0x4c46c58c8c9bf3 0x17fc32482989b17 0xffc2604dfb885e) (w 0x63c1044dfd87f6 0xbf41924dff8316 0x15d4226855a9c03 0x14142148b7c9c07)) (q (w 0xa9c1d983d69c0b 0x382603482969c0f 0xca419280f305d1 0x383621880489c17) (w 0x383e1d883ad1af5 0xa6a697c0b11a5d 0x2ce44ec4e099c12 0xaec6bd4e1187f2)))) (q (q (q (w 0xddc1924e138582 0x93414d4e159c16 0x4cc6964e1784a6 0x354e1fc8d529c33) (w 0x386e1fc845312c5 0x30fa70ec5f91b05 0x2b452d4e1f83b2 0x388e391875c9c43)) (q (w 0x210a712c42b0091 0x26864d087c703fe 0x2ed2713c97b02c9 0x22a714c2c10576) (w 0xafc5da4e2b80ca 0x33842d44e2d8572 0x38be2ba8afa99c3 0x592718c5290fdd))) (q (q (w 0x7dc4f34e33821a 0xd5471949e78712 0x4944294e338a6a 0xfb42da4e35823e) (w 0x1e8e14187a28b6b 0x154a65bc3eb196d 0x194659455381f2 0x189e2e186269967)) (q (w 0x35821a4c3491a15 0xfa462c49a19342 0x2c0e1f58b0298b3 0x33da685c1271c69) (w 0x4c3e44cf7874a 0x358609287848f93 0x36926c6c2211b19 0x10b46064da5827a))))) (q (q (q (q (w 0x30961fe8c24981b 0x266264bc42d192d 0xf8c26649998016 0x312e2018c4a899b) (w 0x34ba33ec5bd0cf9 0xfac27e4d2f800a 0x374e5348dd289fb 0xf02662c1f71989)) (q (w 0x86470e43c18442 0x38ce1118e329c3b 0x34425a3c221168d 0x2c6674d118022) (w 0x1c6e2dc871a999f 0x34f23e4c2250f91 0x1adc5824d3d8d7e 0x34561108d14960b))) (q (q (w 0x34725fcc1fd17f1 0x9f43124d1d8172 0xc37a80989c6b 0x24a40ef88308007) (w 0x1bd60148bda8133 0x7525edc235182d 0x145dc4e37805e 0xf5a71cc1d71773)) (q (w 0x17546804e3b86ce 0xebc1eb4e3d8066 0x9f41344e3f8682 0x3902721c0711c83) (w 0x2a02720c2971c12 0x110443d4e4587f2 0x4400a885a9c8f 0x17042e1864c9c93)))) (q (q (q (w 0x393620c850c9c97 0x2992727c5a11085 0xca2728c237045a 0x39143004e538052) (w 0x39560bb8c8c9c8b 0xcaa72bc2371ba5 0x360472cc13105c6 0x35f413282149cb7)) (q (w 0x392672482db05c6 0x205a72ece570651 0x1b45e34e5f83e2 0x176c5fd86029cc3) (w 0x399609a820a9cc7 0x3232733cc590b51 0x74a734c1311806 0x39b60568e6b82f2))) (q (q (w 0xffc27484c10b49 0x49c0e84e6f87f6 0x39ce2f686ac9ce3 0x39d66a882350411) (w 0x39de09881371a59 0x1d4273cc0a703a9 0x1ea273dc0b70162 0xb6419247a9816e)) (q (w 0x39fe1c88c569cfb 0x3c740c0131a59 0xa9c15682251ada 0x3c009877a9d07) (w 0x300a742c93b0012 0x39d473b8a270262 0x269a601cb0b0172 0x13ac2844e75815a))))))))) (q (q (q (q (q (q (q (q (w 0x3a1e07881969cef 0x12a744c3831451 0x1e4c2454e8b886e 0xe746bb4e8d8536) (w 0x4bc1934e8f873e 0x3a4e2c38afa9d23 0x240078013041d 0xb5c3e44e958b7e)) (q (w 0x3a6600982089d2f 0x254274dc4eb0d2d 0x246274ec9550cea 0x245a74fc82f0ace) (w 0xc2a750c82d0ace 0x2bea751c4ed09d6 0x38f46894ea58892 0xe9416b83809d4f))) (q (q (w 0x3aae09a83269d53 0x2ba2756c0670ea1 0x14242878a25084e 0x394e0158e529d5f) (w 0x1a5e17082d70d2d 0x3aa2758c2350539 0xb7c7554ea98306 0xe0407883269d67)) (q (w 0xa47564eb585be 0x39167228d829d5b 0x315a75bc2370649 0x2f5a4e5c59d1396) (w 0x64c5e34bd79956 0x1ab465486b09d73 0x169c12881b49d77 0xd643564ebd87ba)))) (q (q (q (w 0x3b0616783169d7f 0x1ab475f83531d29 0x25842748baa9d7f 0x4e469a4ec38336) (w 0x3a3605c8e8c9d8b 0x1ffc00780130fd9 0x1dfa763c7ff0012 0x24c4009800f0012)) (q (w 0x4c004820a9d93 0x3c00488629d97 0x207a766c8ff0026 0x71c4ce8ecf82d2) (w 0x8241058cde9da3 0x4c007800919bf 0xecc112869b1a7e 0x1d9a769ca29075e))) (q (q (w 0x28a42fc86ad0db2 0x5d476746d99da6 0x3b3e4fd85a68ecf 0x3b4e1f583e70a09) (w 0x35da76ac4411659 0xd4c15a8ed79c96 0x382236cc6d906b2 0xa5a76cc215047a)) (q (w 0x2dd276dc22704b6 0x3b76005840509d2 0x219236cca3b0db1 0x243b889eb0aca) (w 0x27aa76fc00f0026 0x3b8600780130012 0x243b881f5002d 0x1f0a771c00f0026))))) (q (q (q (q (w 0x222772c1f503e2 0x3b9e0e081bb00c2 0xa6261fc175187d 0x3ba6002802b04d2) (w 0x3bae0b681751019 0x2052776c63111f1 0xad41ed4eef82d6 0x3bce36a864c9de3)) (q (w 0x7943ec4ef587a6 0x3c00b4ef783c2 0x3bee09d81d49df3 0x1d4a770c91d1dc1) (w 0x24b400780130012 0x3bd677a8ef09dfb 0x3bce77a8ef307ad 0x3bca6b5c0131ad5))) (q (q (w 0x10b44ae4ef3856a 0x540cf495d884a 0x5a470f4ef58022 0x3c0627889ae9dff) (w 0x193a781c1171d5d 0x78c1e64f05895e 0x4b41054f078666 0xd1409f4f098246)) (q (w 0x3c2e006800506aa 0x6ec0db80830b1d 0x30663398c189e1b 0x3c3e21880c70091) (w 0x7540e880eb02ba 0x17043554f11823e 0x17c6ad4f138b8a 0x26b44644d5b80d2)))) (q (q (q (w 0x1b446f44f15929e 0x276c4d64de98b4e 0x3c5e15983da93b7 0xf6a78cc0a719b9) (w 0x278c2a54f1b8572 0x51e080814693c7 0x1d5a3c6c78d0c31 0x124a78ec56d0ad2)) (q (w 0x195c70544938a2e 0x2e4e11c8b929e3f 0x310a65dc0a71975 0x1dc0db4c4382f6) (w 0x286e0bb8a1a9e43 0x74a539c0a514e5 0x27452d4f23814e 0x3c96058829894b7))) (q (q (w 0x32da793c1791631 0x113c2444f29889e 0x1b72796c09f1e57 0x14ec3574f2f82e2) (w 0x37be1188dee9e63 0x360a3c5c2110f15 0x26b2799cddf04fa 0x12f43294f35853e)) (q (w 0x3ce625685aa9e6f 0x16ac2d385831b91 0x3cf65a68b391e77 0x1836365860d0a95) (w 0xa6a5decbbd1629 0xeb46794f3f811e 0x3d0e11382969e83 0x3d1634383530d5d)))))) (q (q (q (q (q (w 0x1b727a3cdc90b55 0x127c59c4f49823a 0x3d3614f83ce9e97 0x37400e841b0e99) (w 0x1b2422f804f09ca 0x71c0e2859d0b3e 0x1de43da81a50346 0x1ce439987050dda)) (q (w 0xe440b4857106e2 0x5d42b18c00809f 0x10dc218865281bb 0x3d3e59c85a688bf) (w 0x34027a8c7691681 0x159465a4f538056 0x1a0627086809eab 0x169a7abcdc90b59))) (q (q (w 0x3722298cc050a62 0x3d662d385a90a66 0x3d6e3a08733158d 0x3d762d487a30db5) (w 0x1944535846f0809 0x3d86389899c9ebf 0x3d22797c16f1e5d 0xd4c1ec4f498236)) (q (w 0x3d962b186c89ec7 0x16aa7b3cb0113b1 0x161c0cd8f699602 0x161c5804f6b8b06) (w 0x2aaa7b6c5a90b56 0x1a043314f6f8d16 0x1e8411586818cbe 0x1b8c37487191ee3)))) (q (q (q (w 0x1e063c08f709ee7 0x3d7a7b8c4bd0b51 0x12ac3294f5f89de 0x3cc61ad8f309eeb) (w 0x306a7bbc4411735 0x306e32886530c3e 0x306c6f2c4b51bc9 0xdbc07382ee9ef3)) (q (w 0x20406a4f7b86e6 0xc947048dcc9efb 0x2e626e6c2371a52 0xdc26e9cdd305fa) (w 0x1c24399896d132e 0x265e0ba83cf0e82 0x3dfe7048269052d 0xc925c8c2571721))) (q (q (w 0x382a7c0c2f905fe 0x2c042d34f83845a 0x5460a880d29f0b 0x24fa7c3c0810381) (w 0x241a7c4c99b14ce 0xb527c5c94b0c62 0x2dc14d47278e4e 0x23c113829a9f1b)) (q (w 0x39c3934f8f853e 0x17e432940e7840a 0x3e4605b8dc08e4f 0x2b127c9c2a307a1) (w 0x18c0df4f958162 0x3e661cb881c9f2f 0x3e6e143827f1bbd 0x24527cec0b70539))))) (q (q (q (q (w 0x18a44824f9f8c52 0x5ac5944fa18c62 0x177e2fa85de9653 0x17d613182a90531) (w 0x331e5508cc70fdd 0x2a865508ad90fe5 0x1fe456cc6311005 0x8940078eca9f47)) (q (w 0x1a341aa86ae9d97 0x2ca62b28b289f4b 0x11426b5c9371ad5 0x824192445180e2) (w 0x20ac0b589149f4f 0x3d467a88d0c9f53 0x15ae2b7856b0ead 0x20722b7c7131a19))) (q (q (w 0x382a7d5c8f902da 0x16e434e4fad8466 0x17b43584faf8b7a 0x1b2422e82729f63) (w 0xf9c2ec42738d8a 0xaf47be4fb387da 0x3ed62b189e89efb 0x3427dbc5651059)) (q (w 0x4c77c4fb98086 0x1c0cf4ef98012 0x20c0dc4fbb800a 0x3efe34586ae9f7b) (w 0x3f062bd810f0371 0x3e9a7e1c10d02b5 0x17e44e24fa7841a 0xb6c748435d86ba)))) (q (q (q (w 0x1dc0694fc58686 0x1a5e34b86ae9f8f 0x3f2640e84411051 0x3f2e0fb81ff0f89) (w 0x1aba7e6c1210ea1 0x5727e7c3550d0e 0x1d4a7e8c4ef09ee 0x35ea7e9c011002a)) (q (w 0x24127eac3a9074a 0x24227ebc9030c2e 0x3a127ecc88b066a 0x5927edcbb5066a) (w 0x4c3b84fdd821e 0x2d827efc00f0012 0x4c3ac4b6182f2 0x360a7f0c00f0012))) (q (q (w 0x244a7f1c64d050e 0x6e27f2c94f0ac6 0x39ca7f3c3bd050a 0xb2455c4fe98d0e) (w 0x3fb634386ac9fd7 0x205a7f7c1df102d 0x186c5d74ff18aca 0x3fd6143864c9fe7)) (q (w 0x216a7fbc62d1195 0x9dc7654ff98306 0x3ff60b481c69ff7 0x34327ffc56f0edd) (w 0x1f12800c5650e5a 0x2142801c1df03d2 0xebc67940998132 0x26ae7ff89aa99e7))))))) (q (q (q (q (q (q (w 0x343e8018d0f0f8d 0x248a7ffc62d0eb1 0x76c41050058c5a 0x40261cf8f1aa00f) (w 0x232a805c1e901b9 0x1fca806c80503fa 0x1faa807c1eb03ca 0x2192808c1eb03fa)) (q (w 0x404e009800f0012 0x40560f281df0fd1 0x40543f581f11019 0x3f8649a8fe0a02b) (w 0x405e3fc851b1211 0x22da487c90f2025 0x146c3e150138a36 0x167c80b84950fca))) (q (q (w 0x1f6c77c50198b3a 0x1fa40fd87c4a037 0xecc78d4ee59dca 0x202c28d895aa03b) (w 0x404e80987f0a03f 0x408615c82c51fc1 0x2f5a811c2bf1b79 0x86c12482531826)) (q (w 0x7ec3f54bd7868e 0x7943e14c1383d2 0x1e52609cc130f8e 0x7c440e4795868e) (w 0x3e0470550258ff2 0x242c7eb86caa04f 0x6f427b8112a053 0x34fc3e44113836e)))) (q (q (q (w 0x40b615c83d4a057 0x1422817c3ad1ad5 0xec4816503189e2 0x40ce2328650a05b) (w 0x143281ac86f13ea 0x11a42c75037990a 0x40ee1ff853ea073 0x40f609a813d041d)) (q (w 0x34da5f8c3b117e1 0x18a44a6503f8b6a 0x410e0c2855aa083 0x194a822c0fb16a9) (w 0x351481b50478baa 0x3ca44fa50378822 0x26246fb8bab181e 0x10446a28c45190a))) (q (q (w 0x40da794ce630b8e 0x86c7d650378b8e 0x41262e085d89f5b 0xf5c10d82331c29) (w 0x2f8a70ac3470582 0x412e2088bab09d6 0x3a62826c4110a19 0x3a6600782250012)) (q (w 0x142428784270a7d 0x263e1f4898ea09f 0x22a2828c41115c2 0x39dc34a4d979b2e) (w 0x17c46c14e77957e 0x415610c82c120a7 0x1b6a82bc46510e5 0x8246fa50598ce6))))) (q (q (q (q (w 0x3d0477c505b8026 0x3be60f490030fb6 0x22a24c7c98f0919 0x2caa801c81502d6) (w 0x19bc28441218242 0x295a595c12f1d22 0x3a44284815f09da 0x2e647054a57825e)) (q (w 0xafc7ef4b9994d2 0x2d3c4b6881ea0bb 0xc9409e8d18a0bf 0x8cc12985daa0c3) (w 0x3f7e4128fde8467 0xf741ce839f20b9 0x2dae5b5882507b2 0x41761f4844f1f4d))) (q (q (w 0x34e2831c1791421 0x8ec6a84d398136 0x36ac77d423b9f4e 0xec462083da9aa3) (w 0xaec7fa83da9883 0x3fd6033819c9b57 0x12a832c18b1919 0x419e06880d50862)) (q (w 0x28e2834c9750d45 0x9647454a398762 0x3c3e0108f0e9d17 0x3ab273dc0b91cf5) (w 0x4a47624ead8396 0x408615f90209d8b 0x3772582cf131609 0xfcc7084ddd87fa)))) (q (q (q (w 0x3af61ab8ebc9c23 0x30c2532ce4b14c9 0x139c7374c3187fa 0x2f262dd8bc89cdf) (w 0x1e2a788c0071e21 0x392c52f478b8b76 0x13e0ef804e94bf 0x3de260dc2211835)) (q (w 0x86476c4f798442 0x374e5348dd29db3 0x3842756c0f11d59 0x10b46184e1187fa) (w 0x276e1c589da9863 0x3de27afce4b1ebd 0x77c5944f79857a 0x2dce0fb8b729653))) (q (q (w 0x3752800c1df2001 0xb468b4dd587f6 0x9f47654d178dea 0x41b630e8650a0d7) (w 0x3492837c5531d5d 0x182a691cd231c72 0x8ea305ca310f32 0x59c5e0423b9cd2)) (q (w 0x4de09b8aac9783 0x3432734c1e10f89 0x2d443f5507183b6 0x21440ec883096a3) (w 0x212c0ec882aa0e7 0xe7c1ce8e84a0eb 0xe7c1ce8d6aa0ef 0x41ee59c85aaa0f3)))))) (q (q (q (q (q (w 0x39a283ec3ad07a9 0x3012734cb5103b2 0x42062d3907f8a66 0x40ac004800f20b5) (w 0x1a6c1ce8bd7044a 0x2f5e13f834b14d2 0x2b4e2d58ad316a5 0x8325a9c5770b51)) (q (w 0x8dc731505b85be 0x25043198904a107 0x294c6e6508592be 0x37444245087846e) (w 0x252c3178942a113 0x253c3178946a117 0x39167228a64a11b 0x423e48f863311f5))) (q (q (w 0xf6222fc45f0091 0x16fc74a8a130682 0x284e15382ad2106 0x343c3ec90071085) (w 0x16ac7068164a00f 0xad45878ed6a123 0x126c3ef47958f2a 0x424e1d88a0a9daf)) (q (w 0x8dc1ed8e091ae1 0x37e47224a139426 0x35c615a8a29154e 0x39146fcc24d1efd) (w 0x18bc45750959b06 0x18bc41450979162 0x18bc4895099904e 0x724727509b9222)))) (q (q (q (w 0x1ebc3d687130ef2 0x35c41d890949c9f 0x35c635e82b51452 0x202a83ad0751009) (w 0x764410509da0e6 0xf9c1fb8b9ca13f 0x364e6c98820973b 0x428614c825b06e5)) (q (w 0xf5a7c1c21b1f05 0x3ca2851c3b1054e 0x311469b9037049a 0xd1c1198dcc9e53) (w 0x16d411b908314a6 0x5a41b850379f12 0x20b2853c391214b 0x2c42854c80703b2))) (q (q (w 0x12cc5128dc915f6 0x143458d8d3a9623 0xab46e64d3b944a 0x1af450950ab868e) (w 0x39fa509cf89206e 0x1a45704e7f8ace 0x15d46ee8404a06f 0x140419550ad8ae6)) (q (w 0x18bc3188900a15f 0x240c319893ea163 0x2f443ca50b1a162 0xd1c7c150b39426) (w 0x29946358794a16b 0x284c15a90b3216a 0x134481886708f2b 0x352432989b3080a))))) (q (q (q (q (w 0x3904190831d144a 0x42541a38d150c3e 0x1e5435e8d710b66 0xc7650982b51c96) (w 0xf6a1a3c4db18a9 0x37341a08d7704f2 0x8dc14b8a532156 0x284c15a8e4b063a)) (q (w 0x20340f687c6863b 0xf723cace6916a2 0x1d9c4204b51855a 0x42d46bb4c559dd6) (w 0x36347258e3f0d6a 0xc748598f89056a 0x38fc51d8d7698d7 0x3bcc70a85c1056a))) (q (q (w 0xc746358a130d6a 0x284e15f83d4863b 0x2e72635c2631d95 0x39aa5cec3f307d6) (w 0x8b47044d719b0a 0x38fe1718eaa9c2b 0x419a50fc135143d 0x20e2734c29904f6)) (q (w 0x1f3a818d00f2022 0x7fc6ce509583f6 0x7f43f650b39b02 0x49c85981d4a16b) (w 0x42e60978a20a16f 0x2fd62b18bf51ec9 0x42ee19580fb182d 0x3fe285ecb0b1a59)))) (q (q (q (w 0x20e40ef881702fe 0x49c7e64d879b0e 0x3fe684a87f29f9b 0x56a85fce711632) (w 0x3f340e850c18206 0x1fca7e6c7ed0ea2 0x75440b812703e2 0x20e2861c06702f2)) (q (w 0x4bc3f64fef9fde 0x62c6d150c581e2 0x5e409387e89b47 0x42e685c87eca18f) (w 0x1ddc3a489750c71 0x18f45bd46398efa 0x18e631c85a10c82 0x84c10b814106d1))) (q (q (w 0x2e7431ed0b91f4e 0x2dee7f888c08c83 0x3fbc0fb81eb1019 0x22fc0f5883e9fdf) (w 0x231c0f588469fe3 0x3f360fe8fcca193 0x2a5e0af8a9702b5 0x3e472a80b91a45)) (q (w 0x4ec3208da303aa 0x39560f587509a47 0x361e7f78d8702fe 0x42d272ace5510b5) (w 0x428285ac85b216e 0x11406950a18dde 0x7402b8a8ca16f 0x267c4b6854b0d46)))))))) (q (q (q (q (q (q (q (w 0xe1438989df12ea 0x1df43b98777070e 0xcfc0ba859d17f2 0x153432d85ce951b) (w 0x96c21d840706ea 0x123c14c84890916 0xf442d0829f1f1e 0x1bbc4ef87830ef2)) (q (w 0x1ebc3d287ad0e92 0x51a2e7c08f0d46 0x25fc3be86790e02 0x24401c849d0b42) (w 0x1d8437986f90dce 0x1d2c38b83f10eae 0x742e785e70bca 0xcfc0ba899f12da))) (q (q (w 0xe6546855f0ac2 0x25ec2028c5b18a1 0x2dba0a3c5b1002a 0x152420289df0896) (w 0x143426284d10812 0x4c4513449d8a12 0xc040ab83688263 0x316c19580fd045a)) (q (w 0x4d417184db1c7e 0x19c435a8f0086d3 0xfec2738e4c8b9f 0x39d46f045e589ba) (w 0x81410386628bcf 0xaac250808c840b 0x10ec244807319ba 0x34942a580b114ba)))) (q (q (q (w 0x1dcc08b84c513be 0x99c2ce8b2916b6 0x2322046c16b0aca 0x253a103c8c70c5e) (w 0x297414f86b913ba 0x196e31786331206 0x12433cc4ed02b9 0x3e5462884dd19ba)) (q (w 0x4bc48085090162 0x196c49f89690c62 0x42640468511040e 0x166418e82672116) (w 0x2362f3800d1f12 0x33722f3c07118a5 0x18bc764465b813a 0x3e54155800e8de7))) (q (q (w 0x18cc498890314ba 0x3bf238bc2670c5e 0x240452e8f950556 0x3aa438b893f0c62) (w 0x1af40468f8904ce 0x18bc3bf408da136 0x36823a5c7530e2f 0x1d86846908b0ac6)) (q (w 0x1e0e1e8829f14bd 0x24bc139c8e704e5 0x158c33a860b0b3e 0x1edc3bc908d2116) (w 0x81c3c187430e8e 0x142428684c509a6 0x1d8428885130a2e 0x3acc19681350c6e))))) (q (q (q (q (w 0x30cc1168d490d72 0x166418e8641026a 0x426c35e808d1f12 0x17962f28d24811b) (w 0x2cfa305c33d1f25 0x2d244ba8741091e 0x25b40ba870d0e12 0x2dbe42488030f07)) (q (w 0x18bc42387831001 0x81c08b812f16de 0x4442c581be8f07 0x3c84c908d076e) (w 0xaac2028bdf1872 0xa64032844b053e 0x2c400885e70912 0x253c7f28cd696df))) (q (q (w 0x2a344bd880298a3 0x2d6c26284c90a12 0x24c4497887102ea 0x1e8c14c44c991ce) (w 0xedc0df86db00c6 0x15742b290990222 0x3c34884c9151b 0x1dd43db8c511b1a)) (q (w 0x123c2508aab0b42 0x44317893116de 0x1b32628cc690162 0x1b361c585630cea) (w 0x13cc1c181bb1499 0x18442848eaf06e6 0x5d45ad8b9b098a 0x3c3488a8d125a)))) (q (q (q (w 0x277c366908d1b1a 0x1df43b987750dde 0x123c2508aab0b42 0x3144496893f16de) (w 0x31a4116908902ea 0x1e0c2f28c170162 0x3e2473a800d0022 0xc74103808d212e)) (q (w 0xd0c00746cda116 0x1241558161151b 0x2f2a5b7c65b0532 0x179c76584af0686) (w 0x13b41168b6f04ca 0x31a45c38c1709ba 0x240c0978bcb8162 0x18bc31989311006))) (q (q (w 0x314628d8511001a 0x18c40978bcb1201 0x3144496893f12d2 0x342cc86cd0a22) (w 0x1012366cf89011a 0x1824390486b90d6 0xcf41388f7b0406 0xf343658cd31f5e)) (q (w 0x1d2437787b712ea 0x1dd43bb8c390716 0x158c2ce82070efa 0x314e026908d1797) (w 0x334e4b4862f1005 0x5d424ec0b10939 0x18c449688471202 0x240a66bc0110c5e)))))) (q (q (q (q (q (w 0x21243198175093a 0x4bc66b893f1262 0x442cc856319a6 0x423428d85111cea) (w 0xc74186909718a6 0x1b3404686b50cae 0x1b361588e14893b 0x423433a838b17e9)) (q (w 0x10042328af697eb 0x314e439848507f2 0x1a842e4832d15ad 0x1ddc3cb89750d3a) (w 0x158c33a859d0ee6 0x172645788b51172 0xc742e48bf5040d 0x21aa2e4d08b026a))) (q (q (w 0x1f2256bc3ff0942 0x120407e8ac505b2 0xe42878109179a 0x159440184d32132) (w 0x2b5c2648147080a 0x240c0988c691092 0x21c4497893111ce 0x2e7431b862f0c66)) (q (w 0x363409a80db0b32 0x3e0a01cc31d040e 0x3f416c8efd1bb2 0x1014269850909e6) (w 0x18c44808c6915ae 0x422c01c892d127e 0x17246c68269212e 0x4d45ce8f89011a)))) (q (q (q (w 0xc742cc849d0c82 0x19d41c58a788073 0xc7484682070ac6 0x1edc6034109865a) (w 0xf346b587430556 0x26dc2b1838b0686 0x233449b8959100e 0x146c7c4831d0212)) (q (w 0xcb409a85110a1a 0x51e3798efc8213 0x4246c68cd30686 0x3aac1168793212e) (w 0x143426980fb2176 0xe4288851b170e 0x166418e8641026a 0xe67c4849d011a))) (q (q (w 0x127401c83690c81 0x1b6a01cc599063a 0x23617482fd05f2 0x426158822d052d) (w 0x423201cc0392135 0xe21b4d08b1396 0x3ec5c6449d8d7e 0xfac53d84888993)) (q (w 0x24c448185c98162 0x2402379c62f0c66 0x24b449f86310b92 0xfac2648fa70de6) (w 0xa1c0df44c98ab6 0x3b24144cd150512 0x240c82e81030242 0x172631786331006))))) (q (q (q (q (w 0x40c09082890025 0x2004318890120ba 0x13242e4892d127e 0xcb419f90991f06) (w 0xda4500855d0ae2 0x81c84b908b0716 0xc747c48039093a 0x35347484121a11a)) (q (w 0x3c3a083430f2e 0xa7c15583fd185a 0x1c422782990832 0x2a32144c6cd00d6) (w 0x297c2a884c90556 0x133c14486f3125a 0x2e1c6a4850d098a 0x422c8468cd3025e))) (q (q (w 0x287c32086cd212e 0x81c09085110a36 0xe47c48599063a 0x1aec01c86b7093a) (w 0x11c21c40398072 0xe5c84c41218bf6 0x131c21f871a8513 0x152c176869d0732)) (q (w 0x205c33a8c5716b6 0x230446888c91afa 0x22ec42c88c7119a 0x1dd43db877313be) (w 0x363c2ce877712ea 0xf3c144908c86d3 0x16743be874906d2 0x2f1c6bf8d8f053e)))) (q (q (q (w 0x3403681830d9a 0xe40b3831d0022 0x1d8484d42899f12 0xa243208eb3065a) (w 0x1fca144c599063a 0x407c4038d9313ba 0xa7c284812f0ff6 0x340368183178e)) (q (w 0xe42cc831d0022 0xda6144851b0a22 0xe41b490c50a11 0xda6144851b0a22) (w 0x422c84689dd2131 0xa6414f82072136 0x42e4033806d0306 0xa2428d836901f2))) (q (q (w 0xa263608039063a 0xda60c981950e95 0x42621ccc48f16b1 0xa7c8468207198a) (w 0x340368185178e 0x292c657443f8022 0x425c10390990cea 0x1d2c0c0908b211a)) (q (w 0x295a21fc369087e 0xe2c2b88a79065a 0x81c84c8cd30cea 0x614845908d212e) (w 0x144418e851b0b32 0x10fc2888a1f0e96 0xe418e828906d2 0xb4e13582d28513))))))) (q (q (q (q (q (q (w 0xdca1b4c3911395 0x1ae4144443f930e 0x2f7c14f8bc6893b 0x81c84d90972132) (w 0xc740ce801100da 0x1902264c49d0072 0x166418e84c902f2 0x18cc48144c98072)) (q (w 0x88c83745518c5e 0xcb419382e9011a 0x16843be874907a2 0x123c25087a30f06) (w 0x2f1c14f90b116b2 0x1b484d9097040e 0xc742648ef5033e 0x12747c482890072))) (q (q (w 0x190403381d485d3 0x2dba264c5990276 0x31444968efd021a 0x258c0978d8d0d9a) (w 0x19c03690b119a6 0x13240cc8df1033e 0xc7417485110a36 0xa2401c8f890b32)) (q (w 0x3469142e9893a 0x127401c82e90b32 0xadc77344c9863a 0x194c30d86d30daa) (w 0x25c43be45c99766 0x12042d082990bf7 0xcb43c985c9091e 0x3634755832b04d2)))) (q (q (q (w 0x6642878d25040e 0x3ac07c8b870992 0xba400680f701e2 0xa2401c8f89063a) (w 0x63c6d142e9893a 0xba435b8288893b 0x425a174c6bd0513 0x13484d908d1796)) (q (w 0x22047e2901e8993 0x42c41cc8cc88b93 0x172484d9097040e 0xa646bf829f0992) (w 0x1904033806d0d9a 0x2e7432b8039061a 0x3e2414486b50b32 0x3aaa174c31d05d2))) (q (q (w 0x3e462d83998b9e 0xa2401c82e901ee 0xe614486bb0b66 0xa260ff81fd0f85) (w 0xba685f81271632 0x7441748fcd10b5 0x431a174c1c3191a 0x430c0ea81f703fa)) (q (w 0x60c6c344c980ce 0x3ac0ae45c99fde 0x1bce0fb87708c83 0xba4264885b02fa) (w 0x11242ad471ba0ca 0x1e0e18e82068ec3 0x1e0e3c181eb1bc1 0xba618e803905d2))))) (q (q (q (q (w 0x3f2c40b81f50f9d 0x5dc0ea80a710b3 0x132626490b501e2 0x35a480ce611ca9) (w 0x16c44db81590156 0x3aac28785091a4a 0x170c7824971856e 0x34944b8832b0f26)) (q (w 0x3c407c82b70a1e 0xadc77a890101ee 0x132481889a10b92 0xe42cc831d05d2) (w 0x1c6c3c142e99f12 0xe618e803905d2 0x2532174c4af1e59 0x17264a284c98c5e))) (q (q (w 0x2dc54f471b8072 0x31aa480c2350f07 0x25c614d829d049e 0x1c69884dd15f9) (w 0x272e0038d16936f 0x42f24eec1f30ee1 0x1ac2454a1f8172 0x3a0c504800e94af)) (q (w 0x297e3428b809413 0x127c0cd84d115b9 0x546d48adc94f7 0xfa42424a8d95be) (w 0x30c42604add87ce 0x147c292886a95fb 0x1ec42e08c5c90d7 0x12ac293886a8f63)))) (q (q (q (w 0x17042e1864a90d7 0x2dbe31386509633 0x33325c0c1351a4d 0x23e440e88a70ace) (w 0x2e768248c84971b 0x31f4689820f1a6d 0x3f5c5c64bcb8822 0x2f7e267819a971b)) (q (w 0x3eb25fac4d11755 0x4644064b919722 0x31460b38ac6980f 0x1012634c3e91d49) (w 0x149c292893b11e6 0x27d4231886e98d7 0x321620489fa98fb 0x323644c8629112d))) (q (q (w 0x1e12657c1f30f85 0x4a473c47858272 0x7bc0fc87c49993 0x31860998c6099a7) (w 0x2ab2657ccaf0fd1 0x19d453c4cd7824a 0x103c2834cdd872e 0x345e1cb8ad49a2b)) (q (w 0x29e2691c1f9002d 0x1ac4355832d0ce6 0x1abc4dd86709a4b 0x22e24ddc68509a2) (w 0x205445888b31a2e 0x349e1248e1c9a2f 0x3502698c5270b55 0x13445cf4d49844e)))))) (q (q (q (q (q (w 0x1b6a5cfc52710fe 0x13d43384b7196e2 0x2bec4f94d4d89d2 0x363e1338c6c9b0f) (w 0x29fa681c1391a05 0x364e1ee83db06ce 0x368649a88ed0809 0x2b8a6d1c5270b4d)) (q (w 0x2d40eb495d92ba 0x2ab609c8aac816b 0x5740b183010229 0x37c67cf89129b53) (w 0x232470ac631117d 0x6740998d4e9c9b 0x18a47f04d4f9b5a 0x8543bf84b71d23))) (q (q (w 0x4e44ff8213042e 0x3aa601689fe9d4b 0x3a944d9850d03aa 0x11a46a7858302ee) (w 0x220c3d988129d4b 0x1ccc1898a2f111a 0xb241e887410e52 0xa7400782270616)) (q (w 0x1b40068d7f158a 0xf1c0bc83bf00ce 0xa7c14c43138c6e 0x32be6698cae945f) (w 0x5e425e8a2f0626 0xf1c1b1806700da 0x175c14e4313998e 0xdc477ac2c91a9a)))) (q (q (q (w 0x1ccc3db8d171496 0x15741e887410e86 0xf2a68bc6bd0d6a 0x2052543ca4b150e) (w 0x2a1a780c7f103de 0x28bc68b8f011dea 0x2df42828cc70626 0x13a427b81170276)) (q (w 0x37a40ea87650806 0x1b40338db91b5a 0x1af435a8ea502f2 0xf62189c5ab02ce) (w 0x84c10b885b06ca 0x7543b2813b0272 0x26cc754850c945f 0x5dc0d78a2f1d5a))) (q (q (w 0x11a40e18d4f0b06 0xc2c1c88fea835f 0x23441b18885077e 0x3c11388a1102e) (w 0x2f1c562829d056a 0x5e400681671afe 0x22c21dfc06700da 0x345e4538a2f8c62)) (q (w 0xf72550caa11109 0xcb45508d7f856a 0x18a446543bf877e 0x2f1c1598ea59192) (w 0x13dc09d83bf0982 0x37a40ea87650806 0x1b40338db91b5a 0xc4c0d7800d02f2))))) (q (q (q (q (w 0x16ac23486bd0d6a 0x1aac3328504835f 0x26ea189c42f084a 0x2b2c28285d10276) (w 0x2e7c52f86ab001a 0x10146f48d4f09d2 0x6bc7898313154a 0x1af435a85ab08d2)) (q (w 0xc4e318877e835f 0x83c6a643bf90c6 0x4cc09c89bb9a32 0x6bc35a81d11b5a) (w 0x1dfc58a8e9094bf 0x1e441098217042a 0x16ac0e881330272 0x297e0d78a5f0b06))) (q (q (w 0x3e845cfc62d1291 0x37a65dd90b09a9f 0x2012551caa306e5 0x297a748c8030c52) (w 0x19420d7c1af0e3a 0xa42864a5f9c82 0x18c44854ea9805a 0x185c7234ef5929e)) (q (w 0x207c64c88288c2f 0x28c41b98391103a 0x1d9c82f870b0e6a 0x203430b884a9933) (w 0x391e420883f1092 0x143433787930655 0x3b544324f058a12 0x4f43a8877f10c6)))) (q (q (q (w 0x2bc41954f2d822e 0x3cb42848a210cde 0x3b5448d4f2d98b6 0x3dee428894f1216) (w 0x2ec54f85d71a99 0x5927c7c6bd1a32 0xa7c1968d0508be 0x117e5258c2d079a)) (q (w 0xad46a685d71c11 0x1d0422f8e4d1516 0x417c64c870904b6 0x15747c7800d1b7e) (w 0x2c6c2018edd09ee 0x1af4284811716fa 0x14146dc8a49097a 0x16ac35a8dad09d2))) (q (q (w 0x7743e2445f835e 0x36ac74a47c583ce 0x353484885d106a2 0x1f147268a8b1d7a) (w 0x292422f87950246 0x3b7427b81af0d7a 0x14245be8b1b0806 0x16ac25e84e90a0a)) (q (w 0x3bd435a8dad1b72 0x353c5c6445f8d6a 0x391c82f870b0f6e 0x185c3fd4b8d9ef6) (w 0x76483a88030ff2 0x3e8448146179c8e 0x117e22f8e479a9e 0xa7c15a8c2d1c99)))))))))) (q (q (q (q (q (q (w 0x96c11b82970e82 0x292482f8c990e12 0x1e5477a86bd1a2e 0x20a264cc6b5097a) (w 0x3e3e40e8f7b8c62 0x32645c6909d0c2e 0x45c68b845f025e 0x36b42748b7d0a12)) (q (w 0x1ad42ae8db90b56 0x24c20d7c1af0d7a 0x16ac58a88ff0c62 0x152222fc1af0b06) (w 0x1764858461782ea 0x10bc21285050cd6 0x2a946a788fe885f 0x117c0d785ab085e))) (q (q (w 0x10be31888a6835f 0xaac33e82ed1d99 0xa7c61c85190a2a 0x11bc196865114f2) (w 0x163c357845508d2 0x17e470284e90cca 0x2fe44848d25187a 0x23e445f87f90716)) (q (w 0x195c2ae88fb11a6 0x2fe222fc1af0d6a 0x2534401867d8716 0x3c125c6c9211192) (w 0x18c45c64c998276 0x143475484189a4b 0x40e220cc13b134e 0x13145e04f939baa)))) (q (q (q (w 0x4a4567874103a2 0xe2c7ec845f079a 0x23e43ea88bf03fe 0x2f060d7855d11f6) (w 0x136c75481790625 0x4a456781d503a2 0x1d2479a86508627 0x151c378876f0c2a)) (q (w 0x2efc4d646f18716 0x2efe1c587410f6a 0x2f04189c3131a49 0x2d0c2c9855d1932) (w 0x2f060d786b51632 0x35c40ea8cb7153d 0x2bc41044c999b0a 0x4ec20c832b02f2))) (q (q (w 0x10643dc835e8833 0x19bc33286af1932 0x17e42fb8e0509b6 0x164c35e8bc11776) (w 0x1ad458c8b43035e 0x19be15a86508833 0x10643dcca390c4e 0x106635a81af0b26)) (q (w 0xe2c5fc8ec51cf1 0x2f0647d88bf1212 0x2dba189cf270626 0x1bc25b7ca39058a) (w 0x37a418946f18882 0x157458c841916de 0xc4e35a81af0b26 0x3c9c28481331375))))) (q (q (q (q (w 0x11a42c78dd509d2 0x6bc2c98d030626 0x18c44a743138d6a 0x1ad41898ef48833) (w 0x277c3088b9a8627 0x240c7ec8bbf1546 0x37a41c588f902ea 0x3c124ddcb190aba)) (q (w 0x2cae0978b2b069e 0x26ee41f89bb117d 0xcd45d88709177d 0x23244a687df02ea) (w 0x2efe3188849112e 0x2efc64cc6311225 0x2c642ae89bb1bd2 0x1faa5dfc9a11f26))) (q (q (w 0x210c41c884f0cfa 0x35c65958d249a07 0x13a479ac2ab1835 0x17e461b8e05001e) (w 0x2cac22f8d711776 0x15744d08bbf1e5a 0x3e4c58c8b430626 0x210a5dfc6b5035e)) (q (w 0x304e60987fd1dee 0x2efa6b8cef91dc1 0x6bc7c985930f72 0x1ee635a8ef50d6a) (w 0x67c0338e8b01a5 0xc0417f8f0d1f76 0x163c357847106be 0x381426d84e90cca)))) (q (q (q (w 0x15746928bbb0bf2 0x26ec3dc85930d7a 0x2c645a181af0626 0x3a9c14b44718d6a) (w 0x2a8c12d865b056e 0x23244a6838b066a 0x32640ba8631112e 0x1bc44874bbf9492)) (q (w 0xcb41aa8d7d1d92 0x13a43328f790d5e 0x2eec2fc8e05098a 0x2d0c4dd8471177e) (w 0x1ee4189855d1632 0x37447c44718d6a 0x374490466591f6 0x29243328c991daa))) (q (q (w 0x163c2748509022e 0x1574238848f08d2 0x3760d786b50626 0x2322238cff111f5) (w 0x2302332c92103d6 0x18c433246f183d6 0x374487c4711492 0x3de206ec1af0626)) (q (w 0x38146bd89bb89d2 0x340c5dd85f9186e 0x2c645a18b2b0aba 0x19f43fd4bbf8d6a) (w 0x3b5448689191182 0x2cac7828b8d022e 0x38144dd800e8cfb 0x19f45dd85f9186e)))))) (q (q (q (q (w 0x2cac2ae8f2d08be 0x2efc35a8b191686 0x6bc18987b901ba 0x230c0f187fc8cfb) (w 0x2cac5df867d2062 0x6bc35a8b191686 0x19f606e87b90626 0x2e34318847108bd)) (q (w 0x14245be812f172a 0x12ec2c784e909ea 0x157406e867d08d2 0x1ee418981af0d6a) (w 0x11a46a689fe81bb 0x3a540078bed0f92 0x95c5b780130012 0x392c58786271b06))) (q (q (w 0x1ad41628cf517e6 0x163c15b883288bf 0x14242cf84e9091e 0x2cb44ef81170ee6) (w 0x234422081eb1736 0x21444a7890b1236 0x1ee422f80dd1252 0x6bc2c9855d0626)) (q (w 0x18a449140dd8d6a 0x22fc0ff87d4835f 0x18a4490431391f6 0x210233ec92308bf) (w 0x199442446f18de2 0x37606e8e468ccb 0x3d8a3dcce6d10c5 0x37468b49bb875a)))) (q (q (q (w 0x1edc30640dd8d7a 0x30a43a0874313be 0x2a9419f8fab1546 0x14941c589090ff2) (w 0x23e445f85270a52 0x23ec481890b11fe 0x3743188aa38aba 0x11bc64a4b2b8d6a)) (q (w 0x14a457d894d1006 0x24c446485a30a4e 0x37459585111242 0x3746a78aa29657) (w 0x2072551cb2b0d6a 0x149455287f903de 0x23ec47f88bf0a52 0x200c0f788289657))) (q (q (w 0x2c645528e4d0c62 0x3742d185290a4a 0x2e36318892096df 0x3745518b2b16de) (w 0x3745518b2b1a9e 0x1fcc0ec88389547 0x78c3f44b2b902e 0x5b41c889e296df)) (q (w 0xad47af44418882 0x325606e85a3177f 0x33e47a086a90a7d 0x2d0c7af82c11dc2) (w 0x247451c83f908d2 0x1ad464a85930b1e 0x391c55180dd09de 0x1547)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,193138594659002634868287946758),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(28,9150620989088540336225),(32,7969898747490334834823),(35,7822338328240803946633),(39,2535548817783202240660741470543901),(62,7121222421509420777611),(70,76473487377727441545355410),(76,9298167906338033598497),(90,932332544376094855),(110,8966113035201755594946),(115,282270278373146871828672757766),(130,64383048328715367900954771),(132,132503433461929),(137,56826155056903920744022156),(144,40047374898444427758836872034806734993),(152,932345738851205267),(155,113811735699591),(163,126455918198952),(168,65591900248762061748813964),(204,981886983952629915),(205,8412728724089973891266),(213,121508115734677),(215,131956428595296),(218,8154433764214355206280),(256,1324114368224616454),(258,203417369329699),(259,15436611648),(260,873790146729820294),(261,873792345753075846),(262,873796743799586950),(263,124804368777350),(264,14647165183078376472610),(265,873791246241448070),(266,873793445264703622),(267,873797843311214726),(274,107214464712872),(277,194620672491619),(281,1040455771018895529),(285,8523269561548874702986),(286,1035927981128999046),(304,1342130966025822218),(308,102266125508746),(313,63140865388219903370051416335550390344),(324,684626314707607585),(361,2312442299146564760276648040136722),(362,11289920815357093109778),(370,851282596369686674),(371,1089971177462849682),(372,1085487920612253835),(373,1089973376620322962),(375,282280554205729115229634494482),(378,114859759342597481028821024),(393,8265069192107898028065),(398,16644579511),(419,1094501716937072787),(420,869296444452053046),(430,136905372278937),(433,1116998273120780440),(435,1116994424628682904),(436,2535600816706162261670368614023197),(457,37781330205425513064038426),(460,614091710067995922969189040275),(479,113259496685702),(480,76473561164692741804105885),(504,14794739153262386675778),(517,1121523315976560841),(524,16912449615),(529,127243279833567804797796360),(535,113262180786234),(542,2028466290842674116885172300431366),(543,1589803657770385434),(544,309517351981630540618521722909),(545,127007620407462),(547,12175328513094859710474),(552,130305953980587),(553,119860459298954),(559,15033311328),(568,8265069192108837552161),(585,12987052816778052313120),(590,986388934379659398),(612,16643981415),(613,1522266157712302098),(614,34458075586179676921987090),(622,1089990970819895442),(638,1026940026213752974),(654,297135835857880420980431011864),(664,9187564041576979857602),(666,9187505488733100589209),(670,136902151110809),(679,995415928669298886),(680,1687655),(681,133055739748507),(693,123314123386407213708361757),(695,15975290212992829071374),(713,1135030266232520860),(714,133605361385622),(717,37783396492999085485949016),(727,13356465085861937627178),(728,14295441555),(729,1884387),(730,1982691),(740,16644882552),(743,74962366951659658565591218),(751,1121523314097201318),(754,73148498570856949995421830),(755,114363102224523),(757,13282160193960348811304),(762,102815948218510),(765,1589867979603378208),(766,1117024664621465768),(767,1080992019110232232),(768,1117020816129196200),(769,1117024664621220008),(773,11806461178465904492561),(774,7708172341677700124820318760296474),(777,14564114486),(779,12765561280206010277919),(780,13429734148749316948012),(785,138554573168812),(786,131957301805228),(787,138554371711148),(794,1751961834812653646),(796,36574175444400737622622240),(797,136902151209143),(798,74960559017599351705911430),(800,7969691581907475783816),(813,132502560841867),(814,13651153631026661310546),(816,13651153631026661179442),(818,1008911880251326497),(823,132506990543041),(827,13872496542212319518776),(828,7969952822571901829256),(830,16107962464),(831,2515308503280075497729613917339700),(832,921139219441970303187357696050),(833,9335174030106943537182),(841,1135043461982863572),(842,1117027414004367540),(843,623997043402050974995499638963),(844,1135043461982617780),(870,132503433453707),(876,139104932995265),(878,14351864145614343323654),(879,1715937986266988600),(880,10671571097),(881,14315123789751604543522),(882,14942159955973048975366),(883,15089733908562725388294),(884,15089887040847405711394),(885,3449143),(886,3514655),(887,3547451),(888,8043645194133748531233),(889,47153494035810483368894497),(890,14094033031),(894,3449113),(895,3514649),(896,3547417),(897,3416349),(898,3514653),(899,3547421),(900,3383583),(904,136905573728409),(905,3547423),(906,2271889873848535090615370251567138),(907,80273610948711),(908,3187043),(909,1117019163707097185),(910,10671571083),(911,3186983),(912,262473513392650549699564290058),(913,3350827),(914,3186995),(915,1121528812326486185),(916,3383607),(918,1292586425543950368),(920,3547447),(921,3383611),(922,3416379),(925,13872496542762679066649),(927,80273610948709),(932,3547457),(933,126453636219014),(934,2028448957264014187361744988487686),(935,14942313105852063088706),(936,711649014735487006),(937,1035908187906162790),(938,1089951383434608754),(939,15052993570294320398402),(940,1080944184179867760),(941,3187019),(943,3481935),(944,8117553796213210980506),(945,3187027),(946,10671562894),(947,981870484633411611),(948,2842911),(949,3039579),(950,3514715),(952,702641815480746012),(956,3514721),(957,1116972981198831736),(959,80273610948714),(960,8276139231400080858977336694308914),(961,932347388588277895),(962,10671497351),(964,3383659),(965,277331515939561726010775109666),(966,14905473674646081077292),(968,125903880405126),(969,136355079839911),(970,711654513233231905),(971,3383667),(972,3416435),(973,3449203),(975,136902151209113),(977,15906513073),(980,114363102060679),(981,29319808829436374502596625),(984,76171477306276165937881288),(985,11585118278274758623261),(987,3416445),(988,7600774717030548947022),(992,9298244482376448442537),(994,702640711069343775),(996,1026919683100868776),(1014,684627416971264024),(1032,11806208973589243494429),(1049,1085489020191482032),(1065,819735405792378934),(1067,837749804301860922),(1068,864776900026572833),(1069,864771402066083904),(1071,977397129965658290),(1073,927821796849270862),(1074,981864992377716826),(1075,8265010638717283434592),(1076,27808651491841852848709646),(1077,626470506145563418837789565122),(1079,1040451374650351820),(1081,981899081869263046),(1083,1135039612819472588),(1085,4612172457219889520669),(1087,9187573055923462799573),(1088,1135006073687965820),(1096,127558852821161),(1132,3121499),(1135,990879339733221515),(1136,106114684657821),(1152,932347389729128583),(1159,1008919579114848289),(1182,123708951339167),(1198,73450656270317760810721474),(1199,15436726385),(1200,1026942225639678146),(1201,113813011112078),(1202,2629919),(1203,1445673074652561430),(1204,9150621011629736509529),(1205,9150666047626010296409),(1206,10551947470165694996502),(1207,113813212446865),(1208,8412557572458780344462),(1209,1292568830941724704),(1210,3449209),(1211,3088705),(1212,36574286156377732283760672),(1213,1026940025743884441),(1214,36574286124867380446691360),(1215,36574286124865180886564896),(1216,8486484160886587252763),(1217,29319845686869884500393998),(1218,3088695),(1219,2892091),(1220,74962256293719262832951494),(1221,118761216139399),(1222,1040456872140914830),(1223,8412692695292820635790),(1224,8412670175645416308881),(1225,8855139778499468304443),(1226,10671513742),(1227,3732416480631746550397719739105311),(1228,1026932878515314823),(1229,16108011627),(1230,10551947470165694996494),(1231,86441775180659589822799886),(1232,1008911880251637793),(1233,932354533937168400),(1234,981898531575742554),(1235,100615985512590),(1236,11437526296992653131814),(1237,309517351944682983435171766286),(1238,11806479192865622130736),(1239,1135043461982617785),(1240,132506722082992),(1241,14027399318),(1242,72846193301955953345216706),(1243,1089990970483851399),(1244,10551974489564368805902),(1245,136902151151773),(1246,2629947),(1247,1445688469694595114),(1248,309514328670813196232205615135),(1249,127558852821175),(1250,136904768422041),(1251,19647258394216945615552526),(1252,123709018415257),(1253,1089990966658588807),(1254,132506252411087),(1255,13892837530),(1256,113813011087499),(1257,905310946544746632),(1258,2892097),(1259,1445708812874547232),(1260,132506252411081),(1261,37782916774043986778587184),(1262,47153494035810481221148689),(1263,3383643),(1264,1589821252104241226),(1265,27808651491857247890653210),(1266,2580767),(1267,29319845686888028321480733),(1268,1134987379708313724),(1269,1008886590141939808),(1270,9298028310144627409052),(1271,68917073748282960456048834),(1272,76472970819354333076381890),(1273,9335079445721628926146),(1274,127007553347786),(1275,15101296793),(1276,9335079445721024839833),(1277,9335079445721964413122),(1278,29319845722916825407553568),(1279,64080595611984007657504902),(1280,309521584070535900715876286496),(1281,2629943),(1282,19647073926779507122053142),(1283,2547999),(1284,8412584591306959995019),(1285,12953551021),(1286,16980123821),(1287,127005875388566),(1288,113810125045899),(1289,869298094524932241),(1290,113811266027679),(1291,14315123807345938333762),(1292,131955221053470),(1293,87421711753363),(1294,102815008759955),(1295,932332543839125638),(1296,824241204979908742),(1297,87421510402187),(1298,1597590),(1299,113810125045910),(1300,132504104698040),(1301,2580791),(1302,14698143891),(1303,12482895930),(1304,3416411),(1305,114363102470286),(1306,1139547611231748312),(1307,132506654916777),(1308,132504104575133),(1309,139104395731117),(1310,954867036932235413),(1311,16107421726),(1312,16108011715),(1313,127558852591799),(1314,127005875323022),(1315,126457662914590),(1316,13825720350),(1317,1134992872366907451),(1318,8486340029205837258813),(1319,8929061886975671803965),(1320,1134992875118403645),(1321,15503745190),(1322,19647110820264355939139598),(1323,936862535571259531),(1324,8265123215508995563547),(1325,102816149545099),(1326,113812004274315),(1327,1085481871889268902),(1328,118761551216787),(1329,5050916748228279694518374927663136),(1330,9150670557827942449320),(1331,1966183),(1332,16711983288),(1333,132505715417264),(1334,72543814295617704243101838),(1335,1135030266030686301),(1336,1080987070167130256),(1337,1040445877024596103),(1338,1116998273120780461),(1339,14497112214),(1340,37783211921949166198521888),(1341,73450656270311162935525526),(1342,65289669010057027776749704),(1343,9298010295746184970396),(1344,138554371571884),(1345,37783396497499936803749944),(1346,37783396497499936804012088),(1347,623968930305139101836910133274),(1348,19647258443769736931311642),(1349,869296994879168658),(1350,8412728721340858810515),(1351,3121467),(1352,9298275992726473170974),(1353,3088755),(1354,55617118538808251510825103),(1355,55616786497414924738887814),(1356,1116998267818156087),(1357,8265127720761850642528),(1358,571996609764109550677930729494),(1359,102265722617994),(1360,9150449851754151936057),(1361,73450397984367283469549627),(1362,8412728729037172129949),(1363,76171218835662161023672476),(1364,6863008486290155315225),(1365,8892357580805304344770),(1366,13892837511),(1367,96722330575259264627376160),(1368,72846488503903778604712080),(1369,11806461178466844147744),(1370,1589837195895308344),(1371,9529810983),(1372,18136064262251954405949466),(1373,7084261359569871495198),(1374,1116999922856960055),(1375,1117027414004408500),(1376,19647258430258388293386262),(1377,12684992654),(1378,11409891470),(1379,11585073225236054728730),(1380,7121204400513036157064),(1381,1026942225169916054),(1382,1085497268072218825),(1383,118761349963929),(1384,1085491220020134095),(1385,68009751991583457846370444),(1386,14020088508102268911676),(1387,5132063720829625326864846963671234),(1388,10201194520),(1389,932336942758183047),(1390,13960339651),(1391,123708951306390),(1392,127007486197902),(1393,8412728729038447247554),(1394,7084252354570109820987),(1395,14094229639),(1396,8412710712439907877058),(1397,69823878671839741628178578),(1398,114363102478495),(1399,132505044336841),(1400,14496882823),(1401,14094508182),(1402,123709353934998),(1403,74962293209726508034818248),(1404,9039931536143424225474),(1405,1026944424662892738),(1406,623997044361407779714067169424),(1407,8043730777923791315082),(1408,9187505493132019597506),(1409,1026942225236975816),(1410,1121523865262686420),(1411,75264635363109006095352008),(1412,1693488158186733624),(1413,13893132447),(1414,1085491219147604166),(1415,12953493680),(1416,1026944424125579409),(1417,9150454358654328406168),(1418,8892357587952331268290),(1419,9298280542513307254996),(1420,16175112400),(1421,15101264077),(1422,100617260679225),(1423,87421577486478),(1424,12953518253),(1425,15101296841),(1426,136905573990569),(1427,1292586425544015904),(1428,3579078226246335963158),(1429,7084261378817700397089),(1430,27808651491856696322809878),(1431,309504657042854804172140847118),(1432,123709823754385),(1433,16926990841650492131688462),(1434,11806479192865420607517),(1435,1121528813870252208),(1436,8412728726838417309849),(1437,132505110650929),(1438,113647919311233919278841905),(1439,7626978365443625745080110658355225),(1440,104576031414278396255133725),(1441,9298244508218461757648),(1442,66498742214450520209424524),(1443,72846340898429289400500397),(1444,29319698112917294823981078),(1445,29319698112917294823981070),(1446,123708816728209),(1447,10551803340134145040406),(1448,12953518249),(1449,139103322202320),(1450,127007687565462),(1451,12765709902292852490266),(1452,114363102093451),(1453,29319845736440270149648410),(1454,900821639964467334),(1455,120407194837134),(1456,716158662482206859),(1457,1292563883072307222),(1458,1085494518957400233),(1459,106115221495953),(1460,139101174431901),(1461,869297544768921628),(1462,932332544376094859),(1463,5756068733877083168796),(1464,626472924513770026206316077244),(1465,4612122915974116999197),(1466,14497235079),(1467,114363102478471),(1468,932356186828890247),(1469,8043645193034236928064),(1470,8486475166888452751554),(1471,1121523865061089449),(1472,8486488675486767669382),(1473,136904298954960),(1474,123709823778905),(1475,14094090329),(1476,1562802403186180128),(1477,824256049930616982),(1478,15033172047),(1479,1121523315976634537),(1480,8929264587446643253417),(1481,127008761307271),(1482,1121530463808970968),(1483,7674534665130284777607),(1484,5111783787408652625982233968566452),(1485,12765561280205473407007),(1486,9150666051479267909830),(1487,16106995791),(1488,1121530461929537689),(1489,1697892797673570336),(1490,106114683740217),(1491,15101239504),(1492,1585381974309797920),(1493,127008090243279),(1494,1418702609883824188),(1495,1121528814205984976),(1496,10551893412126692425745),(1497,596758433233301074223644999712),(1498,819754099772031030),(1499,1950076232918024206),(1500,981886983818403975),(1501,76171514199764864455123152),(1502,616567590700032066023480500418),(1503,8892326058356624605377),(1504,337597330548104728787590117557056637091899),(1505,114852565067372739238002739),(1506,14497136663),(1507,873795096142897298),(1508,277331515939597768003812868140),(1509,8523368653385798598790),(1510,710650428004830577800832614425),(1511,15101296853),(1512,132504104689837),(1513,14496743507),(1514,114857140314784724117061689),(1515,76171513983568989845381297),(1516,12765709898993713274909),(1517,8929061901821495361671),(1518,132506990542953),(1519,68917073739271363154796738),(1520,9335079443521531822237),(1521,1089990971088339142),(1522,1085494518957547718),(1523,132506655146185),(1524,132504104698001),(1525,132506990485703),(1526,132506990485680),(1527,87421510426766),(1528,8412584596254762442891),(1529,132504104665233),(1530,1094501717541298383),(1531,96768164503687),(1532,4464548965583463874585),(1533,127008761258150),(1534,1135043461982617789),(1535,127008089751687),(1536,29319845686869884500394006),(1537,932346290217672842),(1538,8892357587952868163778),(1539,5829873719072537124887),(1540,1085492869623152834),(1541,8929206035155674341577),(1542,133055538405577),(1543,1089998118048170185),(1544,1135039612752363721),(1545,1008893188151312417),(1546,8412710713539151020189),(1547,8929061901822569136274),(1548,136901546647641),(1549,75264524556531677361733805),(1550,1121521666105114818),(1551,127008761307241),(1552,76171514204269013838307544),(1553,623997044361412295409798979800),(1554,9298280542513911234761),(1555,1121523865061171353),(1556,11806479192865622130720),(1557,8597223188622178967702),(1558,11806479192865622065184),(1559,1139547610493149365),(1560,1135044011537080521),(1561,842273746773524627),(1562,102816619479187),(1563,1121529912375042229),(1564,309514329630174497402702397472),(1565,8892393620597372199057),(1566,5050916748228279694518374927654944),(1567,86441553675610017862246425),(1568,990898032504709268),(1569,932347937874485393),(1570,127558852821199),(1571,11584893080700599877643),(1572,1121515068766748853),(1573,9335174029561080512725),(1574,9039931532844889342146),(1575,1085497266528428177),(1576,11585253399457786454071),(1577,74962293182698311858643142),(1578,981871590654828571),(1579,14020088512500852293692),(1580,1026942225639629000),(1581,133605159788691),(1582,1135039612819472587),(1583,1121528813870244045),(1584,133605159592083),(1585,1085495067505270953),(1586,14020088509751536091179),(1587,113812742332555),(1588,8412728727938801459403),(1589,1013429227398725752),(1590,1035927981263011974),(1591,1121528813870399695),(1592,66499000698578623949652111),(1593,66499000698578620929720463),(1594,7379494858986439647366),(1595,309519768837001462063827255318),(1596,1040455772629557383),(1597,1089990971155439762),(1598,1040453024588890319),(1599,127007485812883),(1600,8043712772873949134986),(1601,9187577545775973195927),(1602,76472970819354332942098626),(1603,1121523315305160857),(1604,972861642084868232),(1605,8412728728488221728962),(1606,16107618358),(1607,7121258450306439741580),(1608,1026944424058912962),(1609,118761350357193),(1611,119861331747017),(1613,9335174022963675136194),(1614,16926990841650492131713038),(1615,9335079445721964552386),(1616,596757225045801650684908077250),(1617,1121528813870399686),(1618,75264044999737504878420162),(1619,1121523865061171369),(1620,1135041812513890484),(1621,76171514204269013099806900),(1622,1121523863249158325),(1623,702645114417717281),(1624,113810125013137),(1625,111611974123661),(1626,12765561280206010277917),(1627,116009685147786),(1628,118761148563591),(1629,102815008792721),(1630,113261912350774),(1631,13825916982),(1632,6715331001493094449206),(1633,123708346933398),(1634,4612122915974116933661),(1635,1116992773347090489),(1636,10671562897),(1637,65894168840374084862853258),(1638,14020088505352482938909),(1639,1026934524561440903),(1640,309517654212968340240143351840),(1641,702640711069343769),(1642,68917073725758914401157277),(1643,113810125037703),(1644,114363102445727),(1645,12214657078),(1646,309521584070553915114117136413),(1647,8892204447968384860294),(1648,8412728728488557273282),(1649,127007687565335),(1650,123709823770769),(1651,13872514559911175979096),(1652,106114684625049),(1653,1085495617328038030),(1654,8892380109250009637006),(1655,132502762373262),(1656,106114214731921),(1657,139101174407321),(1658,106114483200145),(1659,990894734506696851),(1661,113811265994897),(1662,7121294492848293650486),(1663,990895282651816076),(1664,1049465169229701254),(1666,127005405561001),(1667,7121294495598012334134),(1668,66498447057536491931697290),(1669,716156463526002742),(1670,10551947455322220896270),(1671,711654512695975969),(1672,68916852369334729495330955),(1673,972886384183664778),(1674,972892981723054215),(1675,13825949754),(1676,873796744135131270),(1677,8486340043503045820550),(1678,981898531509100682),(1679,102265722724494),(1680,125358218403975),(1681,44131105699797613446176793),(1683,1135044011469643943),(1684,127005942538390),(1685,8080619775119255486618),(1686,873778601589293190),(1687,114363102314635),(1688,16711950544),(1689,12550660243),(1690,5866749245605387747352),(1691,127008761307302),(1692,120407194738827),(1693,8523422706478408695958),(1694,108864201736338),(1695,15369437304),(1696,11437499272096421175334),(1697,1044961022799634534),(1698,15369625702),(1699,127558852665510),(1700,11437733490063571353655),(1701,127008760782983),(1702,1094498969097773234),(1703,16107814991),(1704,100615985447057),(1705,1135039611141693582),(1706,1121528813870399654),(1707,68917073748277462763585693),(1708,68917073748281311054282909),(1709,584376614251204040031361687691),(1710,1121528814205796553),(1711,8264843975289668640829),(1712,87421443252359),(1713,7600896314770914394139),(1714,8855274911783164182555),(1715,12987070831177165439005),(1716,1089968424253653008),(1717,1089970077414260850),(1718,1026926829993599111),(1719,68915929924028158407221394),(1720,4543737650481146651058823999266847),(1721,10671562887),(1722,120407194804371),(1723,1026919682899542184),(1724,56826413423925238221193367),(1725,810742502202261534),(1726,864790096045736000),(1727,16174817464),(1728,864778549428609088),(1729,1135039612819210412),(1730,873797844183695503),(1731,9335079445721024921794),(1732,12416532649),(1733,100616455315603),(1734,1139547061341700269),(1735,8486344547101800751238),(1736,8264857502583775559738),(1737,623996740321928747607938793624),(1738,72846340947976033335263408),(1739,8265123232005697019962),(1740,10671595667),(1741,1013422628717961364),(1742,87420973473808),(1743,10671571079),(1744,1080980472493310064),(1745,16711950556),(1746,12282380423),(1747,9187519004479986278547),(1748,65289816381322892860866696),(1749,132506721984685),(1750,9298172442927037055132),(1751,53199082445646305766228104),(1752,102815478538382),(1753,6789199049178161004692),(1754,103916399698089),(1755,995390085313699978),(1756,1135028616763613340),(1757,1135030815786868892),(1758,136902151110825),(1759,7969939295830436675730),(1760,127005405331591),(1761,127008761053319),(1762,56523923687570854990979102),(1763,1044962120163614886),(1764,8412728724089973784721),(1765,11812397191),(1766,1040438178900009136),(1767,1085466478122352670),(1768,824250551633797150),(1769,623997044361407791257462661287),(1770,1008923428546789520),(1771,828762948696940715),(1772,12483764393),(1773,7969898747490334834833),(1774,1135039612752502985),(1775,1121528814205984944),(1776,15436333086),(1777,72846193360509896266252482),(1778,8892357580805304238225),(1779,1139547609419653289),(1780,76171514199763214717812942),(1781,9335174027362191507637),(1782,599232500292505204447992463560),(1783,136904701657257),(1784,16107913306),(1785,123708951314577),(1786,1121502422369714342),(1787,1117024664621293736),(1788,1049440979571277993),(1789,8597218681173321253006),(1790,1080981022584717456),(1791,8080547694432385982598),(1792,1103483076057931942),(1793,8302021236950171861131),(1795,139101174431917),(1796,11812520075),(1797,8929061902373466046630),(1798,941344690761965702),(1799,7121294485151041167390),(1800,132506252288153),(1801,8892199937224012447774),(1802,113262583439424),(1803,15637749902),(1804,7158052855962716422278),(1805,981898531710288010),(1806,1135044011469701289),(1807,10551785325185745502233),(1808,102816149659787),(1809,2711851),(1810,896308694488260742),(1811,68916298863415429503811720),(1812,8892199938323725557814),(1813,918845935957803149),(1814,7121262966551994310710),(1815,8412728729038447386818),(1816,1013429225384230936),(1817,75263159416390583672053896),(1818,131957301805227),(1819,91819892392071),(1820,65893320073950822701056135),(1821,74960522106096258035064984),(1822,128106460790951),(1823,133603012305043),(1824,130304611582118),(1825,130305752514731),(1826,76171477306276163790143656),(1827,1966286),(1828,601696894284350885131875041344),(1829,16175112368),(1830,13825998912),(1831,933474495296642634549762899982),(1832,74962293209725405503029415),(1833,101167351849095),(1834,58034269170230913495998497),(1835,9187577558970179969191),(1836,1094475325906346131),(1837,73449327915563028776607808),(1838,9187577558970179969174),(1839,7084252339176946802713),(1840,873795095136190603),(1841,9150666051479267508390),(1842,7158160953349493571718),(1843,8412728726838685819080),(1844,53199119393181497205833862),(1845,87421711663243),(1846,10671595659),(1847,8855450582408893153424),(1848,100615985512601),(1849,1121530463808970936),(1850,100615985512587),(1851,1117027414004105366),(1852,10671538321),(1853,113809252540446),(1854,828762948898177171),(1855,114852565094406981922807837),(1856,564559297457987292908827525254),(1857,1026926829993599118),(1858,1116991675178483832),(1859,8043492070650799120522),(1860,132504104665149),(1862,9150634513636217192607),(1863,8412584596256037666984),(1864,16107372568),(1865,8412728729038312980637),(1866,124806650757288),(1867,8412557571359201657000),(1868,1026919682631073959),(1869,1135041812513841332),(1870,9298249016208954138736),(1871,9150566931049000927325),(1872,8929206002164486258781),(1873,7859263338288086687922),(1874,16107700288),(1876,14496686215),(1877,101167352135827),(1878,85222285762590),(1879,1026942225169875094),(1880,100616723611783),(1881,102816686727315),(1882,6936818046012461760659),(1883,127005942538418),(1884,8080547705428643233947),(1885,9298280542513306992820),(1886,1013428676367556761),(1887,9187577554575019221164),(1888,11437499272096421175318),(1889,69823878811473872615497922),(1890,87421308977176),(1891,810742502202212376),(1892,98967590600810),(1893,1026919682631098536),(1894,927840490828922958),(1895,9335079445721628868802),(1896,86446239585456102966550542),(1897,1769667),(1899,648580475862655057),(1900,69520392784293677667336326),(1901,11811512359),(1902,8412710711890152063111),(1903,564568365803622983227350941789),(1904,1008905284121591904),(1905,564555065922452715531917860897),(1906,702645114417979425),(1907,66498447197157976588845200),(1908,837766299258249351),(1909,711654509138894875),(1910,119860592730202),(1911,6862891406993494630427),(1912,16174817468),(1913,139104396050625),(1914,16913121404),(1916,477896845173195353846318374943),(1917,12282224782),(1918,1035926881885814886),(1919,10551803352778528759833),(1920,6862891440529069260833),(1921,1026942225169874967),(1923,11806208974138932191257),(1924,873792346222944394),(1925,9187311814154826997899),(1926,5111721883152100232445456947511441),(1927,114910240563337),(1928,7969934784534295027859),(1929,16711983320),(1930,96723363592932890121797680),(1931,12953550993),(1932,132502560956561),(1933,106115489964177),(1934,123315045737123898500644930),(1935,6863017558368784269427),(1936,6936682921528617214091),(1937,10671571089),(1938,113811266027659),(1939,87421711687819),(1940,9150675063626660593871),(1941,986402681496125579),(1943,117570471193471488694116358),(1944,1121530462734917785),(1945,76171514199765414411894955),(1946,9187564032779745771693),(1947,1085495068646047889),(1948,123709555335313),(1949,8412728726287990104209),(1950,8412728714190879137937),(1951,11812519951),(1952,106115020071065),(1953,11812552743),(1954,1121529912375124149),(1955,8412728726289198366865),(1956,117570471175457090184601610),(1957,68917073730263064254103705),(1958,1441249191900184608),(1959,8412728728487684751513),(1960,264946977058585738679398146062),(1961,1049465169229701263),(1962,12765583798204147130397),(1963,68917073743777711762456721),(1964,8412728728487013326993),(1965,11843327642267988451354),(1966,9335151503315935133873),(1967,8892326058356624605360),(1968,15975290227836303171598),(1970,14020088509750865256508),(1971,75264524628598617919791298),(1972,9187505493131415617730),(1973,75264044999739703767351453),(1974,9187505493131415535773),(1975,626472924550663518751311913154),(1976,132506252443793),(1977,4125806661722910743014263376384913609589063714),(1978,1085495068646301872),(1979,104576031414278396255363103),(1980,9187564032778806075537),(1981,10469629980),(1982,8892267487368790024334),(1983,102266393952422),(1984,103916131229862),(1985,1089973376754573481),(1986,9187505493132220924098),(1987,8117414164280441471121),(1988,1966310),(1989,16242032754),(1990,113811265994887),(1991,13825703964),(1992,127007485984903),(1995,66497856824778177679360139),(1996,7600761188634916823101),(1997,1121528813870096557),(1998,113810863341703),(2001,13825671192),(2002,1139547609419391129),(2003,7158165463545855164550),(2004,8855419025868774957083),(2005,8043708243427744768027),(2007,206716307021912),(2008,1121528813870317752),(2009,15571148995),(2010,76167713706561583562072155),(2011,8928926755895965884507),(2012,6494015106405159256204),(2014,8117490716677812420753),(2015,1139547609419653304),(2016,8080633257327412322444),(2017,6789217056979600720008),(2019,7674552679528794251400),(2020,927827291252809756),(2023,1121529912375025817),(2024,995412625906122888),(2025,126456924520550),(2026,6973711525362110013470),(2028,9150512902143969075257),(2029,74960116241692341310070841),(2030,7969952807728763314312),(2031,810742502202245148),(2032,1080962878159519856),(2033,1135039612819316912),(2034,1135026959979126877),(2035,5111711971772919562686222809907348),(2036,9187573055923462537397),(2038,1121529913448792245),(2039,864778000343506977),(2041,9335174030110903369933),(2042,8043618171440365453455),(2043,131954280882240),(2044,7084234350619175419937),(2045,1026919682966642856),(2046,10551803340134145040398),(2047,1080944184179867727),(2048,3579078221848289452046),(2049,8043618171433854951451),(2050,131956428505167),(2051,1008893188419747873),(2052,106115422855313),(2053,309514329630138465305269288977),(2054,8855301930079440609313),(2055,864774697848676383),(2056,711652310518341665),(2057,9150422813660022513722),(2058,711654513232846881),(2059,9150512885652569923662),(2060,871584748658467005220858331168),(2061,810742502202146832),(2062,139101174341777),(2064,869293696008462448),(2065,136902151053457),(2066,7600761203479598972961),(2067,8929075414271926919334),(2068,114857251103380087652335676),(2069,6789212565475876470904),(2070,869295894763380881),(2071,73147133381172415805235314),(2072,864778000075071521),(2073,1085481873164558512),(2074,8892371094902654230704),(2075,1040445326933450891),(2077,9150593986187239162008),(2078,124806851911818),(2079,133056410804390),(2080,16643981425),(2081,8117553796212875042955),(2082,1040445325389774995),(2083,8892371089404491858087),(2085,9039994594235728462031),(2086,127008090218646),(2087,9150593983438795243670),(2088,8523422702080093708430),(2089,9298244507665215881385),(2090,1135039612752240809),(2091,8744738590020196720838),(2092,1139540462862303349),(2093,7158178974346951868550),(2095,86446239585456102966550550),(2096,7158165463547197448330),(2097,113810125070475),(2099,53198934853679317580349574),(2100,1896081970556502072),(2101,1067478468093370536),(2102,1139543210835968173),(2104,10551947454772330766350),(2105,9297870667660967288857),(2106,8855148809893817745441),(2107,9150454359204419666040),(2108,8929093430319905046642),(2109,8412728721890614984857),(2110,869295895300407453),(2111,72846193360509896333213849),(2112,8892357587952868016281),(2113,9150666051479267631272),(2114,16108011726),(2115,127005942538416),(2116,100616522416158),(2117,16242229362),(2118,16913318012),(2119,126458871267424),(2120,557138306461838821665126088838),(2121,12953428125),(2122,7084198295981418356761),(2123,15436562490),(2124,15436316700),(2125,15436824666),(2127,8264843959342521901081),(2128,15975673079436241494042),(2129,106115221528733),(2130,11584825526706189361181),(2131,11585118260681968443421),(2132,8928926776787827171359),(2133,1040438179503988905),(2134,623994626103886146435678953666),(2135,977390532828741798),(2136,1884366),(2137,7084265876919165919265),(2139,7674750842310646415500),(2141,8929174493463661822102),(2144,6789108968389319221384),(2148,8486367051903113371681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577892,get4 s2577892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c9c3fc852f1781 0x22fc61c831303fa 0x1664288890b11f2 0x23225e0c29f0d6a) (w 0x1d246168c958c62 0x14442ae859d0efa 0x7440bb90b29933 0x200a67cc12903aa)) (q (w 0x14fa681c8c903fa 0x164c64c8cf91bd2 0x163c234840107f2 0x2f0420c84ef0b32) (w 0x164c2ae8f5f053e 0x13bc2cc858f08d2 0x2f0635a8aa301ba 0x35840e881770f71))) (q (q (w 0x7f479387f91d8a 0x1ef43bc859d0626 0x242c45f838b2052 0x15745e08d4f0b32) (w 0x3742cc85930a22 0x30e2189c6b51546 0x242c47c88bf08e2 0x3ddc41c47b98b32)) (q (w 0x277c61688c11192 0x16743be87730e92 0xa7c3dc8599121e 0x1ee420c86b50a22) (w 0x14442ae8f5f053e 0x13bc2cc858f08d2 0xc4c35a8aa301ba 0x11a45df43139c8e)))) (q (q (q (w 0x1ad455185990b1e 0x391c18980dd09de 0x2a7206ec6bd1a2e 0x78c45e43138672) (w 0x235431888e88833 0x2a9206ec0dd0f73 0x4644b347bd93b2 0xfec2c74aa39e0e)) (q (w 0x7e43ec4bbf87f2 0x244a144c2890ffa 0x1bc44864bc19dda 0x20ce23488328de3) (w 0x326645f8633118d 0x16aa67cc5f916fd 0x3c9c3bf4d258972 0x2c1e7898b069bd3))) (q (q (w 0x2e6a5cbcea9172d 0x2dba5c4c1eb1712 0x2e3447d4b6f83ba 0x2d461ab8b50971b) (w 0x24824ccc40f1331 0x26c0694d039a06 0x20840ee88429c0b 0xa6a745cfef1186)) (q (w 0x40c6444ea7856e 0x3b5604e8e549913 0x3bb61448ff91185 0x304a77bc1db002d) (w 0x3bac1b84f059e2e 0x264e4c988ca9e5b 0x22ca7b1ccc707a1 0x20327bbc8b10c52))))) (q (q (q (q (w 0x2cac5b787eb03de 0x2dbe7cc890a9657 0x2fda7c9c21920a5 0x18c47644bf78472) (w 0x3e660bd86e09f2b 0x177a7cfc5290b55 0x8e42f045df8462 0x99c1054fa1882e)) (q (w 0x13a42778b7c9f5b 0x2ec60f38bb09f77 0x23227e2c14b036d 0x1f1a7a8c8171ea2) (w 0x22627e5c80d03e6 0x7dc4914fcd8c5a 0x7ac4274fd79056 0x7ac41a4feb924e))) (q (q (w 0x1f147e54ff1911e 0x3f2e2d584bd0f8b 0x3745be8fbb1bd9 0x3fe6318894c9f77) (w 0x2a3c3d9501f9212 0x3a4c60747b39cfe 0x2a3c62b4e7f954a 0x11dc4c14a8f86e2)) (q (w 0x11e42cf447b88f6 0x277c3898773038e 0x11e623d854b0ede 0x11ee1958da51cc9) (w 0xcac19682c91511 0x3ac24c1c2371a52 0x2b8c7dd4a898052 0x32ac2fc8ca69ccb)))) (q (q (q (w 0x1b6410d85f906b2 0x32ae16d902a994f 0x1f3a42fc85f0ce1 0x5b44f14eb183c2) (w 0xae015823c93c7 0xa6a7ddcae30b49 0x40a611e8e090176 0x152281cc4cf0ab5)) (q (w 0x35da824c70b1462 0xa621acc35906a6 0x3bba7a9c2971ea6 0x27d2777c1c512da) (w 0xa44e550538892 0x41967548bcaa0bb 0x34ea837cf3d1059 0xc0c74d4d3b89d2))) (q (q (w 0x6e284ecb951f62 0x15dc60650b580ee 0x39fe2bc8e7ea173 0x1d521afc30306bd) (w 0x39ac0ea81390266 0x17b46938dc6a17b 0x3fce2588ff29a4f 0x42fe4ce89651851)) (q (w 0xf34196829f1b99 0x38043574dcd879e 0x16d42f050c3868a 0x169c69d8508a18b) (w 0x16aa69dc12f0a52 0xb6475550c79ebe 0x298609a8a6085b3 0x313265cc13d1971)))))) (q (q (q (q (q (w 0x313635886af0bee 0x3e0a755c07115c1 0x380473950cb849e 0x37c3a64e01868a) (w 0x13645aa40df89c6 0x1d3614381bc89c7 0x2cda866c68b1729 0x1d52141cbaf0506)) (q (w 0x3584867c1d102ee 0x26c3aa50d196c2 0x43443f150d38142 0x201c0fb882d03fe) (w 0x4a40f5884d03fa 0x7ac0fe884d100e 0x43560948806a1a3 0x435e79387e303f6))) (q (q (w 0x4366092811f0ea9 0xeb40d68ac91ad5 0x434c85e4ac98762 0x436440381fb0fc6) (w 0x435286bc13321ae 0x435686b882d03e2 0x35a4068814f07b9 0x35aa86bc7e3119a)) (q (w 0x434068902d057e 0x435a86dc1490296 0x1f8c403807700ce 0x43761a88d6aa1af) (w 0x258415c82bf02ca 0x436c06980d10382 0x67a86fc8ef126e 0x1a4a5b5c54116d6)))) (q (q (q (w 0xbac18584f116d2 0x5945b58917030e 0xafc6b583511c66 0x20c0408ac911de) (w 0x43720c3c82d034e 0x61c1ea8b6b86ae 0x8c56490df0102 0x435c3aa80290256)) (q (w 0x1f8c40388cd01e2 0x48c3aa412b905a 0x61e4168077025a 0xeb46b582bf1f71) (w 0x61c86d81b70762 0x25840b24187905a 0xf72719c1b91593 0x4346474fb996d6))) (q (q (w 0x3ee406082bf1ad6 0xec47e2902c8183 0x4ac0c380c10102 0x77c40387e3105a) (w 0x435442681e503d2 0x1012060d0d1119a 0x364234812b9366 0x6f40db84f702aa)) (q (w 0xae404083b1205a 0x35aa0c3c8ef126e 0x61c5b5810d16ce 0x6dc021902e991f) (w 0x61c5b58c8f02b6 0x284e5098d6a991f 0x3ee65b5810d0362 0x10c065907d1ad5))))) (q (q (q (q (w 0x2dac6478fb902b6 0x77c3f1882d030e 0x23340e8884d03d2 0x35aa0c3c0c121a2) (w 0x2dac0ad80431e82 0x6a40868a12991f 0x1d52509cb6b191e 0x55c06880671d52)) (q (w 0x362647c1550206 0x14227dcc15d12c2 0x154c7dc8fc582b2 0xec48168c8f0382) (w 0x24dc50982b90102 0x77c3f1882d11de 0x30486888cd03d2 0x2cc3aa4a13830e))) (q (q (w 0x323e0ea806702ee 0x20b40fa8e790fc5 0x61c509884d191e 0x434c0ea41878182) (w 0x1f8c41681d102ee 0x7940fd81f1109a 0x3060608187100e 0x3cea0c3c0cd0381)) (q (w 0x24dc509cb4d15f6 0x323e060892511de 0x23bc49b8e930b51 0x1d52817c0c1124a) (w 0x5e40be8ead1396 0x147c2368b4502ee 0x30449290bd15f6 0x258440381e1109a)))) (q (q (q (w 0x1f8c49b88ef205e 0xb047af49cb991e 0x40be3168906991f 0x1ef4252907d92a2) (w 0x272c2d385ab154a 0x30449288ef126e 0x18ac82889429397 0x12b479c8ba7126e)) (q (w 0x304492902f0152 0x7b43f190a9109a 0x42a640389cb105a 0x323c6b5828515a5) (w 0x3dc45f48b0f0b56 0x42a44a882c5097a 0x272c41681ed0fc6 0x30449288ef100e))) (q (q (w 0x2ce4237866e858b 0x23bc49b85ab0b52 0x19be16280c1124a 0x272e0af81252121) (w 0x4364647c0ad19dd 0x754787815c9ee3 0xaec1ed82791ee2 0x213475e89cb16d6)) (q (w 0x2a9427b882d03b6 0x2c543f185330b4e 0x24dc708866f097a 0xb14060892511de) (w 0x19024e5d07d0cdf 0x335c24f87551672 0x23bc49b8f0f1396 0x7540e88067058a))))))) (q (q (q (q (q (q (w 0x127e10c80c1124a 0x31643168aed120d 0x24dc2d589c90b52 0x19bc4a880c1124a) (w 0x57224fc49f058a 0x127a320c5a70356 0xb1224fc2c50252 0x3c3c0da49cb8252)) (q (w 0x3dc62d385ab1d7a 0xc140ad802118e9 0x28f40ad507d9ad6 0x14cc83e821b04a2) (w 0x7540e88f710a72 0x2dac1ee83d91396 0xb140608925093e 0xb142948ebc893f))) (q (q (w 0x57a299c0c1124a 0x14cc6b583050a52 0x24941ee83d904fe 0x20b2299c2c50182) (w 0xae46cd87e303b6 0x24dc59c8b6b07a6 0x55c060892511de 0x3ee47ac49cb858a)) (q (w 0xec441681db0fc6 0x5644e583db050a 0x2494477893702ae 0x2dac24f884d0182) (w 0x40ba4e5c2c50a66 0x20b40ed87e31e72 0x282c4268a3d8762 0x24942998b6b1396)))) (q (q (q (w 0x19bc4a882c50182 0xa9c5b54533893e 0x28f41ed49cb858a 0x24945b581531396) (w 0x19bc4a882c50182 0x14ce299849f109a 0xf1c41681db1ad1 0x14cc1ee849f109a)) (q (w 0x3d041568d6a893f 0xf741ec827f093e 0x3492162c2c50a66 0x34943f1449f8a72) (w 0x27ec416853903e6 0x249447789370b12 0x14ce16288cd0182 0x25444e484a5205d))) (q (q (w 0x7cc4168aa51c22 0x30449288ef126e 0x19be3f182c5119a 0x436403081511e71) (w 0x2a425681d303aa 0x304492862d120e 0x27c7e341518cde 0x21340ee906e9397)) (q (w 0x2494477893702a2 0x19bc16288cd0182 0x19c11d8af682a3 0x226c738812703aa) (w 0x11bc708832d066a 0x16ac29d89571672 0x20b40ee884d097a 0x24940a889511e7a))))) (q (q (q (q (w 0x233449b88ef0182 0x1a8a11dc66f058a 0xf2c3a2897517ba 0x11bc11d8651053e) (w 0x14ec59c839712ae 0x3cf42d5882d0a22 0x19bc0a88951097a 0x23bc49b853312b2)) (q (w 0xb1446680c1124a 0x8ee19a889a82a3 0x3d62299c00d1cc1 0x30449288ef126e) (w 0x1b84426415182a2 0x23340a887e303ce 0x35cc3aa466f858a 0x20b4337817702f2))) (q (q (w 0x1f8c0f3884d03e6 0x54616288cd02a2 0x3c43aa802f153d 0x29c73c8cbb1e46) (w 0x7e43f181ef105a 0x54440381e3109a 0x3812337c2c5119a 0x168c21a866f00ee)) (q (w 0x7bc4168f3b154a 0x78c42681f90fc6 0xb144668151100e 0x24dc47780c1124a) (w 0x1dc0bc81b8947b 0x3724279866f15ef 0x20b479d8a3d0b52 0x7e40f7884d0fc6)))) (q (q (q (w 0x23340a8880703c6 0x24dc0608925058a 0x158c2a340c191de 0xb1604e85f482a3) (w 0x19be7ce80b10419 0x12323f1c1e10fe5 0x8dc2f04a3d9902 0x2f766d881d696d7)) (q (w 0x32ee09c813310b5 0x35a613f828501b1 0x3a023b4c7690a99 0x318a702c00f0012) (w 0x2c40394c638bf2 0x1ce2278b590bce 0x398636d86a51361 0x2a82738c5ed1f65))) (q (q (w 0x37242d44aa1998e 0x3dc61678ab89d03 0x3b3a7e3c5890b4d 0x2764767506f9a4a) (w 0x4400a801693b3 0x41f62fb86529d9f 0x17e451a85b5171d 0xf043458f78a153)) (q (w 0x1da44ce4f798c3a 0xaac6ef50bd82ea 0x42a4766861d21a3 0x27fa869cb950d1a) (w 0x3c004861b0816 0xa0c5d78e950026 0x171434690d31556 0x43342f68fb32152)))))) (q (q (q (q (q (w 0x243a549ff972a 0x1a345d7c013001e 0x1ac4355861d18c6 0x2eba631cb190c96) (w 0x318c2fc8b190c3a 0x17e458c8bae9f67 0x13a45674baf98c6 0x19441558baea19b)) (q (w 0x191452f4baf9f66 0xd142fc823d0d72 0x318c5d7868d0d5e 0x34bc0478a9e9f67) (w 0xf443a087091da2 0x1a0c5959097040e 0x34bc05c8a9ea1a7 0x1b6c14f8be121a6))) (q (q (w 0x262c11e8fb30ca2 0xcb47d2821f0bf2 0x1abc17f86b7068a 0x318c2fb8baf0d1a) (w 0xdca5d7c6b91632 0x2bc7954c6393ca 0x2b744ff8bae9e57 0x247c3178920975f)) (q (w 0x1d1c3bc859f1f4b 0x434e1e682069f67 0x12ac4d0848f1f66 0xe0c4ff8baf095e) (w 0x435e1dc8146a1ab 0x2aaa1ddc6b90775 0x435c1dd82211f7e 0x2ebc86a832d1da6)))) (q (q (q (w 0x204441043bb93fe 0x42627dfc8c31156 0x425c86982070712 0x1ae43578fb3065a) (w 0x123c1108aab0d16 0x3b4c25784ab1342 0x1a2c5b84fb3828e 0x434e2538aab17c2)) (q (w 0x3b4c1dd8fb31e26 0x2aaa1ddc9ff175e 0x3b4c1dd821d1bce 0x3bbc45443bb975e) (w 0x1a3417f86ae9bcf 0x379e82f8de69ddf 0x167c3be87130d72 0x45c5654fb3891e))) (q (q (w 0xe2435c88aaa0bf 0x223c3fe8a591546 0x417c7d988c31042 0x1abc2748355068a) (w 0x3bbc86986b716e2 0x88c34686831556 0x12ac4d083bb043e 0xeee5d78ed3095e)) (q (w 0x2a8a2e2c5c51edd 0x230c44787fd14b2 0x9fc7a986aa94b3 0x2c9486b8edf04f2) (w 0x1abc25586b705fe 0x157476985c516e2 0x3b440478cee9dbf 0xf345bd4eef8e12))))) (q (q (q (q (w 0x9e47774f6f9f7e 0x210c2b288409ddf 0x3dbc3a08eef101a 0x1ae40a383b91b2e) (w 0x268476f8cf90d6e 0xcb41c184af0956 0x17145b886af05fe 0xeec789855d1da6)) (q (w 0x28f20a3cbaf13fe 0x340471e83bb800a 0x171435586490536 0x2dc635b80b91616) (w 0x2e414d832103a9 0x2dc435786ab0c92 0x2dc476985c496e3 0x17164ff8baf028e))) (q (q (w 0x2a8a4ffc9ff2162 0x3f6445f4aa383c6 0x111c711826096e3 0x33e60ee881c975f) (w 0x444748b410ee1 0x5ac70f4b418016 0x3b7e25786509c47 0x3bbe051803b01ad)) (q (w 0x2d127b7cce91d1d 0x2a948404dfd9bfa 0x158c2ce4fb39c22 0x417e2f886529f7f) (w 0x434e04184b501b1 0x32b208ac4f70229 0xd4c7f64cad85fe 0x1aac1af86b09fdb)))) (q (q (q (w 0xa64015829686bf 0x435607d82e68057 0x435e7ac849f13f5 0x3e7286dc5650a95) (w 0x17bc6ca50dd8472 0x1c526cac9fb0b02 0x1e4c14d4247848e 0x25e238ac0b91a3a)) (q (w 0x1944325829f0bc6 0x39cc6548fb092f3 0x437e148848a9953 0x438636586070a95) (w 0x28a26b3cab51acd 0xe946bb50e386a2 0x2b8c2d350e58752 0x43a62318484a1cf))) (q (q (w 0x2cfe3a087a5167d 0xf6c1ec824f1ff5 0x43b657d8ad0a1d7 0x436a877c133144d) (w 0x3d7c2d450db82da 0x43ce66081d0a1e3 0x285a87ac4b715c5 0x316224bc4970932)) (q (w 0x1266244848b084e 0x15dc48a8fa90a95 0x43de3858a310aba 0x16aa87cc60d06e5) (w 0x2f4c2a445378a6e 0x43ee11b8f8897a7 0x43f60bf81830eb1 0x3f8287fd0fb0651)))))))) (q (q (q (q (q (q (q (w 0xbfc14b8d8904fe 0xa740588e46a203 0x391a881d0fb04ce 0xb5c87d8971016e) (w 0xb7c3ac893521fe 0x43fe87d832b2206 0x3622881c24f1c11 0x23b47f0910308f6)) (q (w 0x441687f831f0642 0x382414e809d058d 0x19c1c0510784ce 0xa461a821704ce) (w 0x43fc18f832111da 0x86c8834c3585fe 0x441c23d829ca20f 0x23b48828341186a))) (q (q (w 0xd0687f831f0642 0x3a1a4b3c9670799 0xe040e590fd00ce 0x1afc4b891011512) (w 0x43fc18f8321126a 0x72e1a08263043e 0x24121a0ca451f11 0x1d641a080b10c62)) (q (w 0x43fc54481cb1d6a 0x43ec19243419292 0xd060e5834106ee 0x41824b8ceb30eb1) (w 0x43fc0e588ed04ce 0x8d44b84a898682 0xd040e582671512 0x4d409e87588397)))) (q (q (q (w 0x253c2b388288683 0x22dc19a88a092e3 0x30d62948f389513 0x3a1e48a81751165) (w 0xa62759d00f1185 0x3114570864900e2 0x3ad6056813b1a5e 0x1cd43db8c6506dd)) (q (w 0x86430e8a6498cb 0x18ec5eb83dca01f 0x27948534bd78696 0x41861678eff13cb) (w 0x37ea853c2b11a09 0x269c05c8b5900da 0x86c05c83451806 0x179c6808cea9807))) (q (q (w 0x2f72675c0b9000a 0x340410582690266 0x43ee67580b91616 0x1ea471e8bdd04d1) (w 0x114a87ec0b919b2 0x38f456d848d0ab2 0x43f425086490536 0x156605c8ceb21f6)) (q (w 0xa746fd8e3d19b1 0x2e42f68c030ab2 0x2aba2acc21f0436 0x1ca43bc87410b42) (w 0x10b42614aaf8e5e 0x255c29a8fb095b7 0xcb41998335100e 0x2632601c8ef126e))))) (q (q (q (q (w 0x37ee49b8ceb822e 0x91418a836d0799 0x17c045423f847e 0x252a045c0d701b2) (w 0xfe44cc436d8c52 0xccc08c8a549333 0xccc0f18c9ca1f7 0x57c21a8ae8a1fb)) (q (w 0x5fc0db443582b6 0x3d7e4b08f5e95d3 0xc7c75d85f91f11 0xb842da8def05ae) (w 0x2c46548e468bf3 0xfec21986969953 0xb5c1708ebb0bfe 0x1f226f7c31f0d2f))) (q (q (w 0x37bc14b82ab14d2 0xb5c17085f91952 0x17e61338323063e 0xa5c654c2ab0f91) (w 0x23a26f7c2d70212 0x3f4a87fc7530c5e 0x834191871714a6 0x78c759471785be)) (q (w 0x3ace81887fd1086 0x3e165528b4d1f09 0x312a715c4671c55 0x1c5a625c19b194a) (w 0x99c6f74717827a 0xc8c38b831f14d2 0x440627584dc9fa7 0x291414a82530d2d)))) (q (q (q (w 0xb5c1708ebb0bf2 0x99c7e98323063e 0x357c46142958e2e 0xa5635c829485af) (w 0x1e6002807920cd 0x248a170c62b1259 0xae41ee431f8c56 0x23fc46a84048647)) (q (w 0x23522fcc4b9095a 0x3c4c7a3469795ba 0x8845de82828e2f 0x357e1a28fe8977b) (w 0xb6c343885f186d 0xacc1ee485f868a 0x3aee73888ec986f 0x273a7a3cb5518d9))) (q (q (w 0x2f5a58fc0b9163e 0x273a5ebc63b0746 0x3f4e58582b30a66 0x40ac70386671ba5) (w 0x3974694822d05fa 0xd2c34d8329064e 0xd2c5904327863a 0x8dc4af4667863a)) (q (w 0x43142ff495f920a 0xbf428086ad0866 0xab46b78cab2186 0x23541a58a690d36) (w 0xf7418e8df501e6 0xc741a5866712be 0x8b47bf4327864e 0xd2c1ee46679aee)))))) (q (q (q (q (q (w 0xc1c31d46ad863a 0xd2c11b8e571732 0x409c31d495f863a 0x18ee18e834b12be) (w 0x30bc2198d370bfd 0xc741a58e0b2186 0x1a3474145ff8b6a 0x18ec2ff8e570522)) (q (w 0xab418e834b14d2 0xa443438e828bff 0x17fc6558df51cae 0xc9c35682ad054e) (w 0xc741a58a690d36 0xf9c1f4848c864f 0x1234230848a8bff 0x18ee4f28b4e88c3))) (q (q (w 0x2d4c2d48c9713f5 0x257e2558b1913e6 0xdc430b86591ec9 0x1c2c39a8a310f6e) (w 0x185e2b1899d02ea 0x1ab24f2c1171801 0xc72193c327056a 0xca2193c32717ae)) (q (w 0xd2c6fa86ad852a 0x2aac52b89b493e7 0x1ab63568324969f 0x171623a8c1d0b89) (w 0xf525a9c5c320d5 0x1f3a5ccc2bf06ae 0x1f1440b883903b6 0x358469c877e97af)))) (q (q (q (w 0x11d46a74c979aea 0x31ae28f8c6a9a9f 0x14da4ffc6d913fd 0x12cc2fc4537894a) (w 0x2e060038b808bf3 0x323a299c0110a65 0x2c87f4c8f84ca 0x2ef67388bbc9ba7)) (q (w 0x1102689ced31a25 0x1ae469344418ace 0x381e0f190fa9a4f 0x3d7a705c24b2205) (w 0x86403c4e579c96 0x2d0e58c8b4280f3 0x30825beced316f9 0x15dc8564c219e26))) (q (q (w 0x8961128e049cbb 0x1422390c2030e41 0xfac6264e0581f6 0x91e2dc8246989b) (w 0x4825a0c0151681 0x186c730412187f6 0x39a610c8e689cc3 0x3ce2732ced31cc9)) (q (w 0x2a424381d50a02 0x446e94f5f895a 0xe634d80389ba7 0x349a4ccc3fd1331) (w 0x3cc7024d279ce2 0x2b5e1fa8ad69c0b 0x39a2090c4bb0241 0xd440044e698552))))) (q (q (q (q (w 0x17b46c14fe986ae 0x40ae0be81d0a04f 0x3cfa55dcabb1069 0x19a42824f3f853e) (w 0x187e30f86508cd3 0x419e1538ac307b5 0xaec1ed82870ca1 0x42b602f8112a0d7)) (q (w 0x4212862c5012189 0x1f82193c32708ea 0x394c54f50fb8c5a 0x34a44f98a531a32) (w 0xc741a582371d6e 0x431486149f3864e 0x42ac1538d6f1956 0x34fc6fa8329210e))) (q (q (w 0x4418e834b0d36 0x8dc19389f3001a 0x3e6c8134327864e 0xc9c1a58d7e93e7) (w 0x39945c1431d863a 0x2dec7a843278a4e 0xd2e46088c3117e 0x2dee80a909f0ff9)) (q (w 0x6fa55acab51f7d 0x1840e04cab8102 0x6ea0ccc19f0332 0xbc2854d3f9fce) (w 0x341220bc4170bc2 0x229a285c89104a6 0x341641f88f902ea 0x35be7689003038d)))) (q (q (q (w 0x67a124c2491715 0x9e414b4b8b80ce 0x1c00680ba9beb 0x3b460de8e8a9ca7) (w 0x213a7a8cfeb119d 0x2a244414abb9576 0x232c19a89529513 0x13c434c4fe79132)) (q (w 0x1a6619a8c2889e3 0x32227f5c1232181 0x158c485500392f6 0x427e2968048a04f) (w 0x22e207ec12301f9 0x42ae5258815072e 0x6fa860c239153d 0x6ea862c05f1716))) (q (q (w 0x409c47c41998332 0x32a61588ca8a04f 0x401a337c66f0539 0x440e60990ff9e82) (w 0x3ce2668c38b19a1 0x36ec2568f5f1cce 0x441625585e69ccf 0x441e0c7818b10b5)) (q (w 0x283a21fc43f0b3d 0x3a844ac51098592 0x13bc4b08ca09d43 0x230c0f987d89943) (w 0x75242cc8591042 0x1c9a010c1250042 0x9ac39047278562 0x1661b8836f00b2))))))) (q (q (q (q (q (q (w 0x10245558a5715dd 0xaa41578d7a94af 0xe8c1d58b2aa217 0x95c6c18a3e8747) (w 0x10c7f582190757 0x1ae46e28b511d16 0x2b240dd510da216 0xa6c0bf81030496)) (q (w 0x35c41e88451b8a 0x8646d7910b0086 0x442c6e2800d0086 0x36be0558a489593) (w 0x3cf41e24ac99592 0x86441e88451592 0xf1635c910d16a2 0x2922564cdc91921))) (q (q (w 0x1afc5a684531be6 0x2d360068f171656 0x35ea886c3db1d65 0xe7c1598c370756) (w 0x8c46f043ab873a 0x36bc14d510f9faa 0xe94885910f1b5f 0xe8e1d183ab1656)) (q (w 0xeae7b684b91f09 0x296c3a88b4d2219 0xe8e1d18de117ee 0x1dc1c082fb036d) (w 0x28fa17dc18304ce 0xe8e1d18b4d856e 0xf6c1ce839f1af5 0x3527c2c2b316a2)))) (q (q (q (w 0x37cc05585f51c56 0x3e147458a49095a 0x86c1e245f58746 0x30d450c43c58746) (w 0x3e1474585f5056e 0x40c57445f58746 0x35ec6e2808115d3 0x3c326e2cfd52216)) (q (w 0x20f479e817f0b62 0x38ae08686bf108a 0x5741bf89610375 0xec7778dcb0532) (w 0x211471587510146 0x2d3417d810d107a 0x17d47ea83a31b8a 0x43e217dc6b9078a))) (q (q (w 0x203477583a38722 0x21142d28cd50aba 0x149c7dd43c5907a 0xf161e288368beb) (w 0x2d3632586d31685 0x19c266ac0dd0d81 0x316c1718e3f0d4e 0x136c1a385b30732)) (q (w 0x2cd21cccc5b05c6 0x316e41c880d1656 0x2ef46508b7f1af5 0x211451f8d5f0bda) (w 0x32846114b7f907a 0xd3c6154c238bda 0x2b544244c2b825e 0x2cac6e687430f6e))))) (q (q (q (q (w 0x212c2938c211856 0xe5c2ae8b7f1846 0x2a94406831d1072 0x211441e89fb10a2) (w 0x1fac19f8c5a95ab 0x211469d4b7f9072 0x1f1479b884a9843 0xf342f1829f0c7e)) (q (w 0x2dfa31fc69f0796 0x315c3df87491842 0x203418e8839072e 0x373a5bfc84f10a2) (w 0x30868438eb705b6 0x2dfc4268a3f065a 0x20f44fd8aa515aa 0x373a615c55d108a))) (q (q (w 0x1af452f8c210686 0x28fc5248dd10956 0x2b545bf884d1092 0x211441e89fb154a) (w 0x278c41b4c218aba 0x1b2c30386090d7a 0x308462d87430f6e 0x2dfc42688491856)) (q (w 0xc7441c839715aa 0x214457188410aba 0x20f4552880d13f6 0x1edc1e249e3908a) (w 0x14441e2c73313be 0x2ecc3a087430d7a 0x25bc14f87c50796 0x210423784631066)))) (q (q (q (w 0xe5c51f84ab15c6 0x2a944fd8851101a 0x1d0a3e2c845107a 0x2cd435e8741078a) (w 0x1f1420284ef1f96 0x12ac5dd884f1576 0x2144552880d1082 0x21241e38a3f13f6)) (q (w 0x211441e8ae313c6 0x38f443943c59492 0x292415a883314be 0x1af452484ab1686) (w 0x211441e89fb15c6 0x28fc1e2883913c6 0x1ece16787b2878b 0x178c15a8f751491))) (q (q (w 0x2a4431f869f1072 0x25d43df8749154a 0x15744268c570f76 0x28fc1e28c23109e) (w 0x211441e89fb10a2 0xf641ce8e128c7f 0x1f161968abb07ba 0x19442f186151509)) (q (w 0x3bc441c4a858ca6 0x1f1431f8383072e 0x308c42787b3106e 0x20d41e2884d147e) (w 0x2144571884113c6 0x20f4552880d13f6 0x18ac42543c5908a 0xf161e28de08c7f)))))) (q (q (q (q (q (w 0x39923e2c63f108d 0x36824f1c527139a 0x16142c089fb05c2 0x2ac51942e19482) (w 0x28ce84282e1094a 0xf9c2558b191909 0x421420482e095ab 0x211a56ad0b115aa)) (q (w 0x21a6488882710d2 0x161485884ab10e5 0x343259acad50aee 0x20ac48a884b21ee) (w 0x16242ae88690c56 0x121421d8cd90aee 0xb84252848b011e 0x21a659a908515aa))) (q (q (w 0x336443489f90f29 0xb8451983fd094a 0x2b5459a90851482 0x3bdc3b842e18b12) (w 0x4400a883d10d3 0x206c56449f98016 0x225c559894c9467 0xcd44bc4a419192)) (q (w 0x58c180815c9567 0x5ac77588149593 0x22f446289fa95ab 0x209440d89fa966b) (w 0x2b544544b7f8b12 0x76c41447678ece 0x11c0454ad58fbe 0x41240e24047857e)))) (q (q (q (w 0x20741c488be8117 0x3086160905e9777 0x1cd47608ba5158d 0x2e9638686eb0e16) (w 0x2c4e18e83b51625 0x30ae44281e70f95 0x316e42581dd1055 0x1a02642cafb181d)) (q (w 0x1cf41cd83350c1e 0x90437482110f42 0x3b0418d82f304ba 0x1e643758f2d06ea) (w 0x379c385870d0e6a 0x207c361880f1046 0x20a440686b70ece 0x205435a882d059e))) (q (q (w 0x9062888fbe8423 0x27d4245806b1795 0x1aec06e42f39316 0x1a0632b8c248737) (w 0x1cf66ef846b166d 0x41f23d0cc051341 0x1422407c4051556 0x1fca411c4d10a46)) (q (w 0x30163f487fd03ee 0x3b82612c1ef1041 0xeea69dc2ff050e 0x2e414e8c6d0066) (w 0x371620f80de8777 0x3736091812d10b5 0x16a25d6cbad06e5 0x127c5714dcf954a))))) (q (q (q (q (w 0x7440bb885a9ba3 0xc743cf87ee9c27 0x1f840f3884a8f3f 0x30ac41a4e2b9196) (w 0x1f3c7d987e29857 0x3eca3f1c8c5117a 0x79c3e187d30fb6 0x37023f1c7e303c6)) (q (w 0xb8c23d4dc18166 0x3bae0bc86e09c7f 0x73a728ce510535 0x3aca778c0a1024a) (w 0x200209bc31d026e 0x57277bc8030c5e 0x10cc4e64f0d89ce 0x3a5a2fec5fd0c02))) (q (q (w 0x1704194832b04ae 0x30a44b2896c8653 0x2f6e0038bda92cb 0x333a796c5271971) (w 0x2c6658c813d016e 0x4dc2d0832d0bf5 0x231448e8a691c96 0x32e42888c1d0a5e)) (q (w 0x123c796831d0016 0x122a09bcb190942 0x104c5368035019e 0x8d414d8cb9027a) (w 0xd609b8f2d016e 0x6f2067caab18a5 0x4de042828b08de 0x240211ac4ed1e19)))) (q (q (q (w 0x2c46c7446f800a 0x340470445fb800a 0x9e41348d83000a 0x28a415a8e1d0056) (w 0x3c4c58885aa9203 0x2c660ee882494d3 0x169c58883c5118a 0x14a45eb849f0b56)) (q (w 0x21126c7ce8b1656 0x1dc2422c8c51632 0x439a58cc85b03ba 0x18c440e4f0d893e) (w 0x176c12b8e629e5b 0x10dc12c86029cc7 0x10de314882884b3 0x3cde2d48f4b0b4d))) (q (q (w 0x30a2605c0dd1815 0x3ad46fb49d593aa 0x3ad66228d2f1c2e 0x23227a5c527123d) (w 0x5a7c2c7df054a 0x4cc09c8ec503f6 0x10943348be69f77 0x2e5451a8877080a)) (q (w 0x392c39e8c1d10fe 0x3552334c5ed1ce2 0x437a43bce991d2a 0x10446228d370c92) (w 0x28d6230840490ff 0x2fd263ecc7d01b9 0x37463e8aab12c2 0x1744335850e97eb))))))))) (q (q (q (q (q (q (q (q (w 0x3c9c70c81d48ba3 0x351451a466b814e 0x26c03c4a358822 0xeb41d8801298fb) (w 0x2f740198d3c9a8b 0x2cc0928e3897bb 0x386609c81d4824b 0x38e613c8f9b1ea5)) (q (w 0x360a74ac11703ad 0x3dbc1ed504997a2 0x2ad628d8ab49edf 0x34dc20882931479) (w 0x2f4412b8d76a0fb 0x412472583dd161e 0x2db286fc6c32093 0x1c5467685331d6a))) (q (q (w 0x359a5b6ce8d0172 0x17b48584ced8672 0x3d4c71c90ea9d6b 0xc742f6835906a6) (w 0xa621a9c3dd1c96 0x14cc86281bf00c6 0x273c80f50e7801a 0x2512875c167109e)) (q (w 0x43de3178297046e 0x7240e280931e5d 0x43e6058877a8127 0x442e60490f51921) (w 0x7140e3808f1bf5 0x44360c487549bf7 0x2d8a887c25107b9 0x2d8e08c8e1f0672)))) (q (q (q (w 0x387e2d38b311601 0x1b82888c301036d 0x2b8c840511382fa 0x3d9c57151159c22) (w 0x27327b3c5310aea 0x431c2d450f1a1e2 0x445e0d98164a18f 0x35cc73690d9219d)) (q (w 0x18a443f8950a19f 0x252c2da90d9a116 0x44667c582671e4a 0x201a88dc3cf1199) (w 0x298c4ab8bf90246 0x256448b88cd0ac6 0x1ae435f838320f2 0x346485380f10702))) (q (q (w 0x18a486e89510eaa 0x252c4778f8b2116 0x2fe615a90de94c7 0x41f286fc28d1b05) (w 0x16d47c5908b0d7e 0x298e88c80c114c6 0x1ea42ee864912a1 0x16d47c5908b0c52)) (q (w 0x372c01780311296 0x372e2ea8c5c8bbb 0x2e468e8aed053a 0x28f46e58488a23b) (w 0x3a843654dcb853a 0x1edc32890e50c2a 0x7244e3870b053e 0x44744268dcb011e))))) (q (q (q (q (w 0x254483c84ab119a 0x3e2c84586290a16 0x1ae435f838312b2 0x45c06089370702) (w 0x252c2da8a63124a 0x1d5407888ef1a32 0x41f48454a63a232 0x44646e5c5b51f16)) (q (w 0x17762ee86bf14c6 0xad41b6c36d12a1 0x1864391878e94c7 0x1d4304826184c2) (w 0x694365826d00a2 0x1866823848a8c13 0x1c8e14f82b52235 0x9b40288075175d))) (q (q (w 0x28c40d283730a96 0x2332028c7030e6a 0xdcc1c1838b07b6 0x169a03ac70b0e6a) (w 0x23bc49b826d99c2 0x23bc49b8ec28f1f 0x2e40e3884c975f 0x12642d54ce1811e)) (q (w 0x18ac5d789429d43 0x338475084ab12a2 0x1bb43c7c9370f1e 0x2ebe7c583730e72) (w 0x2a94761c4a51921 0xc048178d9b1dce 0xad415689511ad6 0xf6478b882d054e)))) (q (q (q (w 0x2ebc1c1839107b6 0x255a5d7c8ef126e 0x226c60183350e7a 0x25444a18ee7a10e) (w 0x1e3c483862d0c66 0x1bb43a083cd065a 0xa7c1b987390e66 0x2ebc46683930716)) (q (w 0x3e2c03a8ce08f1f 0x2c3c6b5407594c6 0x1d414d82312126 0x1bb4670407594c6) (w 0xdcc1e187391586 0x20b41c883db161e 0x3e2c361836b00ea 0x255a03ad08b14c6))) (q (q (w 0x422c6ef82370476 0x1284601423b84fa 0x8dc03180731136 0x1e2a039d08b04d2) (w 0x1b2c22b82710c0e 0x2d5c2b182f50b3e 0x245a17ac3cd048a 0x18dc11d82f500e6)) (q (w 0xf3414d829906da 0x1de43a087b519c2 0x1ce439986ed0eda 0xe4c1c5829f06e6) (w 0x24947c58075119a 0x1ce1b588790f1e 0xf341968ee72115 0x201c094898c80eb)))))) (q (q (q (q (q (w 0x186424785a10a36 0x33846fd829b109a 0x1bb449b8f8b2116 0x1b644ab823b8ef2) (w 0xa6a03ac075119a 0x422c67084ab0c32 0x1c8c03a89251f16 0x1ce439986ed0e82)) (q (w 0x1d6039895906e6 0x422c25586b72069 0x37ec42642f59f16 0x3e2c84585d519b2) (w 0x2f2a1c9c65314be 0xa648458f911d56 0x1c8e28888ef19c2 0xe4c24785a11f16))) (q (q (w 0x1bb43bc82f5124a 0x300c675831885eb 0xa6c11382371136 0x3e2c8458ce10942) (w 0x439a1c9c9370726 0x43c5e586b7219e 0x27fc4ab851b100e 0x24945f085a10a22)) (q (w 0x12ac2538aab1f22 0x252c7c5908b0c62 0x1e2e4778937091e 0x422c30d85d510e5) (w 0x194c52f86b71f16 0x1c243b9878b0ca2 0x293c17a872f0726 0x186c43742f58706)))) (q (q (q (w 0x194435b8f8b2116 0x1e2c7db859e8727 0x3e2c2558925091e 0x1c8c60f86a28f17) (w 0x422c2da8a29065a 0x12ac492823b0f5a 0x8ee36c89571f16 0x1dcc3c586b7122d)) (q (w 0x23341c9823b0e12 0x1b6a11dc38305ea 0x129c5558be10d22 0x23bc49b86471f16) (w 0xbd615882ab1ad6 0x3adc4ab8ab31135 0x19cc181868d05fa 0x422a1c9c6db2116))) (q (q (w 0x24dc1c98be1159a 0x35ac15a88cd11de 0x422a1c9c2b10556 0xe4c32285b5188a) (w 0x233452782f51f16 0x1d41c1823b056a 0x1ce039895906d6 0x283a03ac2191bf1)) (q (w 0x1c451e423b85ee 0x17b479942f5891a 0x129e11b8c328727 0x191e14d8e3d0915) (w 0x12145e5846512f5 0x1d52348ce3d1a02 0x3e2a391cf9109c6 0x1e2e2da894b21b2))))) (q (q (q (q (w 0x3040398167139d 0x289a3c7ca1504b6 0x21e62ee8e21221a 0x22d2323c6470ca5) (w 0x3e444a888790f1e 0x1e2c4a5908b0c52 0x2c4755478f9f16 0x9e413d81b690f3)) (q (w 0x21e43aa82690206 0x22d40398169105a 0x1e3c42680c10bba 0x25447c5908b1f22) (w 0x1ce12d894b0c52 0x422c03987231b95 0x2c44c640c19f16 0x3e2c49b80730182))) (q (q (w 0x21e47c54073a116 0x45c18940c1a116 0x14444ab87231136 0x2f2c637907d16d6) (w 0x1cc40380c10822 0x422c7c885b511de 0x252c31489511f16 0xf5c36c89f280e7)) (q (w 0xccc19c88cd12ae 0x1c343758319065a 0x1e3c42681191372 0x17b424085d88183) (w 0x16c4555427b966e 0x1942391c8ef126e 0x3e4447789370d22 0x3044038723046e)))) (q (q (q (w 0xa6404782271136 0x8dc7c88f250eaa 0x18a44a8908b052e 0x422c6228f8b1296) (w 0x1ce03985b51f16 0x14cc7c88c7f0ea9 0x1ce7c5908b00e6 0x3064c682911a6d)) (q (w 0x1de42b484970b41 0x30b41c5874713fa 0x1ce3c580728d23 0xdb42da887f1f15) (w 0xdb46ca8c088e47 0x1cc49288ef126e 0x24dc60447558e46 0x1e2e039892511de))) (q (q (w 0x13a428485dd0d81 0x20cc72b8c0f080a 0x23bc49b878b1cba 0x1d543918073124a) (w 0x36d41b2407386da 0xf6c58783dd1b26 0x1164130436d863a 0x33442a5826f00ba)) (q (w 0x986616874113be 0x3d4a137ce570f79 0x1cc84545dd8c8a 0x1c8e2bc85a680e7) (w 0xa5c6e182571c91 0x1d5611b831d210e 0x39343c5c2371a6d 0x216a3c7c31d0b6a))))))) (q (q (q (q (q (q (w 0xc7405b80b10732 0x26ac40b47bd8f1e 0xe6c46888c1218a 0x1fcc0f086b50d76) (w 0x3c7c083010686 0x2ec70482ab0d7a 0x1f3c46288391ca6 0x201e18e8029117e)) (q (w 0x1d52416c31d1cb5 0x283c17b8ca90cda 0x23244628257100e 0x8dc3c7882d0f7a) (w 0x378c1a5466d863a 0xe6c35d84fb218a 0x1fcc28081e10a06 0xc0c1808343141e))) (q (q (w 0x1af400782db1f02 0x2ec3668e090556 0x22f43368a43005a 0x20b47298839118a) (w 0x1f3c3de82370f1e 0xb6c654402d863a 0xb41a5ceb7210e 0x3fdc18e878f118a)) (q (w 0xb618e87bd117e 0x290c3168411117d 0x9dc46582c704a6 0x8dc016829b148a) (w 0x72441c44fb863a 0x16843be8713134e 0xc7424a851b03f6 0x22f41cd8c088cdb)))) (q (q (q (w 0x19b4461831d118a 0x1f3c0368eab117e 0xd0c3f98d5f119e 0x283c08b88c50696) (w 0x13ec1588d7d05b6 0xb414d8a4504ee 0x11ec18e878f046e 0x13ec1588d7d05b6)) (q (w 0xb4522829b04ee 0xc743c78237117a 0x104404a88be805b 0x94c09d8a431072) (w 0x23c14d831d0492 0x25441c4249846e 0x11ec755813b117e 0x9246be82db141e))) (q (q (w 0x23c522829b04ee 0x8dc45e87cf005a 0x3852016c78f063a 0x274522807115c2) (w 0x398c50788c9207a 0xb6c75b8345046e 0xaa41578d7d0f1e 0x926016831d056e)) (q (w 0x38245fb8e3f10b5 0x1e3c0168249052e 0xb618e88bd046e 0x2012124d0ad03a5) (w 0x27d423186291812 0x66c57d88031dee 0x147c3ff87f70ff2 0xd0e35d807284ef))))) (q (q (q (q (w 0x3d321cdc38320b1 0x18543b786510e92 0x159c43d816d0a96 0x2b6413b44fb8716) (w 0x3f8c71d8d828cdb 0x295a35dc31d056a 0x16cc6a6475587f6 0x201e20882f28f7b)) (q (w 0x19b477b8fa30956 0xb2475b482d8fee 0x21dc6478dbe9067 0x35545c783030642) (w 0x21362848fb1172a 0x30a2416c82d1d21 0x1fe243cc38b17aa 0x257406e487b8c5a))) (q (q (w 0x2bf485c84c09137 0x3b6c1b744c188d2 0xb3c39886ef1a82 0x5e40bb820a916b) (w 0x157c2b08a16919b 0x1e146cc87ec91df 0xf1c60289079e4e 0x245e14487fd2022)) (q (w 0x2f1a492d0231d8d 0x74c49bc06d0566 0x1e143fb87ed0136 0x250c0998e789287) (w 0x1ff448b87f3202a 0x252e41687fc9287 0x25463e580951115 0x255e3f280951211)))) (q (q (q (w 0x20fe41f8b4b11f5 0x25662c18b151ed9 0x25764ec8c9f1811 0x38444ec89fb20fd) (w 0x399444d8c229357 0x1ca4ecced31e26 0x186c36d4a438d7a 0x295e08c882c949f)) (q (w 0x1c5c6e4853b15a5 0x298e25590f08e2f 0x1222559c1190fe1 0x2c3446a4acd8956) (w 0x1ca569c3e707d2 0x2e940e246b58d6a 0xfec21480ce95fb 0x301c10840cf8c02))) (q (q (w 0x6740e942118fd2 0x149c5be4429932a 0xe3416683708fd3 0xe365988afa859b) (w 0x165a5a5c2c119d1 0x399c67284010806 0x1dec03789d08803 0x25125c7cc7f0822)) (q (w 0x2e3a5d2c4c918fe 0x181c2a34b8fa1ba 0x1edc36486cb0cb2 0x1d043a18e9f13be) (w 0xa7c7ed83cf074a 0x233c1c182991586 0x213a364c91920ee 0x2ebe04780b90392)))))) (q (q (q (q (q (w 0x1afc35e86c900e5 0x1ca418d8319129a 0xf3c1d3874112b6 0x2b0c14f82271d0a) (w 0x233c1c18299053a 0x2f621d3c89d20ee 0x256c48c8e9f1786 0x89c18d86b90d7e)) (q (w 0x1cc8728297105e 0x1edc37586bd053e 0x1c2c38689c71462 0x23c05c8baf109e) (w 0xe0c49d889d074e 0x25321d3d077119e 0x213c4e3829f21ee 0x1722364c08f0172))) (q (q (w 0xe9c3648bc3948a 0xe9e1c19077119e 0x1dec5d282df0701 0xe9c5e180b1016e) (w 0xc6c1558f428d93 0x1c3431486eb12a6 0x3cc7428f47175e 0x1b2444e80fb05ba)) (q (w 0xe9c1c082c9129a 0x18a443f8952874f 0xe9c3bd8f250bf6 0x1af42da894d0d92) (w 0x2ebe0198a3c874f 0x145e1c0b71f3a 0x17221d3c6bf074e 0xa445c78c6d21ba)))) (q (q (q (w 0xe9c5d28bc70d92 0x43e414e46c991e6 0xe9c5d286c91f3a 0x23cc6e38f88874f) (w 0x94e14b82530562 0x1ae4364cd831f11 0x94c1188291049a 0x28f2129c219158a)) (q (w 0x40d25c7c6bf0822 0x202406085b11556 0x254c1d381170232 0x2ac3f2862903ce) (w 0x233c75b889d171e 0x23cc49d907706ee 0x253435f800d04a6 0x13244a286bd0b6a))) (q (q (w 0xe0468c90448183 0x23cc26489450182 0x3065d2800d000e 0xd841538b550055) (w 0x346407d82dd1d0a 0x3400388f305be 0xd8413f90f685bf 0xe0483b82ff1d0a)) (q (w 0x2e9412980c105be 0x273c42740c1929a 0x1dea060cba50182 0x18bc4a242df9786) (w 0x122c3248df6874f 0x3c941d384110bb2 0x25342da82df0162 0x94c06086bf0d7a))))) (q (q (q (q (w 0x46c37387808183 0x253469b83a684a7 0x16d480f80c10526 0x36dc67b42df8d7a) (w 0x5fc1d28107036e 0x3dbc3ca43a7843e 0x132611183a717ae 0x3d6235ecc3517ad)) (q (w 0x14a479c8f0d01ba 0x18b435e88be8f03 0x1e0249dce8b1656 0x2cac5eb8845117a) (w 0x1ecc4674b8f9d16 0xadc0168b37110a 0x435c4688c351932 0x445446084bd117a))) (q (q (w 0x2cac5eb8845117a 0x232a5d2c8171d16 0x2e3c0398ba51276 0x1e0676987809277) (w 0x2cac5eb88450a52 0x95c0b248459d16 0x22fa12cc2590c06 0x1edc870460399f2)) (q (w 0x245c3f94b8f9462 0x2f0e77c8d7a974b 0x228229ec2b30a79 0x78c3e1493b9276) (w 0x79c3f547c38f8e 0x42fa3e1c7c303f2 0xe2c1b847c7811e 0xcbc02c437182ea)))) (q (q (q (w 0x410a02cc245059e 0xdd23f5c44f182a 0x135c0394a2b9456 0xb6e16d807289af) (w 0x1ca343c68700e5 0x19c403946898d12 0x1a4e32b86928ce3 0x16d234ac6570d29)) (q (w 0x195c17345b58cae 0x137632b84dc85cf 0x1ca268c4d100e5 0x136c03944d589aa) (w 0x1b0632b86c089b7 0x1ca175c65705d5 0xb8c03946858d0a 0x2afe32b8abe85c7))) (q (q (w 0x2f8a58bc657162d 0x195c6074bd58cae 0x300e32b8c3097c7 0x305a603c6571819) (w 0x195c2a94c0d8cae 0x303e32b8e9c8aa7 0x39da60bc6571e51 0x195c8254c1f8cae)) (q (w 0x30ce32b8f829863 0x41722e7c5cf00e5 0x195c85d4c358cae 0x26de32b89b699a3) (w 0x179253dca7b00e5 0x195c04645e58cae 0x2e4632b8b90811b 0x1ca06ec0dd00e5)))))))) (q (q (q (q (q (q (q (w 0x195c6534c6198c2 0x338632b909c994f 0x37b2675c6572195 0x3d140394cf78cae) (w 0x353632b8e9a99f3 0x1ca6b5cfed00e5 0x2ef40394d5f9abe 0x31ee32b8c7a977b)) (q (w 0x44026cac657207d 0x217c0394db78cae 0xd1e1a3807290bf 0x1ca642c6571909) (w 0x2fd403943998732 0x308e32b8c2297eb 0x1ca5edc65717b5 0x165403945d18ba2))) (q (q (w 0x208e41180728b2b 0x1ca6e5c65721a9 0x396403946698cd2 0x37de32b8e7e9bdb) (w 0x1ca3c7c6570f1d 0x1ef4039434b8696 0x226e44d80728f7b 0x1ca260c6570981)) (q (w 0x3f3c0394657908a 0x1ce3c08072908b 0x22ca3c0cdd11eb1 0x7f484a49939326) (w 0x37e605c898c9ba3 0x1b6415a89f31451 0x37ee0598e1893e7 0x2f7609c800717b9)))) (q (q (q (w 0x2f72710ce6f09b9 0x3a8c74c4bdd8166 0x4122201c4dd0806 0x8643e04e3b856a) (w 0x38ee35c8e3a8f83 0xefa71fc9cf1c8e 0x2f740c683bf943e 0x38fe71f81898312)) (q (w 0xefa724c63110c5 0x1de42d04bdd97ba 0x337619a8cdc9ca7 0x391a5eecd3317b9) (w 0x1c745ee4e599d6a 0x159c1d141898312 0x104463343a382da 0x3a72dce4d17bb))) (q (q (w 0x4302157c2af0552 0x39326c0c85b1b02 0x231472d8cbb1bf2 0x39be0bc8a229cb7) (w 0x301273bce5b040d 0x226c5e74c05905a 0x2a1c06982cf1b92 0x59c562829f0096)) (q (w 0x1b42998dbb1cce 0x29c69c8f2300c2 0x20943b8881b1042 0x7bc669833303fa) (w 0x4cc0c48f01180a 0x31aa030c1390252 0xfd47698511153a 0x5c4f5866b07ce))))) (q (q (q (q (w 0x83c19981f903fa 0x4e40308e6d1d8a 0x1fb2030c1170266 0x7e44f582c71f66) (w 0x1e4410a8213178e 0x36644668d9d2166 0x19ae05980ad014e 0x142407c89dd1b39)) (q (w 0x2164669882d0a52 0x29c05680b30cd6 0x18451281d103aa 0xa7c850877c80c3) (w 0x2eea335c9fd0b3a 0x2ae41c487919ef6 0x3aec47949dd859e 0xfb446a83130c5a))) (q (q (w 0xc4c651882e950f 0x1ad472b85b5037e 0x34b40318e471dea 0x14040a180ff150e) (w 0xa640eb8d9f0a22 0x328c1b18402958b 0x4443c844038a0a 0xd8c36784050616)) (q (w 0x38f4426864d1362 0x392c57584030a06 0x1ad41758be30b6a 0x34b41328e471dea) (w 0x20441c18ac51da6 0x1d0414c83cd1852 0x1cbc394829f0dfe 0x75c74a8319140a)))) (q (q (q (w 0x367c19981410312 0x2a1a0ebc231044e 0x289476981170a22 0x75c056820907ce) (w 0x288c10441d79b3e 0x2852175cd9f144a 0x2e45708a1f00e2 0x281414f81d70807)) (q (w 0x367c11382eb022e 0x1ca46a08d1683af 0xf3411387918e82 0x1b48558ae1053a) (w 0x18438e817900de 0xf42426c0ad0312 0x75c7d147918f22 0x288c09486b71a2e))) (q (q (w 0x6243c8829f0a66 0x89c426830d001a 0x59c4ee8f0083af 0x7540e98e6d0252) (w 0x89c056818903ae 0xa74036871c83af 0x75e0568bdd03ae 0x14045508fb11d21)) (q (w 0x754196830d0252 0x2b40eb85d90666 0x2f7443d4791878e 0x4a40998fa10fda) (w 0x1fb43c885ed100a 0x4cc7d083331542 0x1e4609d83c70252 0x3e843c881d7077d)))))) (q (q (q (q (q (w 0x10120ebc3c70266 0x2f840888309149e 0xc260368f968223 0x32f21dfcc1d1729) (w 0x1e8c697479195c2 0x8f4318829b1116 0x225c002821b0f22 0x38246808d828f23)) (q (w 0x1e8e002831d056a 0x225a426ccf716f9 0x16d45118e7503ae 0xbb408e825290f7) (w 0x89c575831b1352 0x1e6c5d887df1d4e 0x1ce439b86ed0dd6 0x170c1678e4706ea))) (q (q (w 0x239c85885c704b6 0x34474890310e2 0x22c43618069009a 0x430c84142538d72) (w 0x30342808b530c8a 0x270c5b58b910536 0x1a400685b5046e 0x26c412988969363)) (q (w 0x42c443d884902ea 0x94e35c88b100da 0x1bac704832d1a91 0x391c39b82b51452) (w 0x1c74424817506ea 0xb44648897059e 0x1ae436a88b104a6 0x1b448990b104b6)))) (q (q (q (w 0x94c13386c084a7 0x293e11b847a84a7 0x2944562c107037d 0x2fe446483351506) (w 0x2d4c6e186750416 0x178c2f88645129a 0x16d430a85db1aaa 0x188c313837906fe)) (q (w 0x1ae45408473129e 0x9a41be8a4f112e 0x42c4474825304fa 0xcd451488c896fb) (w 0x1eec4ba869f065a 0x19d456289710d8a 0x360c5a9894d0bc6 0x8c411c82090726))) (q (q (w 0x293c44b8b7d051a 0x2a04311894f08e6 0xdfc1bc837d0c4e 0x244c12982690d72) (w 0x23a4858827d0c2a 0xdbc1968e8884a7 0x1e7439886ef1a82 0x89c4a68b7d8cc2)) (q (w 0x96c15a8e090726 0x33825d8c2cf129e 0x3c1c80f88030a5e 0x1ccc3cd87410cc2) (w 0x21ec1b788490e6e 0xb3c5d888c90716 0x156c4d884c5112e 0x189c311894f00da))))) (q (q (q (q (w 0x1afc35b82691162 0x114413e825b04a6 0xa341c94253a162 0xe2c68b479b9aaa) (w 0x18c45b8487b9506 0x176a5eec3c71763 0x2f7443d4c05a1be 0x21ee77a901f0cea)) (q (w 0x393444582cf16f9 0x3bd468b8631203e 0x1914704822710f6 0x13143cd8c050bc6) (w 0x189c311855b1362 0x114412d86150d82 0x1b412990b10b6a 0x18c47d5487b84fa))) (q (q (w 0x3504395873506ea 0xc041848791059e 0x114412d8a29065a 0x1b5435b806904a6) (w 0x10bc70a887b0da6 0x94c2e1822715d6 0x42c4016800d0022 0x390432285da88a3)) (q (w 0x3f647d589dc8e57 0x1e461e386311116 0x1e440df8be70221 0x1b41298451085e) (w 0x1b4c36a86b700c6 0x2bac11b822710f6 0x442e185b50e56 0x186c1df800d2162)))) (q (q (q (w 0x1b3c00890b10b86 0x4461338e4710f6 0x19d45b88b6f1505 0x3bd4318901f1c9a) (w 0x293c3cd82530c2a 0x82c56285e306fa 0x2d4c1fa86451b86 0x42c42da8c050be2)) (q (w 0x189c54084730c46 0x9a41bf83790d72 0x2a121dfc27d0222 0x407c33a881d0ace) (w 0xcb477a86311782 0x1afc12983bf07ae 0x82c562879b08d6 0x2d4c1fa86451b86))) (q (q (w 0x42c42da8c050be2 0x189c54084730c46 0x9a41bf83790d72 0x205a088c27d0222) (w 0x94e46488bf0882 0xefe2b38f2d12e1 0x1d241e681d30cad 0x42ac1df86cb0f7e)) (q (w 0xc041848d1704a6 0x37645a982ff0c4e 0x9a403680690d6a 0x96c0888a4304fa) (w 0x3f242a342538c2a 0x33347c7442f996a 0x131421789df0f6a 0xefc70485d30ce2))))))) (q (q (q (q (w 0x1e8c15a90e30d76 0x188c30a8d1704a6 0xbdc54083ff135e 0x1ad431383010612) (w 0x37645a982ff04d2 0x3bd40888a4304fa 0xd0c5e081110d6a 0xb6c6eb42538222)) (q (w 0x1b341a58b531c8a 0x188c52182690b86 0x2f0216dc27d0d6a 0x110608883098686) (w 0xe0c1c58a291c99 0x16945c685630d96 0x345c77a86a30a22 0x188c31386150bc6))) (q (q (w 0x1ad4540846b1486 0x1104088825304fa 0x22fa228c7b50f4a 0x3c54318890b135a) (w 0xa7c15a85f19a2e 0x290c3a084511b06 0x44413e86b50c46 0x276c2a2837288a3)) (q (w 0xa7c15a8e4d0716 0xe2c8718e4c8a8b 0x4641b987f90706 0x45c5118a491a0a) (w 0x96c1138aeb0632 0x345c036800d0022 0x1cac2a285ae8d9f 0x170c31886cf1c82)))) (q (q (q (w 0x188c134825b0c2a 0x290c68b834304fa 0x151608886b51dea 0x158c4b88dcf1241) (w 0xa7c15a8e4d13b6 0x4431186150b86 0x2a0423583f904d2 0x3bd45218d1704fa)) (q (w 0x23222d7c1110d6a 0x200c1c1838b21c6 0x29240ba811906e6 0x2bac18c81171446) (w 0x15142d78e09044e 0x1e2465f8d171dea 0x170c22887290e66 0x34008862304b6))) (w 0x1ad413e826900da 0x44412982db1486 0x129d0b10882 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,193138594659002634868287946758),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,87421443186823),(21,1035927981665894568),(22,15503646784),(26,136903090692231),(28,1035928528602734689),(32,7969898747490334834823),(35,4300385880692871854407159949525137),(39,2535548817783202240660741470543901),(40,567608602161276519391595796357003050434577),(44,52174531574135881825911143057186021425),(48,76170849896262235811405857),(57,8412728726285238542450),(58,128105588326569),(60,6494033120253912924299),(62,7121222421509420777611),(69,27808651527870649867649046),(70,76473265944722270825103475),(73,7890565457472423925014783756255249),(76,9298167906338033598497),(90,932332544376094855),(96,1117006519592108152),(103,5030634339232965340198051218210984),(110,121510666289266),(111,16617236399593237087901235419493253126),(115,282270278373146871828672757766),(126,7748434236364347834515),(130,64383048328715367900954771),(132,132503433461929),(136,130305953718387),(137,56826155056903920744022156),(138,995394484165582994),(144,596752388456989396940082192529),(146,8043618173089700061319),(149,8412670175645214982294),(152,932345738851205267),(155,61964385023750113577902234),(163,626472924402976964624937893966),(168,12765709902292852555850),(195,66498631664601462463430801),(196,1532063),(204,544759510679549846363074363538),(205,8412728724089973891266),(213,121508115734677),(215,131956428595296),(218,8154433764214355206280),(229,131953946189936),(235,69823804727221513154469943),(256,1324114368224616454),(258,203417369329699),(259,15436611648),(260,873790146729820294),(261,873792345753075846),(262,873796743799586950),(263,124804368777350),(264,626453880758888271756243763228),(265,873791246241448070),(266,873793445264703622),(267,873797843311214726),(274,1026919682631073934),(277,194620672491619),(281,1040455771018895529),(282,959382729375531144),(285,1040433231030558870),(286,1035927981128999046),(287,6491138615640113003696900110884896),(288,12987485177736650776608),(291,277330306866150144393750085666),(292,465519862299957406928664150155),(297,9150652526932798677048),(300,74962256302719863272710292),(304,170159794802573447013674270624883251871770),(308,102266125508746),(310,1026944424864243906),(311,72846193360510444545376413),(313,63140865388219903370051416335550390344),(315,1013429223371161624),(317,75264524642109966758838415),(321,1121528813870252205),(324,1008889889078911009),(330,1121499123834839191),(343,1026919682966429835),(354,102815948218507),(358,11585073224685896048666),(361,2312442299146564760276648040136722),(362,11289920815357093109778),(363,8265006121920630620221),(364,101167352160403),(365,9150652514838976487538),(367,136351992373368),(368,139103657795805),(369,100617327632498),(370,851282596369686674),(371,819754100241612915),(372,1085487920612253835),(373,752188559281275026),(375,282280554205729115229634494482),(377,8523368653936427319490),(378,981898531509198990),(381,842260001467932702),(388,13825359962),(393,571996609764109550677863374870),(398,1581239),(399,131956428562528),(401,106115221528721),(403,75264118800228996578132168),(404,8597025012095827361942),(416,1080964526017429616),(417,1794162),(419,1040445325658185842),(420,869296444452053046),(421,8892371100398601560178),(425,1121528814004347056),(428,9187505475537685840044),(430,136905372278937),(431,75264192533143952200892568),(433,1116998273120780440),(435,1116994424628682904),(436,2535600816706162261670368614023197),(438,9298276011971886416024),(440,94905288935630121780789279),(454,8412728728488557166737),(457,9298280541963484004523),(460,113811735601266),(461,1139540462861721661),(465,940939013525403961419945697309),(467,6899897521421455327370),(469,9187505493130475708561),(477,8486484172436829192351),(479,9298086840443148673115),(480,76473561164692741804105885),(482,1013431425616298014),(504,14794739153262386675778),(512,76170628652453336196546705),(513,8523328103944373289094),(517,1121523315976560841),(523,1040455773233758343),(524,878307482668359705),(529,127243279833567804797796360),(532,8043618173089699971210),(535,104579684157835917459603515),(538,564567458592812495182448738452),(539,10469908508),(542,2028466290842674116885172300431366),(543,240188175866964210011030683674),(545,127007620407462),(547,12175328513094859710474),(553,119860459298954),(559,15033311328),(560,113813212414094),(567,113811937222791),(568,8265069192108837552161),(572,29319845736435318991872026),(573,7158160957199126675594),(585,12987052816778052313120),(587,117269494288329120636485649),(588,8412710712440176369806),(590,986388934379659398),(591,123708548259985),(595,1040434330541932691),(608,616566683415326498249984049267),(612,463044285080035348293084069921),(613,1522266157712302098),(614,34458075586179676921987090),(616,14295916658),(618,117112149532786),(619,14698569842),(621,14161174642),(622,981901281160478835),(625,1040451924338589843),(632,1135043461982658740),(637,4888575735318684794046332956573725),(638,1026940026213752974),(645,127008761004201),(654,297135835857880420980431011864),(664,9187564041576979857602),(665,11812429963),(666,9187505488733100589209),(667,136904298848457),(670,136902150922385),(674,492781045788487283576683919139835891613751),(679,995415928669298886),(680,1687655),(681,121510196109427),(684,9187564044324550647967),(693,123314123386407213708361757),(695,15975290212992829071374),(713,1135030266232520860),(714,120411019985010),(717,37783396492999085485949016),(727,71636455667956296339644472),(728,14295441555),(729,1884387),(730,1859699),(738,626472924403031007821271941312),(740,16644882552),(743,74961739721824905826025586),(744,1049465722005274738),(750,8892398124748231852202),(751,136904701427881),(754,69521278336081311319507059),(755,114363102224523),(757,13282160193960348811304),(760,96723363656030572427804720),(762,75264044999738604322881730),(764,1013426478417846350),(765,1035941726299537547),(766,9150634525732053311656),(767,13893132430),(768,1117020816129196200),(769,7600923335263932129311),(772,517276387849255355810583870719605722005521),(773,11806461178465904492561),(774,7708172341677700124820318760296474),(777,14564114486),(779,2535585955985303143781221217329166),(780,72846303964405995347959950),(783,1085481873164337325),(785,138554573168812),(786,131957301805228),(787,138554371711148),(794,1751961834812653646),(796,36574175444400737622622240),(797,37781108803955435071840278),(798,74960559017599351705911430),(799,131951999377438),(800,68010047157495888950247560),(803,8892267506062165672078),(811,864778000343646241),(813,132502560841867),(814,13651153631026661310546),(816,13651153631026661179442),(818,1008911880251326497),(819,8412553067759641428140),(820,1121528813869990002),(821,2880342351894699334834249099640858),(822,123709621993496),(823,7637825843261164798098),(824,1099002567986659442),(827,13872496542212319518776),(828,7969952822571901829256),(830,16107962464),(831,2515308503280075497729613917339700),(832,9298280541962477576307),(833,9335174030106943537182),(834,136905641074802),(835,136905640812658),(836,134704470073458),(840,528139004677211781937263213393462801203217),(841,1135043461982617715),(842,1117027411990839411),(843,13960241230),(844,96718677800160054364004384),(854,1121499123901980838),(858,2072690),(861,9298276038363923882136),(862,68009715170147407175557153),(864,138553096355955),(868,1135034664882667692),(870,132503433453707),(876,139104932995265),(878,14351864145614343323654),(879,1715937986266988600),(880,10671571097),(881,14315123789751604543522),(882,14942159955973048975366),(883,15089733908562725388294),(884,15089887040847405711394),(885,3449143),(886,3514655),(887,3547451),(888,8265123235304366096417),(889,47153494035810483368894497),(890,14094033031),(894,3449113),(895,3514649),(896,3547417),(897,3416349),(898,3514653),(899,3547421),(900,3383583),(904,136905573728409),(905,3547423),(906,74961997980743887515541642),(907,5050884559977079715573459506569356),(908,3187043),(909,1117019163707097185),(910,10671571083),(911,3186983),(912,32040223802813787805122570),(913,123709756735645),(914,3186995),(915,136905372598441),(916,3383607),(917,8892398123648451821734),(918,1292586425543950368),(920,3547447),(921,3383611),(922,3416379),(925,13872496542762679066649),(926,1121528813870227632),(927,80273610948709),(932,3547457),(933,126453636219014),(934,8744747577974642131084),(935,14942313105852063088706),(936,711649014735487006),(937,1035908187906162790),(938,8892357578055988297867),(939,15052993570294320398402),(940,1080944184179867760),(941,3187019),(943,3481935),(944,8117553796213210980506),(945,3187027),(946,10671562894),(947,8043618172539943247899),(948,1292583126337929242),(949,3039579),(950,3514715),(952,702641815480746012),(956,3514721),(957,1116972981198831736),(959,80273610948714),(960,8412728727937257513105),(961,932347388588277895),(962,10671497351),(964,3383659),(965,127008761307319),(966,14905473674646081077292),(967,127005874872384),(969,136355079839911),(970,711654513233231905),(971,3383667),(972,3416435),(973,9298280541963484414123),(975,1121502422704242712),(976,4888625281636709077672390449823777),(977,9298244507116600918155),(980,114363102060679),(981,29319808829436374502596625),(984,76171477306276165937881288),(985,37783396492986988307603485),(987,3416445),(988,1687747),(990,1035949424625729650),(992,1135039609665093801),(993,711652313672458273),(994,131956831666206),(995,354088633525081903613127950367),(996,1026919683100868776),(1009,72846082531392026856136735),(1012,9187514500330804592840),(1013,564566854351322172346376364171),(1014,684627416971264024),(1027,1040450275138724034),(1031,616566985757421332853243265200),(1032,11806208973589243494429),(1041,117108257243250),(1046,15100739608),(1049,127005942538291),(1055,4543769830269976613703121300045838),(1058,1121515066619011186),(1062,69521278381151396480745587),(1065,819735405792378934),(1067,837749804301860922),(1068,1008911880117420065),(1069,864771402066083904),(1071,1121520564311597170),(1073,927821796849270862),(1074,981864992377716826),(1075,8265010638717283434592),(1076,47153494062834282639138847),(1077,626470506145563418837789565122),(1079,1040451374650351820),(1081,981899081869263046),(1083,75264524642111064458494120),(1084,7708108006276379231926934898696224),(1087,1085494518957596849),(1088,1135006073687965820),(1096,127558852821161),(1101,68917073748277462696476786),(1114,130872713745144500380434487),(1126,7158106903557298151558),(1132,3121499),(1135,990879339733221515),(1136,106114684657821),(1143,117269494288334069109948482),(1152,623997044324469246772938997942),(1155,716158662616424472),(1159,1008919579114848289),(1163,1008889883777048600),(1170,75262753524965619140796440),(1179,7158205980549338767499),(1181,7084387480707046834209),(1182,123708951339167),(1185,8264843990136363687960),(1189,10201333784),(1192,7600878292668978028559),(1195,9150512881256066441231),(1196,75264524628598619060584605),(1198,1139543212178546882),(1199,1139543211977072834),(1200,1026942225639678146),(1201,113813011112078),(1202,309512515282083774287235506198),(1203,19647258430245742634549270),(1204,9150621011629736509529),(1205,9150666047626010296409),(1206,10551947470165694996502),(1207,113813212446865),(1209,1292568830941724704),(1210,3449209),(1211,3088705),(1212,596758433233301089616807788576),(1213,1026940025743884441),(1214,36574286124867380446691360),(1215,36574286124865180886564896),(1216,8486484160886587252763),(1217,571983612040409045366091284506),(1218,3088695),(1219,2892091),(1220,74962256293719262832951494),(1221,118761216139399),(1222,1040456872140914830),(1223,8412692695292820635790),(1224,8412670175645416308881),(1225,8855301948774091194429),(1226,10671513742),(1227,3732416480631746550397719739105311),(1228,13490135175),(1229,16108011627),(1230,10551947470165694996494),(1231,86441775180659589822799886),(1232,1008911880251637793),(1233,932354533937168400),(1234,981898531575742554),(1235,100615985512590),(1236,11437526296992653131814),(1237,9335137994166656057497),(1241,14027399318),(1242,72846193301955953345216706),(1243,981898528287678579),(1244,10551974489564368805902),(1245,136902151151773),(1246,2629947),(1247,1445688469694595114),(1248,309514328670813196232205615135),(1249,127558852821175),(1250,136904768422041),(1251,19647258394216945615552526),(1252,123709018415257),(1253,7674777866107433869448),(1254,132506252411087),(1255,13892837530),(1256,113813011087499),(1257,905310946544746632),(1258,13023964301730452537376),(1259,1445708812874547232),(1260,5111783787105867728240463094333640),(1262,34231515500377536120689468782038794266),(1263,3383643),(1264,1589821252104241226),(1265,75264524637607467851423944),(1266,45640528773177699329105946),(1267,29319845686888028321480733),(1268,1134987379708313724),(1269,1008886590141939808),(1270,9298028310144627409052),(1271,68917073748282960456048834),(1272,76472970819354333076381890),(1273,1121528813870129336),(1274,127007553347786),(1275,15101296793),(1276,878288799226003489),(1277,9335079445721964413122),(1278,29319845722916825407553568),(1279,1139547611097399374),(1280,309521584070535900715876286496),(1281,2629943),(1282,19647073926779507122053142),(1283,2547999),(1284,8412584591306959995019),(1285,12953551021),(1286,16980123821),(1287,127005875388566),(1288,113810125045899),(1289,1026944423119003793),(1290,113811266027679),(1291,14315123807345938333762),(1292,131955221053470),(1293,87421711753363),(1294,102815008759955),(1295,932332543839125638),(1296,824241204979908742),(1298,1597590),(1299,113810125045910),(1300,132504104698040),(1301,1400651923061030938),(1302,14698143891),(1303,12482895930),(1304,3416411),(1305,68917073707742313915228188),(1306,69823288434587174737920102),(1307,132506654916777),(1308,132504104575133),(1309,139104395731117),(1310,981898531508961418),(1311,16107421726),(1312,96723216019022085041291296),(1313,1532018),(1314,127005875323022),(1315,126457662914590),(1316,13825720350),(1317,1134992872366907451),(1318,8486340029205837258813),(1320,1134992875118403645),(1321,15503745190),(1322,19647110820264355939139598),(1323,1013393482733314071),(1324,37222805922695227471906260298668179487),(1325,102816149545099),(1326,113812004274315),(1327,1085481871889268902),(1328,118761551487123),(1329,1085491219147538608),(1330,9150670557827942449320),(1331,1966183),(1332,1121520016770121873),(1333,132505715417264),(1334,72543814295617704243101838),(1335,1135030266030686301),(1336,1080987070167130256),(1337,1040445877024596103),(1338,1116998273120780461),(1339,14497112214),(1340,37783211921949166198521888),(1341,68917073694233166850736242),(1342,65289669010057027776749704),(1343,9298010295746184970396),(1344,138554371571884),(1347,571990565135344743904415260694),(1348,9150449853955188408377),(1349,869296994879168658),(1350,8412728721340858810515),(1351,309521584070553912365539541018),(1352,9298275992726473170974),(1353,3088755),(1354,55617118538808251510825103),(1355,55616786497414924738887814),(1356,1116998267818156087),(1357,8265127720761850642528),(1358,571996609764109550677930729494),(1359,102265722617994),(1360,1116998272919207993),(1361,2398346975798534291481),(1362,8412728729037172129949),(1363,76171218835662161023672476),(1364,6863008486290155315225),(1365,8892357580805304344770),(1366,13892837511),(1367,770066411365351035276938838048),(1368,72846488503903778604712080),(1369,6862873374452841963543),(1370,309521583664748077784295014425),(1371,9529810983),(1372,18136064262251954405949466),(1373,9150449851754554531870),(1374,1116999922856960055),(1375,1117027412326383731),(1376,19647258430258388293386262),(1377,12684992654),(1378,66497856869814173953056908),(1379,11585073225236054728730),(1380,972877035583225992),(1381,1026942225169916054),(1382,1085491219147604110),(1383,118761349963929),(1384,1085491220020134095),(1385,132506252238926),(1386,702640713820807199),(1387,626472622171585122908306514120),(1388,10201194520),(1389,8855446081008154804368),(1390,13960339651),(1391,123708951306390),(1392,127007486197902),(1393,8412728729038447247554),(1394,7084252354570109820987),(1395,14094229639),(1396,6936818031167041331340),(1397,69823878671839741628178578),(1398,114363102478495),(1399,132505044336841),(1400,14496882823),(1401,14094508182),(1402,123709353934998),(1403,8117283551094550700171),(1404,9039931536143424225474),(1405,1026944424662892738),(1406,3914940843157395123115444261830678),(1407,8043730777923791315082),(1408,9187505493132019597506),(1409,1026942225236975816),(1410,1121523865262686420),(1411,9187577558973267247304),(1412,1693488158186733624),(1413,13893132447),(1414,1085491219147604166),(1415,12953493680),(1416,1026944424125579409),(1417,9335169500119573962904),(1418,8892357587952331268290),(1419,9298280537014675341427),(1420,58034195383254618657267743),(1421,15101264077),(1422,100617260679225),(1423,13892837523),(1424,12953518253),(1425,15101296841),(1426,136905573990569),(1427,1292586425544015904),(1428,3579078226246335963158),(1429,864778000343957537),(1430,27808651491856696322809878),(1431,309504657042854804172140847118),(1432,123709823754385),(1433,16926990841650492131688462),(1434,9335065932722649694272),(1435,1121528813870252208),(1436,8412728726838417309849),(1437,132505110650929),(1438,113647919311233919278841905),(1439,1020135437826175646525613670425),(1440,104579278329466295849443359),(1441,1135039612819579088),(1442,66498742214450520209424524),(1443,72846340898429289400500397),(1444,29319698112917294823981078),(1445,132504104542361),(1446,132506722214096),(1447,72846193301955953076748427),(1448,12953395353),(1449,130304208887976),(1450,127007687565462),(1451,12765709902292852490266),(1452,114363102093451),(1453,29319845736440270149648410),(1454,900821639964467334),(1455,120407194837134),(1456,716158662482206859),(1457,36572035410387666330664985),(1458,1085494518957400233),(1459,106115221495953),(1460,139101174431901),(1461,127008761233591),(1462,5030634339233002188644153371787423),(1463,9298086840439994327101),(1464,9150512907648506642489),(1465,4612122915974116999197),(1466,14497235079),(1467,114363102478471),(1468,932356186828890247),(1469,8264852999535111446559),(1471,1139534415615557660),(1472,1035948324644380819),(1473,136904298954960),(1474,123709823778905),(1475,14094090329),(1476,240188176272882659873069162527),(1477,8043618172539877081231),(1478,15034073184),(1479,126035128862779262621941786),(1480,8523413677836462268531),(1481,127008761307271),(1482,1121530463808970968),(1483,7969930272687390818439),(1484,869298093518168209),(1485,12765561280205473407007),(1486,9150666051479267909830),(1487,16106995791),(1488,1121530461929537689),(1489,1697892797673570336),(1490,1008911879848075288),(1491,15101239504),(1492,1585381974309797920),(1493,127008090243279),(1494,37783211921946417352228890),(1495,8043712753078981705863),(1496,9150512907648506880057),(1497,596758433233301074223644999712),(1498,819754099772031030),(1499,1950076232918024206),(1500,981886983818403975),(1501,7600923335263932358715),(1502,9187564043226246914162),(1503,1135030266232520905),(1504,14631419994),(1505,3914950763908924189811467533164577),(1506,14497136663),(1507,873795096142897298),(1508,277331515939597768003812868140),(1509,8523368653385798598790),(1510,710650428004830577800832614425),(1511,15101296853),(1512,132504104689837),(1513,12766119758996068589594),(1514,981903480251269235),(1515,864778000343892001),(1516,12765709898993713274909),(1517,837770146072289395),(1519,68917073739271363154796738),(1520,9335079443521531822237),(1521,1040451375187173491),(1522,1085494518957547718),(1523,132506655146185),(1524,132504104698001),(1525,132506990485703),(1526,132506990485680),(1527,87421510426766),(1528,8412584596254762442891),(1529,132504104665233),(1530,72846304054485687295557746),(1531,127005405356167),(1532,132504104689789),(1533,127008761258150),(1534,1135043461982617789),(1535,127008089751687),(1536,29319845686869884500394006),(1537,1135044009322422387),(1539,119860794826867),(1540,1085492869623152834),(1541,66801195287018481039032521),(1542,6863013045421294633075),(1543,9298239943588489093232),(1544,1135039612752363721),(1545,1008893188151312417),(1546,8412710713539151020189),(1547,9150666051479267827827),(1548,136901546647641),(1549,75264524556531677361733805),(1550,1121521666105114818),(1551,1117027409843110003),(1552,1085494517749522601),(1553,5111783787106089120697293175537779),(1554,8264843959344669401113),(1555,1121523865061171353),(1556,11806479192865622130720),(1557,7084369466307731963937),(1558,11806479192865622065184),(1559,1139547610493149365),(1560,9039945047492867514483),(1561,837770698042974323),(1562,119856365101171),(1563,12953518225),(1564,309514329630174497402702397472),(1565,8892393620597372199057),(1566,5050916748228279694518374927654944),(1567,86441553675610017862246425),(1568,990898032504709268),(1569,932347937874485393),(1570,127558852821199),(1571,11584893080700599877643),(1572,1121515068766748853),(1573,5132066196407472442731635341385922),(1574,75264524628593670587252920),(1575,1085497266528428177),(1576,11585253399457786454071),(1577,74962293182698311858643142),(1578,981871590654828571),(1579,14020088512500852293692),(1580,1026942225639629000),(1581,8855148809891133005857),(1582,1135039612819472587),(1583,1121528813870244045),(1584,118757927313522),(1585,1292566082363932698),(1586,126035128903319903525101618),(1587,113812742332555),(1588,8412728727938801459403),(1589,123709622419576),(1590,1035927981263011974),(1591,1121528813870399695),(1592,66499000698578623949652111),(1593,66499000698578620929720463),(1594,7379494858986439647366),(1595,309519768837001462063827255318),(1596,1040455772629557383),(1597,981904029939548275),(1598,6494033124102673408139),(1599,127007485812883),(1600,8043712772873949134986),(1601,9187577545775973195927),(1602,571997215223580450918095143027),(1603,1121523315305160857),(1604,972863841443668104),(1605,8412728728488221728962),(1606,16107618358),(1607,132502762283147),(1608,1026944424058912962),(1609,118761350357193),(1610,12885549120),(1611,986375739837390954),(1612,126457663193152),(1613,9335174022963675136194),(1614,16926990841650492131713038),(1615,9335079445721964552386),(1616,72846340947973834647601346),(1618,75264044999737504878420162),(1619,1121528811319795827),(1620,1085492866602918065),(1621,66497856833785376934101137),(1622,136904768463029),(1623,702645114417717281),(1624,113810125013137),(1625,111611974123661),(1627,116009685147786),(1628,118761148833927),(1629,864778549764112448),(1631,13825916982),(1632,6715331001493094449206),(1633,123708346933398),(1634,4612122915974116933661),(1635,1116992773347090489),(1636,10671562897),(1637,65894168840374084862853258),(1639,1026934524561440903),(1640,7785363769252576936051),(1642,1135028616763654330),(1643,113810125037703),(1644,114363102445727),(1645,12214657078),(1646,309521584070553915114050027549),(1647,8892204447968384860294),(1648,76171514199764863649734771),(1649,127007687565335),(1650,123709823770769),(1651,13872514559911175979096),(1652,106114684625049),(1653,837770147884507251),(1654,2535600813381616239697596120277017),(1655,132502762373262),(1656,106114214731921),(1657,139101174407321),(1658,106114483200145),(1660,1121515067424546930),(1661,113811265994897),(1662,7121294492848293650486),(1663,990895282651816076),(1664,1049465169229701254),(1665,1008911879848673313),(1666,8043708259925788049435),(1667,7121294495598012334134),(1668,66498447057536491931697290),(1669,716156463526002742),(1670,10551947455322220896270),(1671,711654512695975969),(1672,68916852369334729495330955),(1673,118760544723082),(1674,972892981723054215),(1675,13825949754),(1676,873796744135131270),(1677,8486340043503045820550),(1678,981898531509100682),(1679,102265722724494),(1680,125358218403975),(1681,44131105699797613446176793),(1682,123709555286161),(1683,1121528813870080169),(1684,127005942538390),(1685,8080619775119255486618),(1686,873778601589293190),(1687,114363102314635),(1688,16711950544),(1689,12550660243),(1690,5866749245605387747352),(1691,127008761307302),(1692,120407194738827),(1693,8744765601171123798112),(1694,108864201736338),(1695,623988277804297955955510034580),(1696,11437499272096421175334),(1697,1044961022799634534),(1698,8412584596254762442899),(1699,127558852665510),(1701,127008760782983),(1702,1135041810433212531),(1703,1966159),(1704,100615985447057),(1705,1135039611141693582),(1706,1121528813870399654),(1707,68917073748277462763585693),(1708,68917073748281311054282909),(1709,584376614251204040031361687691),(1710,1121528814205796553),(1711,9187564043223428407410),(1712,87421443252359),(1713,7600896314770914394139),(1714,8855274911783164182555),(1715,309521583664748076135027572765),(1716,936852637952909448),(1717,1121523863517569138),(1718,1026926829993599111),(1719,86446239720617418101612558),(1720,4543737650481146651058823999266847),(1721,10671562887),(1722,120407194804371),(1723,1026919682899542184),(1724,56826413423925238221193367),(1725,810742502202261534),(1726,864790096045736000),(1727,16174817464),(1728,69822550470226090971447360),(1729,1135039612819210412),(1730,873797844183695503),(1731,9335079445721024921794),(1732,12416532649),(1733,100616455315603),(1734,1139547061341700269),(1735,864778000343941153),(1736,8264857502583775559738),(1737,623996740321928747607938793624),(1738,127007485902963),(1739,8265123232005697019962),(1740,10671595667),(1741,1013422628717961364),(1742,87420973473808),(1744,1080980472493310064),(1745,16711950556),(1746,12282380423),(1747,9187519004479986278547),(1748,65289816381322892860866696),(1749,132506721984685),(1750,9298172442927037055132),(1751,792724804486701086),(1752,102815478538382),(1753,6789199049178161004692),(1754,103916399698089),(1755,1103501769634365555),(1756,1135028616763613340),(1758,136902151110825),(1759,7969939295830436675730),(1760,127005405470855),(1761,127008761053319),(1762,136128400686889749762659555718424179056646),(1763,1044962120163614886),(1764,8412728724089973784721),(1765,950359589014364275),(1766,864775251229229120),(1767,8412728721890346549405),(1768,864770299802165273),(1769,15436636306),(1770,1008923428546789520),(1772,12483764393),(1773,7969898747490334834833),(1774,1135039612752502985),(1775,1121528814205984944),(1776,15436333086),(1777,72846193360509896266252482),(1778,8892357580805304238225),(1779,86446239720617418101612566),(1780,5866771760855215292522),(1781,9335174027362191507637),(1782,824250001945419890),(1783,72846193189352766977687718),(1784,16107913306),(1785,123708951314577),(1786,103915661402278),(1787,69823878811473871608455283),(1788,1040456872140988566),(1789,1302663),(1790,39881302521181481522378353767756202124),(1791,8080547694432385982598),(1792,9187564043223428407462),(1793,8302021236950171861131),(1794,14496981139),(1795,2398324453952106733582),(1796,11812520075),(1797,12416524427),(1798,941344690761965702),(1799,7121294485151041167390),(1800,132506252288153),(1801,58034306113265254154682432),(1803,15637749902),(1804,10671472775),(1805,981898531710288010),(1806,1135044011469701289),(1807,9187505493132220842129),(1808,594279228978066643760893263987),(1809,10551947467966604615705),(1810,896308694488260742),(1811,68916298863415429503811720),(1812,8892199938323725557814),(1813,8855301933380123099169),(1814,7121262966551994310710),(1815,8412728729038447386818),(1816,1013429225384230936),(1817,37887237383853617200278203406392328328),(1818,131957301805227),(1819,91819892392071),(1820,75264524651096823370743981),(1821,16174817467),(1822,128106460790951),(1823,12953542815),(1824,130304611582118),(1825,130305752514731),(1827,1966286),(1828,927821796849270891),(1829,16175112368),(1830,13825998912),(1831,933474495296642634549762899982),(1832,74962293209725405503029390),(1833,1932097572362125344),(1834,58034269170230913495998497),(1835,1085489020795371696),(1836,16712016078),(1837,127006479212608),(1838,72846304054487886520344770),(1839,7084252339176946802713),(1840,626472924402994984521878175920),(1841,9150666051479267647654),(1842,69521647356570215791575240),(1844,779206308150755462),(1845,87421711663243),(1846,10671595659),(1847,87421711728779),(1848,136905372786883),(1849,1121530463808970936),(1851,12886204480),(1852,10671538321),(1853,113809252540446),(1854,828762948898177171),(1856,8412728728488221622417),(1857,1026926829993599118),(1859,8855419042361449373723),(1861,1008911880251736097),(1862,9150634513636217192607),(1863,8412584596256037666984),(1864,16107372568),(1865,8412728729038312980637),(1866,87421510336535),(1867,8412557571359201657000),(1868,1026919682631073959),(1872,8412728729037709107342),(1874,16107700288),(1875,132502292406414),(1876,14496686215),(1878,85222285762590),(1879,1026942225169875094),(1880,7084198277837396107289),(1881,1008911880251703329),(1883,127005942538418),(1884,8080547705428643233947),(1885,136904701403248),(1886,1013428676367556761),(1887,9187577554575019221164),(1888,11437499272096421175318),(1889,8412728721340859228354),(1890,87421308977176),(1891,810742502202212376),(1892,98967590600810),(1893,1026919682631098536),(1894,927840490828922958),(1895,107212048482320),(1896,554663635604325655665584472097),(1897,1769667),(1898,475416733042563173506897158177),(1899,648580475862655057),(1900,69520392784293677667336326),(1901,11811512359),(1902,8412710711890152063111),(1903,1085497266461343889),(1904,1008905284121591904),(1905,564555065922452715531917860897),(1906,702645114417979425),(1908,837766299258249351),(1909,87421711753355),(1910,1008911879848984609),(1911,936845489785151623),(1912,716157013416091783),(1913,139104396050625),(1914,16913121404),(1915,15436283928),(1917,12282224782),(1918,1035926881885814886),(1919,10551803352778528759833),(1921,1026942225169874967),(1922,8265010643114659086369),(1924,873792346222944394),(1925,9187311814154826997899),(1927,114910240563337),(1928,7969934784534295027859),(1931,12953550993),(1932,132502560956561),(1933,106115489964177),(1934,123315045737123898500644930),(1935,6863017558368784269427),(1936,6936682921528617214091),(1937,10671571089),(1938,113811266027659),(1939,87421711687819),(1941,986402681496264843),(1942,113260167520284),(1943,117570471193471488694116358),(1944,1121530462734917785),(1946,9187564032779745771693),(1947,8412728728487886078105),(1948,123709555335313),(1949,8412728726287990104209),(1950,8412728714190879137937),(1951,11140472847),(1952,106115020071065),(1956,117570471175457090184601610),(1957,1121522765615906912),(1959,8412728728487684751513),(1960,9150593972440189042721),(1961,1049465169229775018),(1962,12765583798204147130397),(1963,68917073743777711762456721),(1964,8412728728487013326993),(1965,11843327642267988451354),(1966,9335151503315935133873),(1967,1013423729169129617),(1968,15975290227836303171598),(1969,96723215973969593341706272),(1970,14020088509750865256508),(1971,9187564041576979849410),(1972,9187505493131415617730),(1973,75264044999739703767351453),(1974,9187505493131415535773),(1975,1026926830463352985),(1976,34758831188952601950732314),(1977,4125806661722910743014263376384913609589063714),(1978,1085495068646301872),(1979,16107651130),(1980,626472924402904899882799308945),(1982,8892267487368790024334),(1983,102266393952422),(1986,864770300876505137),(1987,8117414164280441471121),(1988,1966310),(1990,113811265994887),(1991,13825703964),(1992,127007485984903),(1993,1135039612752101545),(1994,98967590600783),(1996,102815008792729),(1997,1121528813870096557),(1999,15101198489),(2000,15503999111),(2001,13825671192),(2002,15436873824),(2003,7158165463545855164550),(2004,8855419025868774957083),(2005,8043708243427744768027),(2006,873801143523885190),(2007,206716307021912),(2008,1121528813870317752),(2009,8892357587951122882713),(2010,76167713706561583562072155),(2012,37887480772766443021092091777892057224),(2013,5866744738157469376545),(2014,8117490716677812420753),(2015,12987070831177367224352),(2016,8080633257327412322444),(2017,6789217056979600720008),(2018,945857636842258569),(2019,139103322177693),(2021,72846082639478968474411041),(2022,131953609793590),(2024,995412625906122888),(2025,932351236409270411),(2026,6973711525362110013470),(2027,8855446047466539458593),(2030,7969952807728763314312),(2031,810742502202245148),(2032,1080962878159519856),(2033,1135039612819316912),(2034,1135026959979126877),(2035,9150666030035837517881),(2036,8412584594056007590023),(2037,828748653367812232),(2039,864778000343506977),(2040,8264961087019841667105),(2041,9335174030110903509197),(2042,8043618171440365453455),(2044,16643981391),(2045,1026919682966642856),(2046,10551803340134145040398),(2047,1080944184179867727),(2048,3579078221848289452046),(2049,68916298863400586096828552),(2050,131956428505167),(2051,1008893188419747873),(2052,106115422855313),(2053,309514329630138465305269288977),(2054,8855301930079440609313),(2055,9335169526511208628397),(2057,9150422813660022513722),(2058,711654513232846881),(2059,9150512885652569923662),(2060,871584748658467005220858331168),(2061,810742502202146832),(2062,139101174341777),(2063,16644685944),(2064,869293696008462448),(2066,7600761203479598972961),(2067,9298140911124588765262),(2068,569514684466392648590369620102),(2069,120407194837142),(2070,869295894763380881),(2072,864778000075071521),(2073,1085481873164558512),(2074,8892371094902654230704),(2075,1040445326933450891),(2076,990912328840593562),(2077,9150593986187239162008),(2080,16643981425),(2083,8892371089404491858087),(2086,127008090218646),(2087,9150593983438795243670),(2088,8523422702080093708430),(2089,1040451924406165709),(2090,1135039612752240809),(2091,8744738590020196720838),(2093,7158178974346951868550),(2095,1085494517749383337),(2096,37783174879836731571675161),(2097,113810125070475),(2098,8523368653385798639754),(2099,12953428110),(2100,1896081970556502072),(2101,132505111371949),(2102,1139543210835968173),(2103,9335079445721628819601),(2104,10551947454772330766350),(2105,9297870667660967288857),(2106,8855148809893817745441),(2109,8412728721890614984857),(2110,8523413695430258942090),(2112,8892357587952868016281),(2113,9150666051479267631272),(2114,16108011726),(2115,127005942538416),(2116,100616522416158),(2118,16913318012),(2119,126458871267424),(2120,557138306461838821665126088838),(2121,12953428125),(2123,15436562490),(2124,15436316700),(2125,15436824666),(2127,8006643616849647968390),(2129,106115221528733),(2130,11584825526706189361181),(2131,132506654687401),(2132,9335174030110903435433),(2133,1135009371148263485),(2135,977390532828741798),(2136,1884366),(2138,8117274542246028517515),(2139,7674750842310646415500),(2142,27506087995559712257204238),(2143,309512515282083774287235506190),(2147,1085491219214647472),(2148,8486367051903113371681),(2150,995414279200170137),(2152,1121528814205984941),(2153,8892253978219175354504),(2155,9335079445720152088721),(2157,12765583798203610259485),(2161,1085473625686319257),(2162,8412566580757278294173),(2164,995409880751382726),(2165,136347495153691),(2166,72846193360509895662207170),(2167,113810125045907),(2169,6715331001492758904886),(2170,72846193360510446223368386),(2173,131951059656720),(2174,2398324455051618361358),(2175,67706967156870089911959585),(2177,8265010639266368323617),(2178,1085491219147350155),(2179,8080538682834816122944),(2180,127005875159091),(2181,8892357587952800989378),(2183,106115221495945),(2184,6936809037162194616460),(2185,120407194837145),(2186,8892357587952800907417),(2187,66801121355896757796577416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba220cc9516e1 0xefc26286cb11b2 0x345c77a83ad0ce2 0x2ff47048b530ba6) (w 0xad4610865305ca 0x110451483830f46 0x188c30a8cbf066a 0x11ac1ff8269001a)) (q (w 0x290c35a827d1502 0x444129832d05b6 0x407c08883431782 0x357c2d9885e84a7) (w 0x1e242a285ae85b7 0x17c43a087290e66 0x39cc75f829f065a 0x1a1c3cd85ed0726))) (q (q (w 0x1c9c5a982db197e 0x188c1298a8108d6 0x44452186b504fa 0x4441a18bc12162) (w 0xe5c3db86ca8223 0x2fe468682070e16 0x29bc84690991bc2 0x2e0c5a98ac50992)) (q (w 0x11cc31386150e4e 0xdfc10580ab011e 0x2ddc84d80b906f2 0x9a435f8489051e) (w 0xfd423284a10bce 0x94e088827d1502 0xe5c3858b8f112d 0x159c0b58d0d19ba)))) (q (q (q (w 0x423484c8de1040e 0x4645e681c885cb 0x14446f082070c26 0x40c284904f04ee) (w 0xb940df80ef01d2 0xb7c12b83d70f42 0x11ec84d8253019e 0xffc239862708ea)) (q (w 0xa4c055808f0b86 0xdfc1fa8b770416 0xdf41bc8a430d7e 0xa3c6c180b904d2) (w 0x12842f384650912 0x41f413e81111502 0x9a435f8a430b6a 0x9f454084a10bce))) (q (q (w 0x390c81b40e98222 0x3a435c82690222 0x159421f425384fa 0x426484b816d0712) (w 0xb9610388591f4a 0xb94489862f1349 0x190c7798253037a 0x4414246848f095e)) (q (w 0x1b403180690bce 0x1b5436982691c86 0x96c07486b90d6e 0x9a2031c11104fa) (w 0x188c23586b90bce 0x9f408880631c6a 0x33fc0cf81bc80c7 0x44635c8f7e81d3))))) (q (q (q (q (w 0x14220cfc6b71be1 0x18841e0425399a2 0xb960fe891684fb 0x9f65da827d1025) (w 0xdf66be82e51dc1 0x391a217c78513d5 0x1ad42da8f891a6e 0x20a40ef8848887f)) (q (w 0x4cc49b819c8883 0x1adc35c81d503a6 0x250c0f8881b014e 0x11462cc90151dca) (w 0x56a235c0b91e59 0x2d44771804906a2 0x7d473c87db141a 0x1adc0ce80eb08d6))) (q (q (w 0x14b40e886b900ce 0x19c0ce80f90a12 0x1d9409481d1186a 0x114435b86b50d72) (w 0x114640981df106a 0x3664793878510a5 0x7ec41a87cb08d7 0x38a464644c983ca)) (q (w 0xf6c26487ef1e82 0x43ca228c451076a 0x15167938d611a16 0x7dc7f887cb1026) (w 0x114444281ff05ca 0x3e1c1a444518b32 0x28341b045af876a 0x184c28445c3976a)))) (q (q (q (w 0x2cc43e545d38aa6 0xfe481d45e783da 0x188615a873c8be3 0x35846ba8d3910a5) (w 0x188e41a87ef0f96 0x2d12313d0d70f95 0x147c321c40508da 0x5f42bc8b230b52)) (q (w 0x12cc0f087ca8d0f 0x169c57d85290cda 0x1422367c8891126 0x43c081814b09ba) (w 0x1ad430983d90b5e 0x204c3f787cb076a 0x77c0f281e9110a 0x20d4367888f1fe2))) (q (q (w 0x1b4e27c86948d9f 0x302a367c6b70d9d 0x15fc2c58be11322 0x77c0f488130f96) (w 0x224c4448961111e 0x2f8c17046d5906a 0x15dc4fd89f11136 0x224c44489610daa)) (q (w 0x141c0778da88dab 0x1604212843113a6 0x4a44b08fc713f6 0x2584212850c8f13) (w 0x1e4609488931112 0x57c12a8f0f0ec9 0x1e4420284f71fa2 0x22244b086d50252)))))) (q (q (q (q (q (w 0x223a36ac4691126 0x2f844fd881303e2 0x204a3c8c8891126 0x7c441a87cb08d6) (w 0x3492235c1e503f6 0x204c0f687cb193e 0x1e44235888f0b12 0x11ae44488930fde)) (q (w 0xf741ec83af1c59 0x223a3c8d01d0692 0x224c0fb81f30c4e 0x161464846279112) (w 0x1f2c36a81f5111e 0x224c31388850f22 0x170a3d0c46b1112 0x2da47a0835b06ae))) (q (q (w 0x223c23581ff110a 0x170e3d088130b12 0x32245b0899910a5 0x217e02281290a5a) (w 0x73c06980771a15 0x222442f8be090f7 0x1b5406c485f9126 0xd441a48e2d0102)) (q (w 0x3fc444283b507b2 0x170c3e5804510be 0x1e844098be10b12 0x11ae444889308d6) (w 0x55404086cf01b1 0xd442d783491c5a 0x3fc444283b507b2 0x222444990d708d6)))) (q (q (q (w 0x170e6b08cc08b5f 0x22122a2c5450b5d 0x151440986270f22 0x223c1c6906e8a8b) (w 0x2224449881303e2 0xe362a287ef08d6 0x1b6c0e084730c49 0x2fa471683030602)) (q (w 0xed480e8b6907b6 0x223c3098fc68603 0x11ac180888503fa 0xc061c685450fde) (w 0x1a9c18181571625 0xed42d38f5d1b36 0x9f434a86b4871b 0x22243f7879f1e82))) (q (q (w 0xfe412783b50342 0xe3444741a187fe 0x1f2c23581a103f6 0xed41ed8b690602) (w 0x169c57c8f5c8343 0x225a13ec3b51646 0x68413e888f08a2 0x222444983b507b6)) (q (w 0x14a47e341a188d6 0x7fc0fc888f0fde 0xc043e581a1110a 0x9f64fb888e8343) (w 0x204c0f681f50fde 0x11ac18087cb0342 0x2c6c2f38e308343 0x56456743019026))))) (q (q (q (q (w 0x87c78d8d6913da 0x1f2c0f887ef0342 0x204c0ef883503ea 0xd2454a83dc871b) (w 0x287407c80eb071a 0x342c42981d103aa 0x1f2c0f887ef1ac2 0x223c0ef883503ea)) (q (w 0x26c3b2438d9026 0x1f2c0ef8835071a 0x223c0f887ef03ea 0x222a1c6c8130602) (w 0x128c6f284519f9a 0x223c0fa87cb071a 0x222444983ff0602 0x285444543019026))) (q (q (w 0x3c6444c438d8c5a 0xf6c1a48279071a 0xe3444c446b87ba 0xd2461b438d8ca2) (w 0x3a02235c46b0572 0x1fbc0f8888f179e 0x204c444889308d6 0x1fbc7a7888e88d7)) (q (w 0x11ac3e581ed03ea 0xc0440988891126 0x223c7ac87ca8603 0x7640ef81db0fde) (w 0x22244498301106a 0x77c31143019026 0x223c2c981f103ea 0x11ae40983010342)))) (q (q (q (w 0x127c59c90cd0809 0x2c6a239c8931112 0xc0423985458a52 0x184c58d447388d6) (w 0x4cc534459388d6 0x31f421480a110a6 0x12e46838bb515c6 0x224c7b48b011b7a)) (q (w 0x11cc23583011112 0x10a61ed8b0f0b26 0x165c5d384bd1f99 0x164c23583010342) (w 0x12e402345af9116 0x16ba023cae30ae6 0xd9c1b280470802 0x224c1ee8b0f0852))) (q (q (w 0x11ac18081a11112 0x11e159859308e6 0x1f2c0f687650fdd 0x1fba200c813008e) (w 0x11c3e581ed1f3e 0x1b82214c81308d6 0x6d41a881290c82 0x10a44b08ebd1e1e)) (q (w 0x1f2c0f687ef0802 0xc044448893008e 0x1142023c46b1026 0x14a42d58f39097a) (w 0x1fbc0ed87cb036b 0x20d4409846b03b2 0x43346d64047808e 0x22243c08f590a52))))))) (q (q (q (q (q (q (w 0x77441a81ef0fde 0x223c0f987cb0342 0x204c023888503ee 0x445c2d640479126) (w 0x224c71343019672 0x3fc444244019112 0x4340d38e2d10f6 0x35c04183010802)) (q (w 0x11c444889301a6 0x22147788ff08803 0x69c08183d510a6 0x6c602380770362) (w 0x11b444488931c4e 0x3f746e440cd819a 0x224c23680cd1672 0x38b2066c0471112))) (q (q (w 0x2bdc6854429875a 0x61c21488851fe2 0x224c0b2815b12c2 0x2fba0c3c0471112) (w 0x38b44428ff10b86 0x34479e8187021a 0x22244498401019a 0x2844294187808e)) (q (w 0xf7444240a18136 0x32408180a11fe2 0x22240238f3d030e 0xa442940c99126) (w 0x10a603380f10803 0x3340648e3302b6 0x61c02388891126 0x33630981648193)))) (q (q (q (w 0x40c014809d10a5 0x11ae0c38047019a 0x38b444285291fe1 0x20c18081b088e7) (w 0x11c444889301b2 0x58c23980cd0192 0x43408180a108d6 0x3260238187019a)) (q (w 0x38b467e8fb90381 0x2224449835106ae 0x3360ab8153008e 0x3344428e791fe1) (w 0x224c294897b0106 0x3240a980471112 0x93c17f8bb4819b 0x69c7788852830f))) (q (q (w 0x334685815d0206 0x3d5a0d3c04700ee 0x214a0d8c10f0366 0x57403b812d0246) (w 0x224c44480470362 0xd2444281a71fe2 0x33406480470102 0x60c20080d0834f)) (q (w 0xbfc5da83bd049e 0x29d40dc81c101e2 0x222444983ab0b06 0xef20d8c0470342) (w 0x3c9c685430184fe 0x11c1e381b11fe2 0x6c6064814b034e 0x33f40688429036d))))) (q (q (q (q (w 0x11c1a883571c5a 0x61c06c44018296 0xeac6e481b714ea 0x342c4298ff101e2) (w 0x52c02388891126 0x69c20088850362 0x61e014809d0192 0x37247f88e6d1a15)) (q (w 0x22140d8818701a6 0x11c44488930802 0x3fc20c3c1a70192 0x224c0698dc903aa) (w 0x57408781a71112 0x6c602380cd030e 0x37241b0824f01b1 0x6c40508ff10756))) (q (q (w 0x3244448893078e 0x40c0878ac9034e 0x11c066818702ba 0x38b475480d08143) (w 0x69c56480a1110a 0x4aa0d8c0cd030e 0x214c0348067026e 0x33f406c80d10362)) (q (w 0x22141ab83491c5a 0x2b2408781030142 0x3340d3818702ba 0x11c44488930192) (w 0x214c03481368143 0x6dc0878103080a 0x1a602388891126 0x33f4442838d1fe1)))) (q (q (q (w 0x11c034828704f2 0x22140538ff080d3 0x2ed408681b7075a 0xf52034c04700d2) (w 0x3c407c8cfd1f8a 0x19c7f88853110a 0x11402380691982 0x31406380430076)) (q (w 0x224c79e80a1017e 0x2fba034c0471112 0x33f44428ff11982 0x284021803b008e) (w 0x342a05fc1b500d2 0x33040e781491e42 0x1a4050803b008e 0x53c1ec40c5817e))) (q (q (w 0x6d40628ff1110a 0x1422063c0a1017e 0x31c2e940c98aa6 0x33605f8047036e) (w 0x264406a8f411c59 0x1a406680dd1046 0x6d40628ff1110a 0x1144498047182a)) (q (w 0x1a606388890142 0x20c04083490869 0x11c444889300d2 0x6d40628ff1110a) (w 0x38b41ea4069818e 0x31e023810d02aa 0x204065834907a9 0x221406380690382)))))) (q (q (q (q (q (w 0x6d405f80c51fe2 0x56a034c0470142 0x33a446f82511a16 0x20d40f4827c8143) (w 0x11c1ec8cfd0142 0xd22050c0690f96 0x28602380a11882 0x28444281ff04f9)) (q (w 0x274a050c0690f96 0x223c55289c90862 0x224c4428c2b03fe 0x1a43e580471112) (w 0x28e41a440bf8142 0x3ecc25f843102ca 0x2fc034804708a2 0x11a4449888912c2))) (q (q (w 0x38a467440c58142 0x11c7a08a39176a 0x2d7c0578d0a818f 0x10c45df883502ba) (w 0x68444784c303d2 0x25840638469008e 0x355c3e588931112 0x11c4448893018a)) (q (w 0x2be05f80a100d2 0x214a05fc58720f5 0x31666b8cc11422 0x223c0f488351436) (w 0x222405080af017e 0x11c03487cb1126 0x7a47758834818f 0x28405780bf111e)))) (q (q (q (w 0x1f2c4498889008e 0x174c06e40cb80d2 0x32c68581d12056 0x223c0f48835018e) (w 0x224c05080af017e 0x1a43e580471112 0x40c6b988528143 0x11c77580470142)) (q (w 0x223c7d98fcc815f 0x11c057883503d2 0x1f2c44588931112 0x222464540af80d2) (w 0x11c050810f1126 0x224c0cd80bf015e 0x11c050810f1112 0x31441a40bf815e))) (q (q (w 0x2bc05f888f03d2 0x1a43e580a10206 0x14ec4224069808e 0x129425b84508143) (w 0x224c2d385ab154a 0x2be30980471112 0x11c05784c9111d 0x3b0a023c0690fde)) (q (w 0x9b4034caa50b0e 0x22244498068815f 0x184c5688c8c80d3 0x35642d3406980d2) (w 0x31666d8894817f 0x1b1a034c069197d 0x2fa063c7430f6e 0x372065cf6d194a))))) (q (q (q (q (w 0x15947c740cd8af2 0x546e9412b9782 0x5475d8dd2826f 0x30ea0c3c63702ab) (w 0x12d462741a18976 0x1a5420283c110b2 0x28ec30e8221043e 0x10b45a686da834f)) (q (w 0x18741e083b90866 0x3b3a0d8c21f157e 0x2cd45bf800b03e6 0x12dc58a84bd036b) (w 0x16140da840484db 0x216478c8e8a836b 0x9f61d982790772 0x206c25e81f3002d))) (q (q (w 0x2c0088015117a 0x9fc13e895d0ca2 0x187411083b90766 0x23a43188ad284fb) (w 0x2f521a4c22112ba 0xe362c58be117d6 0xe3436d86d30381 0xaf414088590362)) (q (w 0x187435a8221043e 0x8546ad8078871b 0x86410f8acf0266 0x33fc0cc40798442) (w 0x375403c8e8b0102 0x13ac60f8c31082e 0x87c36d8abf09f2 0x105c03c85088333)))) (q (q (q (w 0x395c27488591d16 0x16d40d381990b16 0x1ae48368bed201e 0x1e630e86b5071a) (w 0x395417281291449 0x4400a88dd117a 0xd2451d80790016 0x9b203cc6b704fa)) (q (w 0x26ac2d585a707ee 0x1fda0ccc6d90a76 0x69e45e881b03de 0x14c464d858104d9) (w 0x66636c8199034e 0xaf476f8ddf2161 0x187403c86d910b2 0x3de42fb81a084db))) (q (q (w 0x35cc10a41a18c3a 0xd2667f81bd02f2 0xa04042880f1561 0x88436d868b0692) (w 0x1b640d089a10c3a 0x1ad46038654810b 0xe365f082ab0bee 0x7f45d28085810a)) (q (w 0x9f40c3861d0442 0x1e436c86b704da 0x61c110838c8783 0x1e430e86b704da) (w 0xd241408dde871b 0x37445d2838d040e 0x6844d0861d0782 0x1b6413e826d030e)))))))) (q (q (q (q (q (q (q (w 0x214144434980f2 0x61c0d083491186 0x9f436c822104da 0x21635b80790c3a) (w 0x2140cc85891b45 0x2d1a03cc22100f2 0x61c34586a50556 0x2132042c61d0db6)) (q (w 0x21320c3c475180e 0x11d486881871aba 0x1b6c345808513fe 0x1adc1dc861d0d6a) (w 0x27fc23a90b0810b 0x61c3688b94830f 0x5544b04187810a 0xa0c09b8c1c82ab))) (q (q (w 0x2142c6818702aa 0x2a72042c2210c6e 0x2af436d81371e06 0xfac1f383f511e6) (w 0x87c28881b1157e 0x28ec2da861d0442 0x2f920c3c0850772 0x3b4c5f0419997d6)) (q (w 0x16d40cc81870442 0x75c52441a18c3a 0x3b0439786ed12da 0x2eac2da8e4d066a) (w 0x2f045d58d17022e 0x1e435b85091756 0x13ac0c38a3b0d72 0x1b6c042821f0d2a)))) (q (q (q (w 0x6c630e83b90342 0x13ac0d88bab203d 0x87c0d086db0d2a 0x61c04283b90c3a) (w 0x21635a80851b1a 0x2eec7d58f5b1021 0xe247ad4187903a 0x2324458816d1022)) (q (w 0x3eaa0d0c9131052 0x18c40b38c55139e 0x2e45dd41b1958e 0x2772136c1d30c62) (w 0xaac50a8297044e 0x9b40b3837504b6 0x6840d883890422 0x1e40428a3b0d72))) (q (q (w 0x6c635a82cf0d6e 0x8445dd8b6d0bb5 0x18c484c8227053e 0x35041e68f631022) (w 0x1cdc39986eb0e82 0x2a840d085b50362 0x28ec35c86b5061a 0x6c635b8079010a)) (q (w 0x323c32687151c99 0x5b45b188390556 0x230446788170fe6 0x1ad430e82cf0362) (w 0x6c635b80851476 0x1a8a108c6b91a2e 0x1ddc32689750bc6 0x22ac809859d0556))))) (q (q (q (q (w 0x2294108895f1b2e 0xc3455081b1116e 0x21403c86b70c3a 0x1b6a0d8c6b91476) (w 0x19cc2d88165022a 0x1a8c34f83830a22 0x1d244ba8049079a 0x167c3be87771b86)) (q (w 0x3b7c2478aab0bc6 0x403c5f686510c9a 0x1ad42da80790c3a 0x22dc10c821f06c2) (w 0xc3451d8a891142 0x22ac35b80851b2e 0x8840d888a51356 0x1ae41558d170d72))) (q (q (w 0x2ec43188186822b 0x1e435b830d1c9a 0x45435a8a3b010a 0x59c4e78c54830f) (w 0x21c83e828a8363 0x99479240878b6a 0x35046b78aba8423 0x1cdc11386ed0dd6)) (q (w 0x2b1c14b808f0e72 0x21c1c182791586 0x12840d882110e2a 0x194432681871dbe) (w 0xc3408a82ab201e 0x21403c86b70c3a 0x21e35a86b91476 0x1adc0438a990341)))) (q (q (q (w 0x1ae451d808500f2 0x9e473040878d6a 0xaac01585351cae 0xccc401863313fe) (w 0x23a446481a1127e 0x1e435b82210432 0x434435c8a3b010a 0xc3430e86b5010e)) (q (w 0x1a940aa86da80f3 0x18dc71c863113fe 0x1e418680870442 0xaac30e864d0ca2) (w 0x864131802a80f3 0x21e5d1869e810b 0x39b43a94115866a 0x7dc8648827163e))) (q (q (w 0x231c472895f123e 0x7f466b880082ab 0x5544af891f2192 0x19420aac3c711ca) (w 0x30740c3c61b0942 0x27fc85888e5125a 0x3a520d8c93f0c62 0x211c69080b91a36)) (q (w 0x7de186892d0232 0x42c40fb8ec10d69 0x265c48841f7915e 0x211c136c6b70706) (w 0xd1432285590db6 0x22bc0fb8895185e 0x1de42ce855d0d72 0xf443a087470e52)))))) (q (q (q (q (q (w 0x55431889ff0a22 0x3bf4346829f2162 0x231c0d882ab0562 0x1b6a0fbc93f0db2) (w 0x29344fe426d84da 0x15741708be1123e 0x1ae442388af04da 0x30bc32285f70ab2)) (q (w 0x24b41968333112a 0x18c44ff851111ca 0x1a3414f90b102aa 0x6c415582b11dfa) (w 0x24fc7c486d9118e 0x5540fb8f4a82ab 0x24fc7c4863113fe 0x554297880082ab))) (q (q (w 0x24fc3188f8913fe 0x215c4cf8e7a82ab 0x23c42d886513d6 0x7de88189a08363) (w 0x2c0088e5511b9 0x9f600a900284db 0xa0e1a88357001d 0xa2e4f581e9002d)) (q (w 0x27aa1a4c52d1bb5 0x2d446bd438d825a 0x7dc8498f050773 0x20921e0c3b51e2e) (w 0x28ca1e3c7ff03b2 0x16141e3882d03b2 0x70c3ca8b7b0b02 0x3acc1da8f04878f)))) (q (q (q (w 0xf1e0e183c70b12 0x3664793878510b5 0x3acc5d288c31ba2 0xed478b43f78b12) (w 0x105e7dd89ea8803 0x105a214ce1903aa 0x16242148eaf0dea 0x162c6cc84dd0b1a)) (q (w 0x1f6a20bc4010afe 0x10a648e87ff03f6 0x39ac02f91110491 0x1004214841702f2) (w 0xed42c48d9916d2 0x9262c483c70782 0xf067368d99085d 0x2e941fb828903fa))) (q (q (w 0x9262c482491d66 0x230a1e3c1fd1849 0xf1e5d283c71cbe 0x7b43e78afb1a49) (w 0x231440b87f3166a 0x9241e38585034e 0x1ffc0f7882487ef 0x100457d906e8803)) (q (w 0xf1c2c283f7195e 0x3c5a1fbc249034e 0x1fea1fbc3f70dae 0x10063eb881f03da) (w 0x27ec20bcc071921 0x16140f687db0fa6 0x161420b44298aee 0x92440d88250aee))))) (q (q (q (q (w 0x20b41fb842916fe 0x10a680a8842882f 0x1f643fe81ed1041 0x92420b83f71dca) (w 0xd5c1a888668493 0x6ac6d943f78d86 0xf741d983af1dc2 0x4a40e883f707b2)) (q (w 0x94484f43f78492 0x6ac0ad815f0042 0x6ae803812903a2 0x105e80d81f51fbd) (w 0xf641ee83af0355 0x1f320d5c8590492 0x105a216c81503ea 0x6ac1ab8351141a))) (q (q (w 0x92442c900707ee 0xfde3148ec88357 0x3f82217c529159d 0x28345a882b507ee) (w 0xf6a1fbc24919e6 0x3f7a1fbc3f70dae 0x10d66be901b03e6 0x6d44e483f30f11)) (q (w 0x92421a821d036b 0x8761fb81ab0b02 0x16041fb82230369 0x87612481ab043a) (w 0xfdc10e82210369 0x6d60d585810492 0x15dc1fe8c8505c1 0x6ac0da89f90b0a)))) (q (q (q (w 0xf140ed87da843b 0x27e410e8b7f13f6 0x36820d5c1ab036a 0x23fc25e81b58c5a) (w 0x435c2948f390b56 0x92424f85850b02 0x3e7c2d18ed2843b 0x6ae0d58249043a)) (q (w 0x216a10ec23d14bd 0x7fc42d43f78de6 0x56a1fec01713d6 0xc0c43b403f807e) (w 0xac41558fb1172a 0x10d6854835e8607 0xac4228cf951d99 0xcd41e6446b9c8e))) (q (q (w 0x12961ff869288e7 0x12d633a85e30d3d 0x2dba1dfc3bf1de9 0x215a25bca510c62) (w 0x234225dc18b031e 0x24c225fd0ab15ca 0x311447f44c98c5e 0x350c2354559925a)) (q (w 0x88411185c10992 0xe2110ce4b0b7e 0x4f45ed403988de 0x18ac31685588447) (w 0x17042df8221126a 0x13262948a568443 0x1e522acc3a107b5 0x27aa2c0c22120f6))))))) (q (q (q (q (q (q (w 0x3d473d45899caa 0x29148828a3e8b17 0xf146f1458d9cf6 0x211c31f82210eaa) (w 0x1d441f5819b100e 0x88407a84ff1972 0x2b442c687c48b27 0x32e43a8859309d2)) (q (w 0x36522c6c0f509fe 0x167a2c9cb071906 0x20342b285a393c2 0x194037848f0372) (w 0x162c246848b0876 0x32e43a88503098a 0x3acc42180f509fe 0x13b4097831d0b1a))) (q (q (w 0x162e267884109d2 0x28fc2c6c221169d 0x13fc65c87510b16 0x162e1f5850301ea) (w 0x121e04f8991090d 0x29522d7c0ab0919 0x3e9c14b832d053e 0x82c42d87c30b7f)) (q (w 0x45c04789d1196e 0x32e418e80f507d6 0x162c2d7812f09fe 0x5d43b445af891a) (w 0x1f0c758882c8b83 0x17044b645c39342 0x174e38d8fa48b83 0xc847c484ab189a)))) (q (q (q (w 0x34b4038829d148a 0x16bc1f5848b08c2 0x88407a84ff1972 0x82c2df885a8bcf) (w 0x179c047806b196e 0x3d41f581170b86 0x13fc65c858b063a 0x34b22c5c5af025e)) (q (w 0x3d427f8cb907d6 0x3aca2dfc58b0156 0xc8414e45c38b56 0x1c42df858b013e) (w 0x305a190c5af0b7e 0x13ac27f8f890b26 0x12bc25484d10b6a 0x27c1f5848b1322))) (q (q (w 0xc847d382210b16 0x3d41f584ff1972 0x19403781b88643 0x24342e088aa8953) (w 0x121e11084868b17 0xc822c9c1eb1195 0x42ac45043218a06 0x1d9c60044bf897e)) (q (w 0xa2c3a8458b8b16 0x32dc69b8f888b5f 0x26d426b85b50b7f 0x8841f58503099e) (w 0x16fa2f3c50313a2 0x135c2da85e7089e 0x2aac3d4874a8b7f 0x133c07a83eb0b7e))))) (q (q (q (q (w 0x179c2278cb71a6e 0x16fe11084d70b6a 0x28d22f3c2f50539 0x171c65b90650886) (w 0xfac28184ff05e6 0x13445558a3e8887 0x378428184ff05e6 0x3c92179c22107d6)) (q (w 0x39ec17a8a3f10fe 0xbcc2da8d371a26 0x140c27f80f51bc2 0xbd479242f38b7e) (w 0x188e2da887f0162 0x188c05882f518d9 0x17046f846239a26 0x1c422c5c58b1b2e))) (q (q (w 0xb1460b800f1e16 0x189611085fb0462 0x162c74582b31e49 0x1c403790b50c4a) (w 0x29c404f848d0876 0x4fc439848f0c46 0x131408b8d13005e 0x3d46db82f30642)) (q (w 0x13a427683ff0b6a 0x16fc27f850317aa 0x188e2548e8a8b17 0x16fc28180b10bcd) (w 0x2de43a545e78b16 0x114c2da858b1a6e 0x13fc2818bd507fe 0x162e2df80f50bce)))) (q (q (q (w 0x42dc58145e79486 0x264404f848700ee 0x3e22312c22107d6 0x17047bb4627900e) (w 0x13144e8843b1be2 0x179c26883eb0b1a 0x162c17985bf022e 0x43474142f38a06)) (q (w 0x274417a84a91e4a 0x268480382210162 0x162c26885bf1322 0x1409f83eb0a06) (w 0x88419082f301ea 0x19485b84048bcf 0x27e04f84870896 0x163427f85e70c4d))) (q (q (w 0xfac281858b09a2 0x189422585908bcf 0xf62243c3eb090e 0x163c1da81b70296) (w 0x2684225806500de 0x179c24389d1200e 0x140c2c584d10b7e 0x3d41908005027e)) (q (w 0x264404f42f385e6 0xa451e409f8442 0x110c2df85030e96 0x3d4179858b09a2) (w 0xa4832874a85e7 0xa627f80f507d6 0xa451e8bdf0915 0x884179850307d6)))))) (q (q (q (q (q (w 0x16ac274819a8053 0x4fc11083eb1e6e 0x3d41908029000a 0x1d2a014c4ff05e6) (w 0x4e407a83eb1796 0x140c63384ff0052 0x148c4c740298052 0x324a07ac2210a02)) (q (w 0x402c4a342f38052 0x247c48888af0fba 0x16cc3384321908e 0x121e7a08e828887) (w 0x13fe110806707ba 0xeb41d88b51001d 0x444bd807f036e 0x5340a984ff0442))) (q (q (w 0x53618e8005027e 0x1409f814f221d 0x8845f84153863a 0x140e26e80dc89ff) (w 0x53c0a984ff07b1 0x53e18e8005027e 0x53c0b2807d0505 0x53418e8005027e)) (q (w 0xab4007407d8442 0x4340a583d51642 0xc74002813f00fa 0x2d4409f407d8442) (w 0x1f427f831d000a 0x884243829880fb 0x4fc03e806700da 0x284a03ec005063a)))) (q (q (q (w 0x424c6bb414b8442 0x30746df414d8442 0x15f4281414f8442 0xaec30f415387fe) (w 0x10161108404890f 0x25ea27fc22113f5 0x884565458b8442 0x66e110819a8b1f)) (q (w 0x2baa2c8c22115f5 0x8844c445b38442 0x179e1108b148b7f 0x2c0230fc221131d) (w 0x88400946258442 0x3e110800e8027 0x3072004c2210011 0x88460446278442))) (q (q (w 0x195611089608c7f 0x14d2345c2211829 0x8845f045358442 0x1a561108d108d27) (w 0x2632352c221199d 0x8843e446a78442 0x1b461108d6c8d9f 0x372227ec22109f9)) (q (w 0x8844f746d38442 0x1b5e1108aaa8dab 0x35da379c22118b1 0x88474b47158442) (w 0x1cde1108e8e8e37 0x3b723b3c2211d5d 0x8847b547698442 0x1e461108f3c8f13))))) (q (q (q (q (w 0x41423cfc2211d95 0x88458847a18442 0x1f261108e5c8f8b 0x21aa3e5c2211369) (w 0x88456b47d78442 0x1fbe1108a7a8fb7 0x31a23fdc2211519 0x88450447ff8442)) (q (w 0x204e1108c9e901f 0x3a4a40dc22115c5 0x8846c348258442 0x21161108aa4904f) (w 0x3ee2423c2211bc9 0x88411248538442 0xd661108358844b 0x3cea42fc22120dd))) (q (q (w 0x884740486b8442 0x224e1108e6490f7 0x3eca44ac22121c9 0x88424c48af8442) (w 0x23161108c908933 0x3fea463c22121ad 0x8844c848d98442 0x23fe11090f491bf)) (q (w 0x3a62333c2210ccd 0x8846f749118442 0x24761108c4a922f 0x1712193c221064d) (w 0x8847f445c58442 0x17d611085f4925b 0x278a498c2211941 0x8841d549358442)))) (q (q (q (w 0x24de1108ca88757 0x3a824a3c22117e9 0x884611495f8442 0x25c61108f6e92c3) (w 0x351243bc22110ed 0x884728497b8442 0x26361108dce9313 0x44524c7c2211e6d)) (q (w 0x8847b349918442 0x2696110910a932f 0x14c24d5c2211c3d 0x88484045318442) (w 0x2576110895c935b 0x33a3c0c2210f01 0x88403940cf8442 0x26be1108df680e7))) (q (q (w 0x1c5a137c22104dd 0x88444d47178442 0xd2e110834a9137 0x1faa4acc22112b1) (w 0x88483d47eb8442 0x1d5611087549363 0xaba4dac2211bf1 0x88432142af8442)) (q (w 0x1a1e11086868c87 0x2fa057c221015d 0x88406540bf8442 0x272611090ec8197) (w 0xa0a13ec22104f9 0x88471742838442 0x886110830293a7 0x3b8424386d71719))))))))) (q (q (q (q (q (q (q (q (w 0xffc46e8b0f19d2 0x376438a4303856a 0x28e4243cb0f07ba 0x2ac4181836493b7) (w 0x36ac05c80a71c72 0xf6c7708ac31a76 0xad46ec831d161e 0x38741c9823c8607)) (q (w 0xf721c9c31d0db2 0x6bc181c2b50606 0x351a0d7ce3f1242 0x1c2c83849dd844e) (w 0x2e3476f8b8f0fb2 0xb3c1a1890d14de 0x53441081691572 0x210c18e888f1242))) (q (q (w 0x22ac1968383035e 0x23c69d88670d86 0x9e414b822720ce 0xf7471d8dd91dc2) (w 0x19f415a83db161e 0x50c6e28144835f 0x3d041dc482188b6 0xe4402843b9a126)) (q (w 0x1462b383a318aa 0xf961f183e50cb9 0x121a32ec63111a5 0x11942c54867a126) (w 0x201e40389f50ca2 0x223e5d580292099 0x100e4da81330805 0x23d447885e31acd)))) (q (q (q (w 0x20641d98f9b1b56 0x2c3c433832d0e2a 0x298c0d783db07ba 0x223c2888411146e) (w 0x20621d9c2b507be 0x298c0d7886703be 0x3e44201883b0766 0x38ec32e82b507be)) (q (w 0x2786288888e8767 0x317c4f1c627111d 0xf9454986a293df 0x14442f188f1066a) (w 0x23d44478c4518de 0x19741d988bb0d72 0x235a1f2ca430b6a 0x7ac829808f217a))) (q (q (w 0x162c46d84a108c2 0xf8c1ef83e10a52 0x23c24f8c88f0822 0x19a412389750d46) (w 0xb3c14f82a10e1a 0x381c4dc87d10596 0x217404780ab21fa 0x14442e3863707de)) (q (w 0x27c43fa8333111e 0x22ec32e83e51146 0x342440c42cb8766 0x12bc5a4816702d2) (w 0x1a5427784f3091e 0x13f430f84610916 0x144420888db0596 0x4642e088d7111e))))) (q (q (q (q (w 0x1fd40f183e307c2 0x19741f288a313e2 0x2c32165c3b31176 0x170446b82cb0ffe) (w 0x27c43fa81e30232 0xecc45d83e307c2 0x223c20883e51146 0x89c50242cb8cba)) (q (w 0xa246a387f507cb 0x192408b81290956 0x26d466c829f056e 0xb2c41d8aad0806) (w 0x19741d988bb0822 0x2d447a0814c8513 0xa24473414d856a 0xf8c1f081508513))) (q (q (w 0xb2e4f2858e82a3 0x239a1d9c5e31611 0xa241f7c8e30c5e 0x13f6293888e8513) (w 0x163e05b84130c3d 0x239a2e0c0b70d49 0xa2432ec8eb0c52 0x157424782ca8513)) (q (w 0x1fd631888e68597 0xf861f183e10b45 0xf8e2b186b511e9 0x236c3e881ff07c2) (w 0x22ec1ef85e7108e 0x235c1448887063a 0x235a2d1c48f0686 0x208a1f1c34307c6)))) (q (q (q (w 0x7ac172883b024e 0x22ec2cc83e307c2 0x235c1448887063a 0xac414d41278686) (w 0x223c3fa88d287c3 0x236c4c6881887c7 0x277c3db81510746 0xf2c3a087430e66)) (q (w 0xd2c52f832d053e 0x3044451838b046e 0xc7445d83df1486 0x235c47a8289110e) (w 0x236a0a8c8e70686 0x123c1f181270a3e 0x49e35a81510b46 0xfba0a8c24110f1))) (q (q (w 0x4292093c65d024e 0x23c35342418712 0x19544fa434b822e 0x34dc46943cb911e) (w 0x8dc09385b50c62 0x49e144888707de 0x1c4c1e88f3f0391 0x49c47342898e92)) (q (w 0x223c28f861e824f 0x103420243df8822 0xfbe2da8a4287c7 0x19421f0c23107c1) (w 0x25cc0e345a3908e 0x4e409989e88cab 0x2cac0a587c28273 0x134c082465d9d66)))))) (q (q (q (q (q (w 0x1f4663181c4820b 0x1fcc3e781e11071 0x10643fb47f58f86 0x541364419907a) (w 0xf4455487f08fef 0x3efc3be87491872 0x15842af867e8fff 0x10cc622467f824e)) (q (w 0x4d42714433911e 0x20ee59885909033 0x784494814b0fcd 0x23dc428907303ca) (w 0x20460f7881090bb 0x230c460856316b5 0x228e08b86a6910f 0x2c5a45dc6b512a9))) (q (q (w 0xda2469cb371baa 0x39f478f43698ae2 0xc5c50381c491af 0x238e6408ae091b7) (w 0x305a473c4111739 0x57a475c88f0a5e 0x40c2948c8904aa 0x23c615988ca84ab)) (q (w 0x15c13a86e50f19 0x1b2c072801d08b2 0x7145ec854b034a 0x1c244ef87030f6e) (w 0x49c2b387410e86 0x391c2718f88803b 0x232c4c98aa281cb 0x418435b8954834b)))) (q (q (q (w 0x9d6459882b1096 0x76c49187810fc1 0x20ac425907503be 0x39607880e488b3) (w 0x17cc54f868b18e1 0x270c11b8b6b2106 0x16d400680151722 0x1b9607290ee8be7)) (q (w 0xccc08c81e318ed 0x1a2c3b086268e07 0x3e242198bcb182e 0x16d40068015000e) (w 0x10ce1a180e509b2 0x20142da88eb1f11 0xd0c372843304ea 0xc94196896684eb))) (q (q (w 0x260c11b811701e6 0x5422c8d651f12 0xe2c07281311096 0x232c2a0819f12aa) (w 0x22cc13a8899063a 0x3cc2f98f8881e7 0x39426c82751132 0x1d9a072c6bf0686)) (q (w 0x283c84240f38246 0xd5c1a88fe08263 0x9d60728e46833f 0x37b2192c5391089) (w 0x104468e4433846e 0x3e2413a800d1c8e 0x158c4eb8c288a73 0x17ce1d189488a83))))) (q (q (q (q (w 0x2552372c3331021 0x14222f9c6b50be6 0x1d8609184db0a52 0x391a192c325131d) (w 0x2fa3b3c015015e 0xe2c5514325864a 0x3e223c6c8b31d0e 0xb3c46d4811911e)) (q (w 0x25ce4598e8711eb 0x391a48ec91d2109 0x2e0c48e89939796 0x3400a80070a4e) (w 0x184402e8720923b 0x2b1c19b8375071e 0x22cc4b982cf059a 0x1c2c39a882b1266))) (q (q (w 0x254c35c8fa9038a 0x22c2a6855d123a 0x7143858a31122a 0x212c13a87671f52) (w 0xe0c1ec405d8a72 0x25cc563832d1fce 0xc3434d86b91166 0x3ea40e2870b0e6a)) (q (w 0x14e442582750ece 0xb8420684fe859b 0x254c293891d0a0a 0x5402e84c5059a) (w 0x1c293899280bb 0x2522166c00d002a 0xb347c443378c0e 0xcdc3628c0f12a6)))) (q (q (q (w 0x1744aa85670a96 0x1edc518882b122a 0x1d9c7d481c50e16 0x17629c884b04ea) (w 0x25c44a987b31165 0x231c4aa82b30a7a 0x41d40ed88cb0fc2 0x245400a805d18b6)) (q (w 0x14e442587671056 0x2f2c7c4405d84ea 0x3452b85291c8e 0x14e4425805d002a) (w 0x9d4360405d800e 0x72e02e88990396 0xb3646285850b51 0xcde72388e71f11))) (q (q (w 0x4c21c7c5270b6a 0x142407d85850ff6 0x17444c800d0682 0x3ee1c785a70396) (w 0x17cc45941318ec2 0x1edc51887351486 0xc7444c8e230e16 0x6920e5c805122a)) (q (w 0xd1c7d488991486 0x20140e58e471f12 0x212c3b3882b0262 0x3ee07d82750a72) (w 0xb8c09a8a0f1f11 0xbc420e867e8263 0x1a84351859d1f7e 0x1c3438489750ee6))))))) (q (q (q (q (q (q (w 0x4d60e28b4911b6 0x3ec49185631175 0x111a0d2c275122a 0x162c4cd875d08aa) (w 0x14245aa88050dce 0x45c08c811d00ae 0x24140e281c70a96 0x1dcc23c871313be)) (q (w 0x36c00a859d0efa 0x14e4425891510ea 0x49c13a80fb1246 0x4c426d8899034a) (w 0x374379896e834b 0x20c13a8af319fe 0x14242c581e90fc2 0x201400a84db0246))) (q (q (w 0x212c0ef882b03ca 0x69407d89230a72 0x25ec0cf8b668397 0x1f8441581cb0762) (w 0x7a40ef88cb100a 0x212c0d281eb03ca 0x67e07d89230a72 0x25ac0d2c1230a11)) (q (w 0x136c07d819f0a22 0x28c422b854a833f 0x22c600870b099a 0x145428c8563038a) (w 0x1ad4402895503ca 0x144428481170246 0x212c48a893301b6 0x136c07d89230a72)))) (q (q (q (w 0x3efc45d408b84ea 0x4640e287090ee6 0x14bc0d241cb83ca 0x67c04581cb100a) (w 0x2454098889909b6 0x248c29c884b04ea 0x49c373408b81f6 0x4c609383f081f7)) (q (w 0x285a0cfc1270e9d 0x49c3ab41cb824e 0xd0609386dc84eb 0x3c721c7c1271791) (w 0x49c02743f1824e 0x13360938f48809f 0x15aa28ac1271e5d 0x49c0734519824e))) (q (q (w 0x37e09380de81cf 0x125a28ec1270a39 0x49c0014497824e 0x24e09380928007) (w 0x23ba29cc1270d21 0x49c410453d824e 0x7ac7cc884a824f 0x248c4658fd7201a)) (q (w 0x153605887588a97 0x15ae3538b5509b6 0x1f22c2c1c316f5 0x1614214407d801a) (w 0xb962cc82e48853 0xe9a2f9c31d1515 0x1b642e243a7801a 0x19fe4ac85308b8b))))) (q (q (q (q (w 0x2962348cee91efd 0xc746c945858b0a 0x1b9e18e89008dbb 0x1d3e4478c7b16a9) (w 0x223c2c684e70d29 0x2f5a2c6c0110822 0xb2a34ac9a10fc6 0x269c2ad908902d2)) (q (w 0x279c14f85331c12 0x423484c8fa50ae2 0x1fac42c9097040e 0x122424786d7099e) (w 0xba418e8011159a 0x2c4227858d15de 0x2b847c442cb8d7e 0x1adc165844f0162))) (q (q (w 0xba610c823c8597 0x2b84002806d18d9 0x163616580b1089e 0x81c84c89e71f49) (w 0x1fac2ad855d212e 0x258c36b87a3099e 0x1adc2fd8489091e 0x442c68c6d04ca)) (q (w 0x142278ae10596 0x2b847c4829f0162 0x66a3abc0b1089e 0x258c008881b2072) (w 0x1d7622780b10912 0x1d5c7048e3d0d91 0x1adc63682650eba 0x2b844e880050b1a)))) (q (q (q (w 0x99616580b1089e 0x13b411a8b5d02bd 0x219c1e142cb89ce 0x113e1598f17161e) (w 0x16367048e3d1b05 0x232445886991299 0x1602364c94f112e 0x15d62bc86d50aea)) (q (w 0x72a2c0c7c1154d 0x19dc16887578682 0x24b47e142d1862e 0x34415f82b91102) (w 0x1f9c468803b0106 0x24a404c81e903d6 0x10142a282bf90a2 0x208c47b89e91332))) (q (q (w 0x25ea3aec85d1016 0x1d8608181c119e2 0x1d8406e84690931 0x7ac3f388d10106) (w 0x14a4494809903d2 0x136c5798509080a 0x208c42888f70eba 0x12661a1885d1016)) (q (w 0x1d8406e846312dd 0x7ac3f388d10106 0x14a4494809903d2 0x136c5798509080a) (w 0x202c411885111ee 0x28c3f3475d90ba 0x3aa4294892903d2 0xd0c24c875d13d2)))))) (q (q (q (q (q (w 0x1266428885d1016 0x151642e85451015 0x27a4021897b19fd 0x7ac46882bf01a2) (w 0x1f9c04181e51016 0x264428892903d2 0x1f9c04180d508d2 0x264428892903d2)) (q (w 0x11a615988d0857f 0xf540db81590191 0x27a4081897b19fe 0xafc06c80a50086) (w 0x126447b88df08d2 0x7ac468808307fe 0x1f9c0f2880b0132 0x21442a2892903d2))) (q (q (w 0x103c4f440a59dea 0x23dc08780ef080a 0x9c2d889e88193 0x3246ed815d080a) (w 0x162c04c850d0a12 0x26c204cc8f7014a 0x29447b80990f8a 0x141a04cc85d1016)) (q (w 0x10c42128c8909ba 0x26c42bc88450b06 0x7a441889290b4e 0x162c04c87e703b6) (w 0x1264052885d1016 0x380204cc85111ee 0x1b542d540a5846e 0x257c2d440c98b4e)))) (q (q (q (w 0x17b411088d281df 0x91413582ee82b3 0x8dc15b8a5e848b 0xafe4df8c2c84d7) (w 0x201209ec13d0d49 0x7ac0f189230f22 0x212c4768c5b1c56 0xe1c39042ef9196)) (q (w 0x1cd45638375070a 0x11a616781c70e16 0xf3a24cca0307a1 0x4644b945079eb6) (w 0x16d447545458666 0x15602a87208b07 0x16d47c488eb1c8d 0x13322a2c545100a))) (q (q (w 0x158406f46a58122 0x16742d0841f0032 0x1bfc3bc81450286 0xc5c46d80530e5e) (w 0x14e08c81e5193a 0x168400c8173024d 0x5140e289b90b3a 0x79437f86ed0ef2)) (q (w 0x19645ad40198232 0x4c416a81730ac2 0x1bdc37c87250682 0x6c07084e50202) (w 0x7940a281430842 0xb4407340df85e2 0x5cc00f8561083a 0x7144dc859d0b42))))) (q (q (q (q (w 0x1bec38087090efa 0x1a8c18c82f101be 0x643d6872f0e76 0x146c0f2811900a6) (w 0x1f740fd88008033 0x242419c87f880a7 0x386587871481bf 0x2c3c329825706c9)) (q (w 0xd0437140e787ba 0x39e15a80e68203 0x4c605380b90fa9 0x418c0a1ce37143d) (w 0x5ce09887d5163e 0xad451c8b0f2035 0x18b402987e10462 0x3bb477281730c66))) (q (q (w 0x14e0fd81410b32 0x22f45fb88cd03a5 0xa6423a8b0f1932 0x7f47264173814e) (w 0x2fcc4a041d388ea 0x353a168c24b0462 0x74c16887151472 0x18cc02981fd02e6)) (q (w 0xadc47841738c5a 0x74c0b9882883a7 0x7f40f886310c5a 0xbc50f417380a6) (w 0x2c7c7e982d19962 0x7c40a08817204a 0x418c16841f183fa 0x6b45f442d1963e)))) (q (q (q (w 0xbc84280d1039a 0xacc0538239004a 0xd641b241ad85a2 0x39a41ee8b0f0496) (w 0x29c18e82b3035a 0x310c6c08206835b 0x6b445f8b1f20c6 0x504029817303e2)) (q (w 0x18a4681405383fa 0x29c14d82b303a6 0x273c0bd8d1e82e7 0x3b940fd81310faa) (w 0x16640fe805302e6 0x36646ce41ad8282 0x18b43f082b50536 0x5cc7768ee5035a))) (q (q (w 0x7ec0a0859900a6 0xacc6d7405383fa 0x2fa41188e0e82e7 0x3820d6ca19148e) (w 0x50411c82311cd2 0x378415981ad0156 0x3acc609842902e6 0x7940a0859900a6)) (q (w 0x5ce6cc801680a7 0x287c0bd802f0f05 0x2e458f89cf03aa 0x2c3c763402fa0c6) (w 0x20141f082b51472 0x1fe4319862d1002 0xfcc1f385be82f7 0x5ec0a68e46835b)))))))) (q (q (q (q (q (q (w 0x7367ff886282f7 0x53405680b31436 0xbc0bd8fa303a7 0x18b43ea402f80a6) (w 0x3d045a58bc282f7 0x7962cc8c131472 0x3d048498b512035 0xbc2cc8c1303d2)) (q (w 0x16640178c130772 0xec41d6901a805f 0x18c4098906683d3 0x285440e41318fbe) (w 0x4c40fa88290c62 0x105c15d83db04f2 0x343c7728b4b06a2 0x1f7a098cd7f005e))) (q (q (w 0x7c609887e10c52 0x18b440e80b90ec9 0x4c40f881f51056 0xbe0178d0f1dca) (w 0x418c66b8b1f143d 0x3bac6b981728263 0x14c5d288591342 0x384a0b9c599005e)) (q (w 0x21644d08eeb1ae6 0x26840b981ff0252 0x14c2cc802f174a 0x7c62c9884a82e7) (w 0x20da0fac0a31da9 0x23420fdc8a103d6 0x39520ffc85103d6 0x40c406a8eef00ee)))) (q (q (q (w 0x16644d081f51fde 0xd74347887683eb 0x211c0fa42d1972a 0x7d62cc89a104da) (w 0x2daa16acad311d9 0x18c416a42f187ce 0x17fc72442d58c52 0x83c2f0877f0526)) (q (w 0x4fa105c20b07ce 0xd065128ed30a52 0xd762b1872d1339 0x2a7a105c20b0e95) (w 0x345a174c26905d2 0x3bd21dccec10d7e 0x1ca43d286a10cea 0xce418984110772))) (q (q (w 0x3bd2189c5b50d6e 0x1a842f18675188a 0x16d439487a50d46 0xad44ed836c8773) (w 0x5045248e470312 0x138c104436d8d36 0x28941b682651a6e 0x3e8418981170232)) (q (w 0x82a189c6b70b6a 0xdb623d8da5002a 0xf8639e86271729 0x105e19c811911b5) (w 0xdd211dc23b1a51 0xb3c20fc9a9156e 0x71c047895712a2 0x108638487290e66))))) (q (q (q (q (w 0x2dc4210874107a1 0x23c32a4421917e 0x3c7c46c832d148a 0x10a611b8ceb053e) (w 0x11ca20bc2cf082d 0xdd223dcac7137a 0x1cbc39c89a91db6 0x96c5158d4089cb)) (q (w 0x23c14d8299044e 0x22fc27286ed038e 0x222c167890916e2 0x131c28b87568b27) (w 0x16742cf845700ae 0x1de40e38b9b1eaa 0x115e2b286ed0eda 0xa5c19682270629))) (q (q (w 0xdd41c1825b07ae 0xb3c3978739158e 0x16fe161905e898f 0xaa615482a71341) (w 0x2b221c6c1230719 0x7d232cc12d0076 0x158c62b41f5856e 0x1bde4ee83188dab)) (q (w 0x304c49289bb2029 0x304c67a859900a6 0x40b237cd0150b32 0xf521b3c31d06ce) (w 0x2d9c76383ad0566 0x405460986f906ce 0x3c1237dc0530b32 0x33ec3fc46ff8b32)))) (q (q (q (w 0xf4c763824b15b2 0x14c37d86ff075a 0x304c80a86f906ce 0x250c77243678b32) (w 0x241c01743ad8b32 0x14e0298367075a 0x204c41d4367835e 0x7b440a43ad90be)) (q (w 0x20945a246f98f9a 0x27d42fe46fb8a3e 0x149c49886f30582 0x273431f90c70a4a) (w 0x7b441545fd8956 0x7b441846f38fc2 0x12ac34b46ff8fce 0x1f922fec4750bfa))) (q (q (w 0x3b4a34bc82f03da 0x2392380c3f518d6 0x289408b8633150e 0x2c2c46a8ed30a22) (w 0x252c18e804707ce 0x84c7ca472180a6 0x36646fd8863042e 0x1c968498e6d015e)) (q (w 0x130660189d90981 0x1bcc21b81ed02f5 0x92426086dd056a 0x62439087251136) (w 0x169c2d580531296 0x346c4e7424986ce 0x1cb655684c18172 0x62418e8249111e)))))) (q (q (q (q (w 0x10043d984368493 0x1bfc4e986f301ba 0x1be416685a901ce 0x1c9429386970312) (w 0x14c4a5831d008e 0x1c841248591127a 0x7b441440e786ce 0x12c437986290fbe)) (q (w 0x1c94124859101ce 0x1c841b380531296 0x29fc13c829881cf 0xacc053814b075a) (w 0x1c840738c371e2e 0xa5a073c3670312 0x13a435585050baa 0x3ce4692889309ea))) (q (q (w 0xa1429387171356 0xf0c36e821904f2 0x30dc78b82ff0566 0x36d47ef42498296) (w 0x92417d900903b2 0xbfc07380531296 0xeb40a58c371e2e 0x1a6c6c4836483b3)) (q (w 0x4400a87010416 0x3c5c17f81d90016 0x1f4a0ecc31d186e 0x3dfa124c83d03c2) (w 0xf7412583a12126 0x43ea0f4c1e9055a 0x1f540f483db056a 0x252c12480af03c2)))) (q (q (q (w 0x39c0ec879500a6 0xf6c15a8a1883c3 0x9bc31f41e9815e 0x7a470782ad1432) (w 0x1e5412480af03c2 0x39c029894b03b2 0x332029c053035e 0x2bc066c845180e)) (q (w 0x14a42d385790b56 0x20aa073c5291da6 0x18a456a41d9886e 0xf140ec81db0fc2) (w 0x14a42d381ab1b72 0x5ea0f0c05301ce 0x11640ec8a1903b6 0x169c4fc81e10aea))) (q (w 0x5ee02980e70a52 0x3cc848828310d1 0x2c6c5e88ebd0ed2 0x13dc2748e11078a) (w 0x16ac07389f90bce 0x3ce02985290b4e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,23575307942155871548686342),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,164713282907300581937537245383196120678425),(14,3579439764158967585178246059538173872339894287),(16,87421443186823),(20,14161666199),(21,1035927981665894568),(22,15503646784),(23,106112536551457),(26,136903090692231),(28,8486434621296122732641),(31,6789163011584847675527),(32,7969898747490334834823),(35,12214255649),(39,309515236545769524621889232925),(40,312071160099040055815785258366232608341501503854583825),(41,12953255969),(42,32040223802813787805122575),(44,52174531574135881825911143057186021425),(46,8855450546118566215735),(48,76170849896262235811405857),(49,1941675),(52,123707273224246),(57,1013428673683005554),(58,128105588326569),(60,139104395567159),(62,869281600038428811),(66,1035930730847666349),(67,36574286156377732552261664),(69,1080944732324888602),(70,76473265944722270825103475),(73,963203790936997240536834424849),(76,9297870664363372675105),(79,64080706283441251129893003),(80,1121520014421336178),(82,1121528813870047413),(87,123708951249053),(90,932332544376094855),(95,1013428677307285661),(96,1117006519592108152),(98,15436529718),(99,1445724207648178236),(100,1013430327178813634),(101,1121520016166502557),(102,68010231796103102256922781),(103,614091105863399083881348481192),(110,121510666289266),(111,9150512885651294593079),(112,106114684649640),(114,1080984320984899696),(115,15100780697),(116,544759510679549846363074297994),(119,123709018464398),(121,72846082535912120098357281),(122,977394928861765774),(125,1841990940500246534),(126,7748434236364347834515),(128,247603725516224686323537100806),(130,7859114700806605160595),(132,132503433461929),(136,139100033482918),(137,56826155056903920744022156),(138,36574286156377732552253472),(144,596752388456989396940082192529),(146,8043618173089700061319),(147,25577393817150391245278141298661327990851740188678),(149,981897978934206557),(152,113810125070489),(154,1349350269887736214376938461898709597021224982),(155,1884355),(156,1134994527406342268),(158,113811735560327),(161,7637704235074498707594),(163,626472924402976964624937893966),(165,123708078530705),(166,132504104444057),(167,616557615696794525398805446802),(168,517287690242628605853346771535619414253600),(169,8154411253364453253266),(170,139104932905062),(172,5111783787106089102680146289229939),(185,9664471073),(189,72543851080992518946316321),(195,1139543210769096880),(196,1532063),(204,1085497268072366281),(205,1013426478418354370),(207,1824012830304206920),(208,4422040718791956252649551070421024),(210,118761349914771),(211,878307490923741217),(213,9335065932719696273441),(214,1117024664487215299),(215,15033966688),(216,47524444648866386554464397614224851078),(218,1080980472493310031),(229,1747451636638908488),(230,1080977170065604742),(233,7600927840518129524879),(235,69823804727221513154469943),(236,16107405340),(242,72844901786648922114760737),(248,8855301933377975492641),(250,596751179088254241167310069793),(251,1008905832937685025),(253,7084387480703087362081),(255,9298023791147810037793),(256,1324114368224616454),(258,203417369329699),(259,15436611648),(260,873790146729820294),(261,94018043199622),(262,873796743799586950),(263,124804368777350),(264,113811266052235),(265,873791246241448070),(266,873793445264703622),(267,873797843311214726),(270,596756619844864437940158529670),(272,1121528813870317745),(273,102266863411315),(274,98967590600846),(277,194620672491619),(281,1040455771018895529),(282,959382729375531144),(285,127005875413142),(286,1035927981128999046),(287,6491138615640113003696900110884896),(288,11584848044704326213661),(290,282280554205729115229970063378),(291,277330306866150144393750085666),(297,7969831209989672452211),(298,8301796027828255506579),(300,74962256302719863272710292),(304,170159794802573447013674270624883251871770),(306,14698537099),(308,102266125508746),(309,8892371089403619500177),(310,8265019652512937033761),(313,63140865388219903370051416335550390344),(314,1837523629186318408),(315,1013429223371161624),(317,75264524642109966758838415),(318,918820645915222152),(324,130872344585080843985477654),(325,67705232996282978609143839),(330,1121499123834839191),(340,1008903634921177121),(343,98967925956747),(351,309504657079788835163043348512),(354,102815948218507),(357,64383085321282157165019270),(360,75264524642104469603319961),(361,2312442299146564760276648040136722),(362,15101091947),(363,8265006121920630620221),(364,101167352160403),(365,1121528810648805490),(367,136351992373368),(368,139103657795805),(369,100617327632498),(370,83569393803297),(371,819754100241612915),(372,69520097636385747455000710),(373,752188559281275026),(375,1080969474289303585),(376,127008761209015),(377,118761148981399),(378,981898531509198990),(384,9298023808194401697969),(385,8892339555959890501728),(388,13825359962),(393,571994493959457799185333936153),(398,1581239),(399,131956428562528),(400,41875347376096720800587234044216475670),(401,106115221528721),(402,1013423728632242329),(403,9187514500330670375112),(404,8597025012095827361942),(411,136355549823193),(416,8301913135162797998214),(417,1794162),(419,1040445325658185842),(420,905307647808536721),(421,127007484731407),(425,1121528814004347056),(428,1121502422503915692),(430,309514329630138465305336471566),(431,75264192533143952200892568),(433,1116998273120780440),(436,309521584070576445756839034909),(438,824256599820648586),(440,94905288935630121780789279),(446,67706930258886040453578785),(454,1008890439305085024),(455,33853944816845430664527916),(457,75264524470945690712072326),(460,113811735601266),(461,1139540462861721661),(465,940939013525403961419945697309),(467,842272646657892496),(469,1121520015293784209),(473,1693488165703065656),(476,94003280674448610041724984),(477,8486484172436829192351),(479,1135020366264770651),(480,1008893738242678880),(482,1013431425616298014),(483,1008911880117485601),(485,1040453023850643650),(495,127008694198414),(496,9187577559523089989808),(497,1040448075846967490),(498,50475051293364720217825302),(503,1859771),(504,15053106169082507141192),(507,58034195383254618657792033),(510,67706930105748257946779681),(513,1040445325188522118),(514,116561924391106),(517,1121523315976560841),(523,299616248301339463385859964953),(524,878307491057958945),(527,6369444181292312450041462837887002),(528,2765572829193303776791659249654702477062430746),(529,127243279833567804797796360),(532,38385231359616187611793473766879911962),(534,6862891436133170233377),(535,123709152288921),(537,1040432129908039794),(538,5132066196709777698117437411999896),(542,2028466290842674116885172300431366),(543,16980508838),(544,711654510145839137),(545,1099004767009914994),(547,12175328513094859710474),(551,1135013221453103249),(552,113261778665640),(553,119860459298954),(555,321026965525019457111936381779941646952060755439140870),(559,15033311328),(560,113813212414094),(564,1282437145255753758576046882964208399417458698),(565,113261778706604),(567,113811937222791),(568,8265069192108837552161),(569,11806461178467179749408),(572,29319845736435318991872026),(573,299616248522722925113529073690),(579,106115355771052),(585,12987052816778052313120),(587,14315123814493300858897),(588,1400655221998616608),(590,986388934379659398),(591,123708548259985),(594,1135043461982560371),(595,1040434330541932691),(596,990903528989032587),(602,13873000950870357991480),(603,1135020366264541245),(605,8080511661237051899962),(607,1135012671697158205),(608,8486434621296055935110),(611,129362183934674533876162586),(612,1013429216861216791),(613,1522266157712302098),(614,14351814606019314769930),(616,14295916658),(618,117112149532786),(619,14698569842),(621,14161174642),(622,981901281160478835),(625,1040451924338589843),(626,1059729870828753391250112397338),(632,1135043461982658740),(637,4888575735318684794046332956573725),(638,136904701649103),(639,1139534415615557826),(641,8154442781860782784658),(643,284745856294081232413839851546),(645,127008761004201),(650,14351832620417824284678),(652,15052993577442286829597),(654,36271464338120168576712728),(664,1121528813467697346),(665,11812429963),(666,1121515617918664857),(667,136904298848457),(668,64470093344386203849759068954793607185),(670,14315123814493904920648),(672,309514329630138468605683499040),(674,4868318102952823195203302232162335),(677,8855446067262782308385),(678,8855369480777396961392),(679,995415928669298886),(680,1687655),(681,121510196109427),(684,106115422879901),(693,72544072504967399526514800),(695,15975290212992829071374),(704,76171218835662160486801564),(705,1080990918054715507),(706,4543799551110257259754182165364767),(708,67706930159792552986853409),(709,119310703411353),(710,76171218862681559227793547),(711,119311240388743),(712,123709622419650),(713,337594339501135724611794648915897372368922),(714,120411019985010),(717,37783396492999085485949016),(721,8892393609601316421777),(727,67705675727151245697269793),(728,14295441555),(729,8523269559349046206610),(730,1859699),(735,1085494517749325969),(736,13892763783),(737,7969930294128740073505),(738,9335174030109292724418),(740,16644882552),(743,74961739721824905826025586),(744,1049465722005274738),(745,1117019166458962054),(750,8892398124748231852202),(751,136904701427881),(754,69521278336081311319507059),(755,1085491219483205826),(757,13282160193960348811304),(760,1117015867454496920),(761,106115355795602),(762,9187491979033998590146),(764,1013426478417846350),(765,1035941726299537547),(766,132506252337345),(767,13893132430),(768,1117020816129196200),(769,7600923335263932129311),(772,517276387849255355810583870719605722005521),(773,11806461178465904492561),(774,7708172341677700124820318760296474),(777,14564114486),(779,2535585955985303143781221217329166),(780,72846303964405995347959950),(783,977397681265098894),(784,1121528813870227649),(785,554663636010172039685301428257),(786,1121520016837673154),(787,136903761952962),(794,1751961834812653646),(796,36574175444400737622622240),(797,37781108803955435071840278),(798,74960559017599351705911430),(799,132506252443842),(800,68010047157495888950247560),(801,4462655062553778140784560132276376),(803,8892267506062165672078),(810,19647110820264355939172366),(811,864778000343646241),(812,972877035583185031),(813,132502560841867),(814,7158201478599380836385),(816,13651153631026661179442),(818,1008911880251326497),(819,837770148085891244),(820,1121528813869990002),(821,2880342351894699334834249099640858),(822,123709621993496),(823,7637825843261164798098),(824,1099002567986659442),(827,13872496542212319518776),(828,7969952822571901829256),(830,16107962464),(831,1121528813467484317),(832,9298280541962477576307),(833,9335174030106943537182),(834,136905641074802),(835,68010158004614958299717784),(836,134704470073458),(837,995415927595483293),(840,102266393952391),(841,1139532215182966941),(842,8892195421527541555231),(844,96718677800160054364004384),(850,117570065252510226595323919),(851,127007485771918),(854,1121499123901980838),(858,2072690),(861,9298276038363923882136),(862,68009715170147407175557153),(864,138553096355955),(868,792357796619728951528634794016),(870,132503433453707),(871,98968060395688),(872,106114953126023),(873,1013426478418247825),(874,114852565094406982325723196),(875,1085484072456282306),(876,139104932995265),(878,76171477090079192420417688),(879,1715937986266988600),(880,10671571097),(881,14315123789751604543522),(882,11806208973589176360985),(883,76171514199764312350212280),(884,15089887040847405711394),(885,3449143),(886,3514655),(887,3547451),(888,8265123235304366096417),(890,14094033031),(891,93700311349829279406284822),(893,557138609062188076599390437516),(894,3449113),(896,15101091960),(897,37783174906860529969782809),(898,3514653),(899,3547421),(900,3383583),(904,136905573728409),(905,3547423),(906,98967859069096),(908,3187043),(909,842273747646120104),(910,10671571083),(911,3186983),(913,123709756735645),(915,136905372598441),(916,3383607),(917,8892398123648451821734),(918,1035941726232428703),(920,3547447),(921,3383611),(922,3416379),(923,869298644482130088),(926,1121528813870227632),(927,80273610948709),(932,3547457),(933,126453636219014),(934,8744747577974642131084),(935,8523377660582100615283),(936,711649014735487006),(937,1035908187906162790),(938,1085481323140235403),(940,1080944184179867760),(941,3187019),(943,3481935),(945,3187027),(946,10671562894),(948,995414278596526215),(949,3039579),(952,702641815480746012),(956,3514721),(957,1116972981198831736),(959,80273610948714),(960,1013430325701976209),(962,10671497351),(964,9187491980133443059869),(965,127008761307319),(966,4868318102953192130084776423186457),(967,127005874872384),(968,1013416579323601041),(969,136355079839911),(971,3383667),(972,3416435),(973,9298280541963484414123),(975,98967590625448),(976,1040450825162973326),(977,9298244507116600918155),(980,114363102060679),(981,29319808829436374502596625),(984,76171477306276165937881288),(985,37783396492986988307603485),(987,3416445),(988,1687747),(990,1035949424625729650),(993,711652313672458273),(995,354088633525081903613127950367),(996,8892371098751817441474),(997,8892285520462017511618),(1000,18136064199188913963876374),(1003,76473450457220447221702850),(1005,76473708761179823164465352),(1012,9187514500330804592840),(1014,684627416971264024),(1015,8301976199303892484210),(1018,864778000075456545),(1019,1008913531800895521),(1023,30908242676918713102727459530913218592),(1027,72846303964405996555993241),(1031,869293695404458123),(1032,16107897039),(1036,1040451924338860179),(1037,1013431426891710658),(1041,117108257243250),(1043,1139534414676066498),(1046,15100739608),(1049,127005942538291),(1055,4543769830269976613703121300045838),(1058,1013431425616593053),(1059,1085484072456175761),(1062,69521278381151396480745587),(1065,4482892896340643333590559902236808),(1067,837749804301860922),(1068,1008911880117420065),(1069,864771402066083904),(1071,1139534415279964305),(1073,927821796849270862),(1074,981864992377716826),(1075,106115355771037),(1077,1013428676434567313),(1079,1040451374650351820),(1081,981899081869263046),(1083,9187564043223227007144),(1084,7708108006276379231926934898696224),(1085,1013430876666085521),(1087,1085494518957596849),(1091,4543799551108154024646519560601626),(1095,15503917263),(1096,127558852821161),(1097,8486515705333084176584),(1098,851283145722757277),(1101,8302030243599738224754),(1105,127007485706263),(1111,1085491218274820249),(1114,130872713745144500380434487),(1122,123709018439874),(1123,1139534413803233425),(1131,6863017558367844589683),(1132,98967926169768),(1133,16926990841650492131721238),(1135,954878033860771985),(1136,106114684657821),(1137,8523377660585321808010),(1141,8855477611153214087283),(1146,284744042757759830836367278102),(1151,8892344074954895663298),(1159,1008919579114848289),(1160,98967590600871),(1163,8892172917275649982630),(1174,869296444452053127),(1176,8892375600152152965314),(1178,9187564042676491493576),(1179,132503232209073),(1181,7084387480707046834209),(1182,123708951339167),(1187,8892371096552592654450),(1189,10201333784),(1198,139104395993282),(1200,623997044324473765766668763251),(1202,309512515282083774287235506198),(1203,19647258430245742634549270),(1204,9150621011629736509529),(1206,10551947470165694996502),(1208,106115422879897),(1210,3449209),(1211,3088705),(1212,596758433233301089616807788576),(1214,36574286124867380446691360),(1215,36574286124865180886564896),(1216,8486484160886587252763),(1217,571983612040409045366091284506),(1218,3088695),(1219,2892091),(1220,9150670557824788332686),(1221,118761216139399),(1222,1013424278791012509),(1223,1013430876330541209),(1224,1085491219952844953),(1226,10671513742),(1227,1121528813467689154),(1228,13490135175),(1230,10551947470165694996494),(1231,86441775180659589822799886),(1232,1008911880251637793),(1233,932354533937168400),(1234,1085491219952926914),(1236,11437526296992653131814),(1238,1085491220019953817),(1239,8523409193479026483315),(1241,14027399318),(1242,127007485845654),(1243,981898528287678579),(1244,10551974489564368805902),(1248,309514328670813196232205615135),(1249,127558852821175),(1250,136904768422041),(1251,19647258394216945615552526),(1252,8892344074404334502082),(1253,7674777866107433869448),(1254,132506252411087),(1255,13892837530),(1257,1013431426891849922),(1258,13023964301730452537376),(1261,1085473625552060573),(1263,3383643),(1264,15503843417),(1265,1121523314701467842),(1267,29319845686888028321480733),(1268,1134987379708313724),(1269,1008886590141939808),(1270,9298028310144627409052),(1271,1121528813870244034),(1273,1121528813870129336),(1274,127007553347786),(1275,15101296793),(1276,878288799226003489),(1278,29319845722916825407553568),(1279,1139547611097399374),(1280,309521584070535900715876286496),(1283,2547999),(1285,12953551021),(1286,16980123821),(1287,127005875388566),(1290,113811266027679),(1292,131955221053470),(1293,87421711753363),(1294,102815008759955),(1295,932332543839125638),(1296,824241204979908742),(1298,1597590),(1299,113810125045910),(1300,132504104698040),(1302,14698143891),(1303,12482895930),(1304,3416411),(1306,69823288434587174737920102),(1309,139104395731117),(1310,981898531508961418),(1311,16107421726),(1312,96723216019022085041291296),(1313,1532018),(1314,127005875323022),(1316,13825720350),(1317,1134992872366907451),(1321,15503745190),(1322,19647110820264355939139598),(1323,1013393482733314071),(1325,102816149545099),(1326,113812004274315),(1327,1085481871889268902),(1328,118761551487123),(1330,9150670557827942449320),(1331,1966183),(1332,1121520016770121873),(1333,132505715417264),(1334,72543814295617704243101838),(1335,1135030266030686301),(1337,1040445877024596103),(1339,14497112214),(1340,37783211921949166198521888),(1342,65289669010057027776749704),(1343,9298010295746184970396),(1348,9150449853955188408377),(1351,309521584070553912365539541018),(1352,9298275992726473170974),(1354,55617118538808251510825103),(1355,55616786497414924738887814),(1356,1116998267818156087),(1357,8265127720761850642528),(1358,571996609764109550677930729494),(1359,102265722617994),(1360,1116998272919207993),(1361,2398346975798534291481),(1366,13892837511),(1367,770066411365351035276938838048),(1369,6862873374452841963543),(1370,309521583664748077784295014425),(1373,9150449851754554531870),(1374,1116999922856960055),(1376,19647258430258388293386262),(1378,66497856869814173953056908),(1379,11585073225236054728730),(1382,1085491219147604110),(1383,118761349963929),(1384,1085491220020134095),(1385,132506252238926),(1388,10201194520),(1389,8855446081008154804368),(1390,13960339651),(1391,123708951306390),(1392,127007486197902),(1395,14094229639),(1396,6936818031167041331340),(1398,114363102478495),(1399,132505044336841),(1400,14496882823),(1402,123709353934998),(1406,3914940843157395123115444261830678),(1407,8043730777923791315082),(1410,1121523865262686420),(1413,13893132447),(1414,1085491219147604166),(1415,12953493680),(1419,9298280537014675341427),(1420,58034195383254618657267743),(1421,15101264077),(1422,100617260679225),(1423,13892837523),(1424,12953518253),(1425,15101296841),(1426,136905573990569),(1427,1292586425544015904),(1428,3579078226246335963158),(1429,864778000343957537),(1430,27808651491856696322809878),(1431,309504657042854804172140847118),(1433,16926990841650492131688462),(1437,132505110650929),(1438,113647919311233919278841905),(1439,1020135437826175646525613670425),(1440,104579278329466295849443359),(1441,1135039612819579088),(1444,29319698112917294823981078),(1445,132504104542361),(1446,132506722214096),(1448,12953395353),(1449,130304208887976),(1450,127007687565462),(1451,12765709902292852490266),(1452,114363102093451),(1458,1085494518957400233),(1459,106115221495953),(1461,127008761233591),(1463,9298086840439994327101),(1465,4612122915974116999197),(1466,14497235079),(1472,1035948324644380819),(1473,136904298954960),(1474,123709823778905),(1475,14094090329),(1476,240188176272882659873069162527),(1477,8043618172539877081231),(1478,15034073184),(1479,126035128862779262621941786),(1480,8523413677836462268531),(1481,127008761307271),(1482,1121530463808970968),(1483,7969930272687390818439),(1484,869298093518168209),(1485,12765561280205473407007),(1487,16106995791),(1488,1121530461929537689),(1492,1585381974309797920),(1494,37783211921946417352228890),(1495,8043712753078981705863),(1497,596758433233301074223644999712),(1498,819754099772031030),(1499,1950076232918024206),(1500,981886983818403975),(1501,7600923335263932358715),(1502,9187564043226246914162),(1504,14631419994),(1506,14497136663),(1507,873795096142897298),(1510,710650428004830577800832614425),(1513,12766119758996068589594),(1515,864778000343892001),(1521,1040451375187173491),(1523,132506655146185),(1532,132504104689789),(1533,127008761258150),(1535,127008089751687),(1536,29319845686869884500394006),(1542,6863013045421294633075),(1547,9150666051479267827827),(1548,136901546647641),(1549,75264524556531677361733805),(1551,1117027409843110003),(1555,1121523865061171353),(1556,11806479192865622130720),(1558,11806479192865622065184),(1561,837770698042974323),(1562,119856365101171),(1566,5050916748228279694518374927654944),(1567,86441553675610017862246425),(1570,127558852821199),(1571,11584893080700599877643),(1572,1121515068766748853),(1576,11585253399457786454071),(1577,74962293182698311858643142),(1578,981871590654828571),(1579,14020088512500852293692),(1581,8855148809891133005857),(1582,1135039612819472587),(1584,118757927313522),(1586,126035128903319903525101618),(1587,113812742332555),(1590,1035927981263011974),(1591,1121528813870399695),(1593,66499000698578620929720463),(1594,7379494858986439647366),(1595,309519768837001462063827255318),(1596,1040455772629557383),(1597,981904029939548275),(1599,127007485812883),(1603,1121523315305160857),(1604,972863841443668104),(1606,16107618358),(1607,132502762283147),(1611,986375739837390954),(1619,1121528811319795827),(1621,66497856833785376934101137),(1622,136904768463029),(1623,702645114417717281),(1625,111611974123661),(1629,864778549764112448),(1631,13825916982),(1633,123708346933398),(1634,4612122915974116933661),(1635,1116992773347090489),(1636,10671562897),(1637,65894168840374084862853258),(1640,7785363769252576936051),(1642,1135028616763654330),(1643,113810125037703),(1644,114363102445727),(1647,8892204447968384860294),(1648,76171514199764863649734771),(1649,127007687565335),(1650,123709823770769),(1651,13872514559911175979096),(1652,106114684625049),(1654,2535600813381616239697596120277017),(1655,132502762373262),(1656,106114214731921),(1657,139101174407321),(1658,106114483200145),(1660,1121515067424546930),(1664,1049465169229701254),(1666,8043708259925788049435),(1673,118760544723082),(1674,972892981723054215),(1675,13825949754),(1676,873796744135131270),(1677,8486340043503045820550),(1679,102265722724494),(1681,44131105699797613446176793),(1683,1121528813870080169),(1684,127005942538390),(1685,8080619775119255486618),(1686,873778601589293190),(1687,114363102314635),(1688,16711950544),(1689,12550660243),(1690,5866749245605387747352),(1691,127008761307302),(1692,120407194738827),(1694,108864201736338),(1695,623988277804297955955510034580),(1696,11437499272096421175334),(1699,127558852665510),(1701,127008760782983),(1702,1135041810433212531),(1703,1966159),(1704,100615985447057),(1705,1135039611141693582),(1706,1121528813870399654),(1712,87421443252359),(1713,7600896314770914394139),(1717,1121523863517569138),(1720,4543737650481146651058823999266847),(1721,10671562887),(1722,120407194804371),(1724,56826413423925238221193367),(1725,810742502202261534),(1727,16174817464),(1729,1135039612819210412),(1730,873797844183695503),(1733,100616455315603),(1735,864778000343941153),(1736,8264857502583775559738),(1740,10671595667),(1747,9187519004479986278547),(1748,65289816381322892860866696),(1749,132506721984685),(1752,102815478538382),(1753,6789199049178161004692),(1756,1135028616763613340),(1759,7969939295830436675730),(1760,127005405470855),(1763,1044962120163614886),(1765,950359589014364275),(1766,864775251229229120),(1772,12483764393),(1773,7969898747490334834833),(1774,1135039612752502985),(1775,1121528814205984944),(1776,15436333086),(1779,86446239720617418101612566),(1780,5866771760855215292522),(1781,9335174027362191507637),(1784,16107913306),(1785,123708951314577),(1786,103915661402278),(1789,1302663),(1790,39881302521181481522378353767756202124),(1791,8080547694432385982598),(1793,8302021236950171861131),(1794,14496981139),(1796,11812520075),(1797,12416524427),(1798,941344690761965702),(1799,7121294485151041167390),(1803,15637749902),(1805,981898531710288010),(1806,1135044011469701289),(1808,594279228978066643760893263987),(1809,10551947467966604615705),(1810,896308694488260742),(1821,16174817467),(1822,128106460790951),(1824,130304611582118),(1827,1966286),(1830,13825998912),(1831,933474495296642634549762899982),(1833,1932097572362125344),(1835,1085489020795371696),(1836,16712016078),(1837,127006479212608),(1841,9150666051479267647654),(1845,87421711663243),(1846,10671595659),(1847,87421711728779),(1848,136905372786883),(1849,1121530463808970936),(1851,12886204480),(1852,10671538321),(1853,113809252540446),(1854,828762948898177171),(1861,1008911880251736097),(1862,9150634513636217192607),(1864,16107372568),(1874,16107700288),(1875,132502292406414),(1876,14496686215),(1878,85222285762590),(1881,1008911880251703329),(1883,127005942538418),(1884,8080547705428643233947),(1885,136904701403248),(1888,11437499272096421175318),(1890,87421308977176),(1891,810742502202212376),(1892,98967590600810),(1896,554663635604325655665584472097),(1897,1769667),(1899,648580475862655057),(1900,69520392784293677667336326),(1903,1085497266461343889),(1904,1008905284121591904),(1909,87421711753355),(1910,1008911879848984609),(1913,139104396050625),(1914,16913121404),(1915,15436283928),(1917,12282224782),(1918,1035926881885814886),(1919,10551803352778528759833),(1924,873792346222944394),(1927,114910240563337),(1928,7969934784534295027859),(1931,12953550993),(1932,132502560956561),(1933,106115489964177),(1935,6863017558368784269427),(1937,10671571089),(1939,87421711687819),(1941,986402681496264843),(1942,113260167520284),(1944,1121530462734917785),(1946,9187564032779745771693),(1948,123709555335313),(1960,9150593972440189042721),(1961,1049465169229775018),(1967,1013423729169129617),(1968,15975290227836303171598),(1969,96723215973969593341706272),(1970,14020088509750865256508),(1976,34758831188952601950732314),(1977,4125806661722910743014263376384913609589063714),(1978,1085495068646301872),(1979,16107651130),(1982,8892267487368790024334),(1983,102266393952422),(1986,864770300876505137),(1988,1966310),(1990,113811265994887),(1993,1135039612752101545),(1996,102815008792729),(1997,1121528813870096557),(1999,15101198489),(2000,15503999111),(2001,13825671192),(2002,15436873824),(2003,7158165463545855164550),(2005,8043708243427744768027),(2006,873801143523885190),(2007,206716307021912),(2008,1121528813870317752),(2010,76167713706561583562072155),(2014,8117490716677812420753),(2015,12987070831177367224352),(2016,8080633257327412322444),(2021,72846082639478968474411041),(2026,6973711525362110013470),(2031,810742502202245148),(2033,1135039612819316912),(2034,1135026959979126877),(2035,9150666030035837517881),(2037,828748653367812232),(2041,9335174030110903509197),(2042,8043618171440365453455),(2044,16643981391),(2046,10551803340134145040398),(2048,3579078221848289452046),(2050,131956428505167),(2051,1008893188419747873),(2059,9150512885652569923662),(2060,871584748658467005220858331168),(2061,810742502202146832),(2063,16644685944),(2064,869293696008462448),(2067,9298140911124588765262),(2068,569514684466392648590369620102),(2069,120407194837142),(2073,1085481873164558512),(2074,8892371094902654230704),(2080,16643981425),(2083,8892371089404491858087),(2089,1040451924406165709),(2090,1135039612752240809),(2091,8744738590020196720838),(2093,7158178974346951868550),(2097,113810125070475),(2099,12953428110),(2100,1896081970556502072),(2101,132505111371949),(2113,9150666051479267631272),(2115,127005942538416),(2118,16913318012),(2119,126458871267424),(2123,15436562490),(2124,15436316700),(2125,15436824666),(2129,106115221528733),(2131,132506654687401),(2132,9335174030110903435433),(2135,977390532828741798),(2136,1884366),(2138,8117274542246028517515),(2142,27506087995559712257204238),(2143,309512515282083774287235506190),(2147,1085491219214647472),(2148,8486367051903113371681),(2153,8892253978219175354504),(2157,12765583798203610259485),(2161,1085473625686319257),(2164,995409880751382726),(2165,136347495153691),(2174,2398324455051618361358),(2175,67706967156870089911959585),(2179,8080538682834816122944),(2180,127005875159091),(2183,106115221495945),(2185,120407194837145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc2fe81ab19a9 0x39c4fc85ab11fe 0x14c29485a702f6 0x1ef452185f281e7) (w 0x1fbc0cd888f0246 0x14a42d585a71136 0x39c4fc80f302f7 0xacc52d40e780a6)) (q (w 0x1e0466a8dc70412 0x2c6c3b48f391126 0x13d479882590b62 0x12f42d386d309ee) (w 0x3b4c24f85290b56 0x39c03985a70356 0x1e42039c0530a52 0x14a407380731da6))) (q (q (w 0x33c4029407380a6 0xed41d8844e81cf 0x3ce159855907b6 0x3f7c6bd81df1dc1) (w 0x36a433c85088357 0x2e6478d81aa83b7 0x786079807300a6 0x18a44258edf1491)) (q (w 0xf4c0d582870882 0x210c0f0805306ae 0xc8c0f4c0f300e6 0x9245b38d7a8493) (w 0x39c0d541e983d2 0x2482073c07301e6 0x77c79641ab8882 0x7a476f81ab171a)))) (q (q (q (w 0x3cc03982870572 0x762073c1e101ce 0x39c0f480f303be 0x2c3c03980e70cfa) (w 0x1cc87f80e78566 0x3d444740f380a6 0xa2c41e40f58d4e 0x6ae0058011002a)) (q (w 0x4b4496803f0011 0x48c03e85ae807f 0x1cc073900700a6 0xd5c6b88e0e80fb) (w 0xf520efd0070762 0x7861ab815b04a2 0x1020f4c357221d 0x1432020c52d025a))) (q (q (w 0x122124c52d0856 0x39c029824903d2 0x77c1ed404980fa 0x3cc03e804902b6) (w 0x77e029807301ce 0x401c15d81e51dc1 0x77c1548ee083cb 0x1f4024815b06ae)) (q (w 0xbc03980f300a6 0x3cc368404981ce 0xfc1d883db0092 0x14c80380f30092) (w 0x79201fc07301ce 0x3c2d740498582 0x124674807d8012 0x401c029803f0206))))) (q (q (q (q (w 0x2384079807301ce 0x39c80380f30092 0x2c8403e404980e6 0x401c079803f0206) (w 0x2d44029807301ce 0x39c017407d80a6 0x247c44788fa81cf 0x39c491862b0c5a)) (q (w 0x1cc029807d02ae 0x36ca01fc049007e 0x3ac0098ce906ae 0x1ce05c81d28093) (w 0x12403986b70339 0x19c0948189141a 0xfc67986e10eca 0x6a454b407380a6))) (q (q (w 0xbc4f5407d87b2 0x1b843b280670092 0x4a45128cc902f6 0x126029803f1ae6) (w 0x175c1538df507b5 0x14bc27885cf0886 0x3dc63089ed0a1e 0x8546998a1b09b6)) (q (w 0x1d940338d730092 0x4a451280730dc2 0x31d2024c053007e 0x57c0ad852d0042) (w 0x1d9458783d9060a 0xd4410d803f0252 0x126024802180a6 0x286c07583c303c1)))) (q (q (q (w 0x4a410c82131a66 0x39e370876500ce 0x3ae370837b0785 0x3ac03e81a91529) (w 0x9fc3b28a2501ce 0x1b8409483d907ba 0x3dc42168d9080fb 0x9e46648297044e)) (q (w 0xcb40b3838307a6 0x1f41ab80131a66 0xc7402380490042 0x286c37080f9085e) (w 0x282c01f807300a6 0x8403e83570026 0x39e029803f00e6 0x27aa075c1890339))) (q (q (w 0x2a3c2ae857113ee 0x64425d82cf0722 0x3ae0b3877101d6 0x10bc05788af1c41) (w 0x4a48158a250296 0x15243b5866081e7 0x166c810802e82af 0x55c26285090a22)) (q (w 0xb3c07989eb0ac6 0x40ac7cc886510ae 0x27a40b383db01d6 0x8403e835b0ef6) (w 0xc7402380730092 0x1b843b2806701ce 0xbe029803f0252 0x27ac28886df1ec9)))))) (q (q (q (q (q (w 0x3ae094842f0a12 0x13741fd8e790595 0x19c094886501d6 0x5f453f40eb8cea) (w 0xbc1c180eb0322 0x39c4f4877b042a 0x1f4196835b144a 0x1b843b280670252)) (q (w 0x1240398053007e 0x155c37a40218042 0x8461a87650dc2 0x14c01f87650092) (w 0x35c23680d08043 0x1f3c0f68816805f 0x103c53e403f995e 0x20c04084050012))) (q (q (w 0x3aa406940498016 0x16b44cc884480a7 0x2c0108b971342 0xf402940739bf6) (w 0x3acc3fa85ad108a 0x37ec005802100e6 0x37ec01085c2807b 0x21140d9804080a7)) (q (w 0x122020c00b0b5a 0x19640b1815d021e 0x4b402089a10076 0x37ec010803d00a6) (w 0x4b401d81da807b 0x8401e8b2b17ae 0x247a01ecdfb000e 0x7ec4554041a192)))) (q (q (q (w 0xec05180d28093 0x3a2c005858b0106 0xf429480211342 0x52c3fa403d9bf6) (w 0x3acc039cb2b00a7 0x37ec0058021007a 0x14a442285a6807b 0x843fa89a117ae)) (q (w 0xf42188dfb0016 0x3acc57a86d280fb 0x9c011807d0076 0xf46fd800b0042) (w 0x2c01080728047 0x93c46c40279bf6 0x345201dc29b053a 0x169c2bc88450a06))) (q (q (w 0x2c003810f0336 0x14a4096815d007a 0x14a40ed8023004e 0x8c0038027025a) (w 0x137452180e8804f 0x1c0028ed10aae 0x2413f846d16ea 0xbc32c8163049e)) (q (w 0x43c7548999080a 0x3acc011812d02ba 0x268401e800b1d16 0x54c6fd80270042) (w 0x1c4cc8b75080a 0x4b40ae810f11be 0x26847458eb30046 0x2c0108dfb004e))))) (q (q (q (q (w 0x18b41774009807a 0x237c017c4710047 0x26840048523108e 0x37ec01e80271d66) (w 0x156a004c0210016 0xbba013c4d90302 0xa1c2d1803d8c52 0x6f40868301077a)) (q (w 0x61433290b51f82 0x9c136858900ee 0x26847458eb30012 0x10e203ec6c30042) (w 0x248c2f7840d108e 0x3acc022862d211e 0x28e01084711342 0x28c31681f503e1))) (q (q (w 0x8423889a104da 0x1a2c2be858b0af6 0x1f41328eb304da 0x8474580090b12) (w 0x1a2c2c58dda8147 0x5406bc1230206 0x3acc03e857d0146 0x1f601089a11d16)) (q (w 0x3409186b70131 0x24a204cc0211d66 0x1f435b80a383fe 0xabc068407d8042) (w 0x4340878405008a 0x1dc311806b089a 0x26405185890afe 0x26847458eb30012)))) (q (q (q (w 0x26603e83e90042 0x42d40de810d0601 0x344212854f00ee 0x162c202804501a6) (w 0x1dc035844d1f82 0x844d08e8b1d66 0x35a035c6c307d2 0xbe469f40d18afa)) (q (w 0x136407e80d10376 0x2403585890206 0x844d08e8b1d66 0x1622035c6c307d2) (w 0x26403581850302 0x240108e8b00fa 0x1f6294872280d7 0x216c3a881e3105a))) (q (q (w 0x1aa04cc0090042 0x264008805300fa 0x1e02029c06b0042 0x845958bd70022) (w 0x1f458c875080fb 0x1ac004802100a6 0x2cac29481a480a7 0x1fd203ec4d90042)) (q (w 0x15e40a585a70a52 0x1ac029801500fa 0x1a1c2d340538042 0x1ae2bc855b07d2) (w 0x26943698caf1d49 0x169c58d85ab0ae6 0x216a03ec021034e 0x274c43d8e03195e))))))) (q (q (q (q (q (q (w 0x2403e851f0b22 0x4a403581a7145a 0x20b2035c02103a2 0x441c3b881ef085e) (w 0x84035818f02fa 0x732035ca2d0012 0x18fc0f9901b1ebe 0x1dc410b82150426)) (q (w 0x5f42a98555220e 0x28b40048021031e 0x1f603584d707d6 0x1dc40f78ec503a1) (w 0x32ba04cca2d0012 0x26604c86e11a72 0x20b40f68d390f9d 0x26440b885b0dc2))) (q (q (w 0x26651680090042 0x15e459186431319 0x133c03e80990dc2 0x40aa035c06b07d6) (w 0x27ac42d81fd1d8a 0x1ac51680090042 0x34e4776407d80a6 0x1ac010807d2226)) (q (w 0xfdc4f5407d80a6 0x216409481cf0136 0x24010807d078e 0x1f6029806b145a) (w 0x63c0be83f71535 0x14c516806b00fa 0x2162029c0090042 0x841e381291cf2)))) (q (q (q (w 0x32ea03ec3c100d7 0x39e4010812905ca 0x1f60358f2700fa 0x12a04cc32d0629) (w 0x12e06980d504a2 0x840048d9907f9 0x1f40108eed1dd6 0x3342d3406b80d6)) (q (w 0x2fe2c8807d817e 0x289421781f91a69 0xfac00888bd0fa6 0x1012066c0090042) (w 0x4a421789b309d2 0xfe01f882c81a3 0x169c01080bf01a2 0x1bea068c0cd0b22))) (q (q (w 0x1fe294817900fe 0x19b403f8d2310b5 0x161c6cc85ad0a52 0xfa03fc0090042) (w 0x19c57f403f8042 0x4a4217876503a2 0x1fc462403f807e 0x190203fc0cd007e)) (q (w 0x14a437087651e1e 0x84c0fc882d1d8a 0x8442d8017042e 0x34e6cc80cd0012) (w 0x35e370863f1bf9 0x17c06b858701a1 0x34c0bc90631cd6 0x14c01f80cd00fe))))) (q (q (q (q (w 0x85c1b0403f80d6 0x134c0af80431aa2 0x1b4c56784ed046a 0x29dc53480090042) (w 0x14a42d581290a52 0x82c78c81cc80bf 0x39e4004813300ff 0x1644233804a819b)) (q (w 0x16ac1f480090a4a 0x17c06680a91ebe 0x7bc4358fde8153 0x216c10b82150426) (w 0x29c4ca80090042 0x17e2053c82d1da6 0x12e4053851f036a 0x17c05484bd0966))) (q (q (w 0x169a02fc03f00d6 0x8473b80611126 0x164442f84b9008e 0x440068d510966) (w 0x186035803f00be 0x14942c8807b0095 0x440048f9f0b56 0x12b4030404b8136)) (q (w 0x1ac01f805f0096 0x12e0a58b2a807f 0x180a02fc0110295 0x18662d8a190c5a) (w 0x8402f806b9276 0x1aa02fc4bd007e 0x1ae25e803f0042 0x16441d58a610c79)))) (q (q (q (w 0x12cc00480210da6 0x10642948ed280f7 0xd0203dc02100f6 0x1ec004814b002a) (w 0x17e01f805f00d6 0x383202ec05d0eb1 0x240918c8904aa 0x79c42d406b8a52)) (q (w 0x1f200bc751002e 0x5c008852900a6 0x1fd45eb800900d6 0x243c010803f00be) (w 0x243a02fc03f0042 0x18ac0f8407b8042 0x1f6010888f0082 0x134404dc6850885))) (q (q (w 0x10403e831e814f 0x128c257858b111e 0x8475989a10fee 0xc9203ec05f007e) (w 0x2f5c03580170022 0x17c03e84ad0fea 0x17e01f80090042 0x211403ec2f315bd)) (q (w 0x2f5c29485ad1da6 0x2a601087f51342 0x211449d81dd03b1 0x16b44e6807d078a) (w 0x1f601f805f0042 0x2ac3298e170c01 0x2a431582ef056e 0xfc03e804100be)))))) (q (q (q (q (q (w 0x9f42c440cd8042 0x3341fc80451396 0x24010807d1d16 0x2b7401f805f0152) (w 0xadc01e404580be 0x20c05580d50cca 0x1fdc2968523080a 0x14a4745805f0152)) (q (w 0xf601f8021008a 0x12a022c62f0cc9 0x2a401e8eb30832 0xf602f803f0042) (w 0x3acc025c41900e5 0x2a601f802100fb 0x2a6054805f1f3d 0x2a423886330081))) (q (q (w 0xf601e803f0042 0x4340a482af01b1 0x3e47de40a980ee 0x40c2d88509080a) (w 0x11402040cd8246 0x17c01e80211a62 0xfc03d403d807e 0x211420284630796)) (q (w 0x10601e85b1002a 0x6e42948c7f121d 0x10140208083019a 0x5401f80210692) (w 0x40c01e85b10246 0x330c7128c888083 0x1044d0852904aa 0x48c01f80090042)))) (q (q (q (w 0xfc01081231b1e 0x11602f85aa8083 0x1ee76989612009 0x96c023809d1489) (w 0x19d45478bad059e 0x7ac0ba807b1ea2 0x1042c486f11342 0xe2c2ae84710012)) (q (w 0x2f8c34980a30092 0x3b4c029888f01ba 0xfc0228e8b007a 0xf44478a490042) (w 0x223c0108e4d007e 0x1140174047807a 0xfc01e888f0042 0x19445c5874c805f))) (q (q (w 0x352024c2bd1efa 0x1ee0dc8b8b056e 0x1ec08685bf001d 0x1dc02f802f0092) (w 0x3a2c00480410b12 0x8401f80451342 0xbe01e8053008e 0x10c06c824f02c5)) (q (w 0x10404e8588808b 0xbc29489a10012 0x243a020c021007e 0x14b43fb8041146a) (w 0x8401785290a46 0xbe01e85c7007e 0xf619f802d1541 0x8401f802f00f9))))) (q (q (q (q (w 0x4341d281b6805f 0x2ba41628588807f 0xbc00480810752 0x844d08e8b1d66) (w 0x11e16190d28083 0x11c2a586290cc9 0x10c3fb858b008f 0x26847598041001e)) (q (w 0x1260108e8b005e 0x3c7598043008d 0x8474589a10082 0x382c0b24047805e) (w 0x14e4d08eb30086 0x11202fc409013d 0x43c20284250152 0x3c024804700a6))) (q (q (w 0x60c01f89a10082 0x1fdc0178eb31d16 0x4846a740458042 0x101402f8471008a) (w 0x1240238053021e 0xfc00787f71342 0x847598e8b0306 0x214a022c041005e)) (q (w 0x4c0218feb049e 0x48c081803f0372 0x24022858902fe 0x26847458eb3005e) (w 0xfe02080210fee 0x101400982dd0209 0x48c0818ddb0086 0x16242c5827d02fe)))) (q (q (q (w 0x10401f80770106 0x3acc74589a10fee 0xfe01780090042 0x3b4c2d886d30b55) (w 0x21ac58c40418a52 0x8476980410ea2 0x10601f85290012 0x2f5c00b806b0b55)) (q (w 0x2401085290082 0xfc010804b007e 0xfc0a080728013 0x5e01080090022) (w 0xfc00b8f9f1059 0x12f401188be8083 0x8401f8041095a 0x10635f80be8047))) (q (q (w 0x2f5c29485ab1636 0xfc00b882d0046 0x8401780090022 0x197419286bc802f) (w 0x24008803f0042 0x3f2c0304023802e 0x8400b865d0a52 0x8c01f80090022)) (q (w 0x14a42d58b1b0082 0xfc01780210cba 0x62400b80090022 0x2fc4624009805e) (w 0x1fc3c28a1e802f 0x863c28d991e4e 0x1453984151995 0x14cc08f819c8047)))))))) (q (q (q (q (q (q (q (w 0x3c8c1598e7912e2 0x286c6f4402f992e 0x3d2017c02f1ac2 0x240c7c48b1f1cf6) (w 0xfe4a481c30c5a 0x225c67980791d91 0x1dfa020cb4b063a 0x22d2021ccd704ca)) (q (w 0x1df4414832d0722 0x16840a68d7f056a 0x10c48184950686 0x1f7c18e88970012) (w 0x2b44074043805e 0x35fc09283510efe 0xdac0218b4b029a 0x5b430483728087))) (q (q (w 0x1edc0a688290722 0x1df43ba87070dde 0x35d44898fe51f7e 0x1f7c00486370086) (w 0xfc020894f005e 0x2e401481d4805f 0x42c466b84c08053 0x19c07c877e807f)) (q (w 0x4a456786e117fe 0xbc01f85110eca 0x1b82017c36b063a 0x35cc50e877f031a) (w 0x3e22017c02f1162 0xd6c72c888f1afe 0x253a01fc52f184e 0x244a020c6b917f2)))) (q (q (q (w 0x47408d86b708ae 0x10e2638afd129e 0x22c41678169009e 0xad40a688290082) (w 0x24bc4388f89008b 0x212418e88970012 0x11e01f894d005e 0x11c44780451c8d)) (q (w 0x225c004892f10e2 0x25340178849063a 0xda40214045807e 0xad40a6882902d2) (w 0x225c004892f10e2 0x25340178849063a 0x10e0228511007e 0x2524475862d1205))) (q (q (w 0x10445840458b6a 0x10e02380450086 0x1604015806314c9 0xc7415a8a43029a) (w 0x10c35a8043007e 0xd72022c93f14ce 0x23c055894f1dae 0x252472380f50d6a)) (q (w 0x10c01788490012 0xad481a4047808a 0x23a4447858b0942 0x5340954045808a) (w 0x11c022890308f2 0x241a1891302ea 0x22c4021802f1092 0x1422017c0431486))))) (q (q (q (q (w 0x2a7a021c4d90266 0x1160028af11d52 0x2c143bf82651cb1 0x360a023cdbf099e) (w 0x396415a815919ea 0x191a024ce472162 0x9c15a848308fe 0x1024447868b1f12)) (q (w 0x11c26c85050092 0x21c4424804f1052 0x1adc4a788e9125e 0x225c1a188b1059e) (w 0x253435f8045063a 0x166401788030a36 0x63c38e40278a22 0x9c021877f008f))) (q (q (w 0x9e28886bf008a 0xad46708ed90b19 0x143431689490db2 0x240c4748dbf0b2a) (w 0x14023813f04ca 0x10e017800d063a 0x382435d83131a01 0xc7415a86b70686)) (q (w 0x200c44b8b9f000a 0x9944818027005e 0x10c023c31d129a 0x188476c87a28087) (w 0x18b44a486d9056a 0x1418e88e90c4e 0x10c1328903001a 0x9ec14c4005808e)))) (q (q (q (w 0x3e22021c2b50f36 0x31fc6954047856a 0x1dfc829844909b2 0x240c7c48b9313c6) (w 0x1447489490c5a 0x1412024c3430b6a 0x11426782e90902 0x193432886a90dae)) (q (w 0x31bc373802b00c6 0x16d435f86b7063a 0x1161a18ca7056a 0xad472c8dab1b05) (w 0x23a435b8049008a 0x1adc35d4005800a 0xbc49f862b1292 0x26e44244045800a))) (q (q (w 0x191c746808f0093 0x1c4c3bc85a1091e 0x178c35187af0f5a 0x18ac4a490b1008a) (w 0xce4004893f008e 0x225c0178803129a 0xc4c0138005063a 0x144a680270686)) (q (w 0xc7444b802f1006 0x9e2f18ab4800b 0x28a42e38257019d 0x18d415a86d90ca6) (w 0x1f7c24d84971292 0x3f942af83b51e2e 0x1448988e9125e 0x122022c48f1206)))))) (q (q (q (q (q (w 0xc7444b808f0172 0x3e22024c02f1006 0x104422980472066 0x1c4c024848b0912) (w 0x34bc022859d0efa 0x1418e8009091e 0xed451440459206 0xe4c11e86bb0496)) (q (w 0xbd420984111c7a 0xc7415a829b0532 0x13cc2548a3c8097 0x1044570861f09de) (w 0x1240258f89111e 0x1142d0877d0e26 0x240c002802f0012 0x131c35a86ba808b))) (q (q (w 0x31b414d83931a02 0x10ec57080471f12 0x624458816d21b6 0x388c02488491bf6) (w 0x1dcc3bc871313be 0x20a42b2859d0efa 0x225c0048903008a 0x244c0178803063a)) (q (w 0x178c6764045800a 0x19a44a786bb129a 0x16743bc84c70d6a 0x225c414812b02da) (w 0x244c0178803063a 0x42c402088b1056a 0x114316894908ea 0x10443380050012)))) (q (q (q (w 0x1143168949056a 0x19345a9802a808b 0x1b041a9866919f2 0xad436c8e1d0082) (w 0x391c020c94d063a 0x144401788030a36 0x1044088005008a 0x200c02285110a36)) (q (w 0x1dfa002c005005e 0x142428684d90826 0x6c093402f84ca 0x51418c85a10b3a) (w 0x1c2437e86eb0ee6 0x6e28d83390e1a 0x1d043d28b3d1481 0x10634d80050012))) (q (q (w 0x350412185cb0bd5 0x67c3c386b91162 0x19d420e845b129e 0x1a8435186770b42) (w 0x1d1c39489750ef2 0x18e449787410e8a 0x11600288c90012 0x11e14f82271c81)) (q (w 0x1ca43bc8ba90081 0x442020c0090e5e 0x10414f8d41044e 0x232400486391292) (w 0x12610f830d000a 0x12602486b91161 0x13e7f286bf0d91 0xc340228a410092))))) (q (q (q (q (w 0x12600280090d36 0x1147648079009d 0x2431c89490d36 0x12418680051192) (w 0x14004804e8093 0xa7c329824d0222 0x2434d830d1482 0x22c2027c219000a)) (q (w 0x1b6c35c80471a82 0x25fc3398675129e 0x104024804f091e 0x290431c89490aba) (w 0x11cc1c1869b061a 0x144648009008a 0xb8456885508083 0x331448640458b8e))) (q (q (w 0x11e40f88c11236 0x3efa024c38b1401 0x25d47d7404f93aa 0x25b40ba870d026a) (w 0x178c834870c80a7 0x186002892080bf 0x420a02cc3c900b1 0x26146a0406b9722)) (q (w 0x212039c5e30d46 0xec69440778556 0x2554314894e80f7 0x8dc11d807a80fb) (w 0x1444097825280f7 0x256c1c58ac680ff 0x260a041c8cf113a 0xe6c34f4085822e)))) (q (q (q (w 0x198c0979108813b 0x11f428d85431006 0x1e6424a87ab012a 0x8ac387875f0e16) (w 0x1dcc24981cb0e32 0x24bc2af896d0e12 0x171c0ba84790ac2 0x9e407440958c62)) (q (w 0x30c14b8e090222 0x8dc13582b71d4e 0x45c6688b86813f 0x27c3ef87ab012a) (w 0x11e4203855d0256 0x16d45c6901f0bc2 0x5d411b84750386 0x20ca04ac6311162))) (q (q (w 0x1cd44b28371065a 0x11e204fc96d0e16 0x254051cb8d1fca 0x18c423a88b102ea) (w 0x131404b90bc812b 0x10f429e8509099a 0x46c08e85110a2e 0x157c46d8041022e)) (q (w 0x32fc23c82cf066a 0x11d45c68871125e 0x3fe472681750c62 0x25604a8a2f08ea) (w 0x25204bc38b08f5 0x2744b340958012 0x3c7c73e808c813b 0x272046c2371d6e))))))) (q (q (q (q (q (q (w 0x1b6a04ec2890f5e 0x260c11d8383183e 0x234196809d022e 0x2fec39585e309fe) (w 0x294c2da901f1386 0x21404f408d846e 0x1b02042c1750716 0x1e3c4588175011a)) (q (w 0x27604a863108ea 0x105c0d088af1005 0x407c4748cbf1532 0x28bc0ba863108ea) (w 0x2560048095013a 0x1ad468b80851de9 0x25435a409d805a 0x18c423a80a2813f))) (q (q (w 0x28bc0ba809f0147 0x744578828813f 0xe2c4b290bf14ae 0x5d435a8ef50d92) (w 0x21c44748cbf1532 0x27404f8e4d1a2e 0x25431884750c6e 0x7623a8bc10012)) (q (w 0x242a04ac34b12d9 0x229c484888b0d32 0x1fc80b409d917e 0x10a4097823a80ff) (w 0x123c5e686510ff2 0x229c0e1883f133a 0x25b45e687f8813f 0x262408b812f0c92)))) (q (q (q (w 0x1fc04f808f00f6 0x8dc47d8909114e 0x16d411b89c30e56 0x740e18d05117e) (w 0x22fc4538d05011a 0x1e2a046c01d0386 0x236046809f8b6a 0xdd412f823f0201)) (q (w 0x1c2439a86eb0e82 0x267432a870b0e1a 0x2a646d811d0236 0x164c14f82b70841) (w 0x740e188a71a0a 0x12842c587f0817f 0x144454e90350232 0x2294447841110fe))) (q (q (w 0x2a24061c883116e 0x3362da808d017e 0x2d242c581191011 0x346288892711e6) (w 0x1ff43f98e5309c9 0x2d22069c5110b16 0x34c51288dd022e 0x12ac25080d1082e)) (q (w 0x184c81a82cf091e 0x16d4447887f0a22 0x23405f80cd02ea 0x21423d888a811b) (w 0x3414484890b0716 0x2fe0e188bf114e 0x33600e808d013e 0x2fc54485b50185))))) (q (q (q (q (w 0x30e066801d011a 0x1ce437680951339 0x26a2041c1750106 0x1eba04ac3350772) (w 0x3d434e808f1ec2 0x25446887f30cea 0x34dc62282270bc6 0x184c2da82cf082e)) (q (w 0x5d4041888f0a22 0x23405f80cd0186 0x82469b408d803a 0x2fe8748872812b) (w 0x242a061c08d0d69 0x23ea042c8bf010a 0x2e3c40e9027115e 0x277c3db89030746))) (q (q (w 0x1d043a187f90e66 0x214445809d1546 0x229c682890b0716 0x740e188d5117e) (w 0xbd452240858186 0x11bc5b5820f0162 0x21404ec411068e 0xfb417840cd811a)) (q (w 0x1f2c232864e81a3 0x162c14f85e30dae 0x1fc41e886a30a46 0x1ddc00c874912ea) (w 0x14447df8b730efa 0x2eca069c855115a 0x12ac4e48b0d08ca 0x220c54480d31156)))) (q (q (q (w 0x144445088b71172 0xe347da8b9a81a7 0x1c2c5aa8a310246 0x2dc85e899d098a) (w 0x17c4225843b011e 0x223c43789f50916 0x259449440d58822 0x2a845aa81171692)) (q (w 0x128436b858b09a2 0x223c28880d5091e 0xa7c32a40d782ea 0x14a481a808f1542) (w 0x223c06b84ab07be 0x338c60040d782ea 0x3542b184c5091e 0x223c28888c3110e))) (q (q (w 0x30fa06ac8d102ea 0x252c5508c5d00be 0x16642558529161a 0x35c44288cf01aa) (w 0x10444a3851101a6 0x214061808d111e 0x14445d9405f819a 0x2c344398ad108ca)) (q (w 0x1f1a046c4ab017e 0x17fc44488f7157a 0x33402f88bd114a 0x1a7202fc0c3010a) (w 0xa7c2f18c2d12ee 0x21633a86510c96 0x25d46168b3b0d39 0x1b1c3df87bb0e92)))))) (q (q (q (q (q (w 0x19d41c580850c2a 0x23e404f809c810b 0x1ca05fc05f003a 0x34dc6228511044e) (w 0x23e42da8073911e 0x230448c8335003a 0x17c45480bf111a 0xa4432740c38d6a)) (q (w 0x21bc4fa848b08ca 0x178c2d08d47091e 0x144404686a3121a 0x25d43bc888f0822) (w 0x246c34c87450e8e 0x2fc44683350186 0x23e445488c11232 0x76004801d00be))) (q (q (w 0x226202fc5b500d5 0x391a035c01d0a8a 0x747bb40bf803a 0x3364f086388187) (w 0x7402f40d38fb2 0x22aa035c06b00bf 0x278445b8a890c72 0x2674352896c81ab)) (q (w 0x1b8c7b9879d0e26 0xd2c32a40d7859e 0xe1406b833111b6 0x171c1528507070e) (w 0x1aa06bc2cf02ea 0x184c44740d9a082 0x25b2074c33501cf 0x1d0404787091146)))) (q (q (q (w 0x34c15283d10caa 0x34e06a817501d2 0x23d2074c0f5198d 0x223c3538613022e) (w 0x36406980ab01d2 0x2fc03580d502ea 0xcd406640d380be 0x246448a890d111a)) (q (w 0x17c05f801d01a6 0x24e431480d681a7 0x35644e88b710fa 0x2a8406bca5711b5) (w 0x1b0c06a87e5118e 0x22740418175059e 0x3232041c8f3116e 0x20e04180d5866a))) (q (q (w 0x184c29482cf01ad 0x30c0ba8083111e 0x17c05f801d00d6 0x2400e8df101a6) (w 0x27402fc01d1d4a 0x3409f406b817e 0x8c35380f511c6 0x2dc2b540238156)) (q (w 0x8c0298a6d022e 0x70c44784110a22 0x3f9c44c892312a6 0x1ac05f805f003a) (w 0x18e422f40538186 0x4104447851101aa 0x1ac05f801d00a6 0x20e05b854c80a7))))) (q (q (q (q (w 0x17c00e808b07be 0x14c0618175017e 0x18a40118f8480bf 0xf7c06a808f0caa) (w 0x41040ba81c30822 0x74061805300be 0x746f8806b017e 0x76004801d1d4a)) (q (w 0x14e248856d0b3d 0x1bb402fc4cd0125 0x16419787390dc6 0xfc2035c2a30542) (w 0x47428b85b901f6 0x29e40b8816f0406 0x270463b8a01022a 0xe2c33a80bf812e))) (q (q (w 0x34e28b85188187 0xe3a06ac6b70039 0x14c249856904e2 0x1de46168c570d8e) (w 0x1e9c3d687490f6e 0x14e33a838b0f5e 0xcfc694812f1005 0x18c4029869f065a)) (q (w 0x19d42da89c30bc6 0x3adc1648c6480a7 0x12434e832d0f4e 0x19d4029890300fe) (w 0x1adc2f18ef50716 0x407c2da89c3046e 0x12672386371a2e 0xcd435b80c31de9)))) (q (q (q (w 0x345c0248cbf059e 0x2400e901f171a 0x206410440499c9a 0x14e63c82651a6e) (w 0xcd4039407f81a2 0x34644786130187 0x1fa06bc8d71f4d 0x31dc4ad40d98b6a)) (q (w 0x45c09186b71542 0x34dc7d0820909c6 0x22dc44e88f304ca 0x7402480d90b6a) (w 0x162c5598a9c81d3 0x414c452888f0822 0x19d44bf848f01d7 0x220c54486b71172))) (q (q (w 0x3642da88ab13c2 0x344074801d0092 0x12406c85b501d2 0x3943ac40d9803a) (w 0x2406c40e58c52 0x22f42da805281b3 0x138c6e68aa080a7 0x2214467826500e6)) (q (w 0x14c074cb9310b6 0x7402482650b6a 0x72024c0d91142 0x179a024c0490686) (w 0x16947698509099e 0x21a029c529025e 0x19d4029882d007a 0x3bd42f1881b0716))))))))) (q (q (q (q (q (q (q (q (w 0x1adc4e18a5317f6 0x391c80f8d17046e 0x39342da8049003a 0xf6004801d0686) (w 0xf42da807f0039 0x206a01ec01d0686 0x742bb8ddd0f72 0x319441440538092)) (q (w 0x11ec33a874302d2 0x32fc77a82cf08e6 0x35425f901f1a2e 0x31dc77a407f807a) (w 0x2a8452b86b71a2e 0x7403f8069115e 0x25a03fc03d0092 0x222447b855b02ce))) (q (q (w 0xfa445286b711e6 0x74029807f07d6 0x741a18e47007a 0x2a2407540539c9a) (w 0x144425585b5116e 0x377440d8ad10c26 0x11d4569801d01aa 0x1fe01e804900a6)) (q (w 0x14a45508a571581 0x184c03f82cf097e 0x3546ee881b15a2 0x14c23a8ad3003a) (w 0x202a043c03d0092 0x31dc394895b167e 0x22bc5508a57062e 0x184c03f82cf010e)))) (q (q (q (w 0x377440d8ad10a22 0x12400e84ab15a6 0xf406a805308ea 0x3f9c19a90408093) (w 0x16d40248c1680ff 0x12600e834300a6 0x14c13285b501d1 0xf402488a1003a)) (q (w 0x1fd200ec01d0686 0x7201ec32519ca 0x126858801d8012 0x1722029c01d212d) (w 0x7401c8087803a 0x747d280c50092 0x1bb414f84e4812f 0xcd4047899d0caa))) (q (q (w 0xa8c32a40d582ea 0x9d426686e90122 0x158402085170a7a 0x123c2578b890fbe) (w 0x101426f80d50912 0xcd446d8aef0fb6 0x11ec1c38385059e 0x5d44748871125e)) (q (w 0xdd411480548083 0x15639487331352 0x194037810f037d 0x1f6c3498453080a) (w 0x1943aa8e1a80cb 0x200c02080d500cb 0xe0c20b82cf11d2 0x1d12020c17508f6))))) (q (q (q (q (w 0xdc30585e90846 0x133429e86e30a2e 0x101c5c489a30122 0x1224246848f095e) (w 0x2a40478065011e 0x2004495886d11ca 0x236c20b80410c5e 0xe141c182cf066a)) (q (w 0x11ec1c49099070e 0x11a201bd09b02ea 0x1c2c1518735188e 0x5d4167899d0caa) (w 0x133430586e28083 0x10402a80570e82 0x35424484af0fbe 0xb3c4978871127e))) (q (q (w 0x11ec1c38385066a 0x182a020c43b02ea 0x1ccc37180030e82 0x21b41ba84cd0152) (w 0x18bc30884451256 0x47408d80370082 0x11ec46d8385070e 0x21c19a909b02ea)) (q (w 0xb3c0248475003a 0x747d28053012e 0x1ccc20f40038d6e 0xc7c440378e52) (w 0x14445e94003803a 0x74001908c8083 0x15601c90b08007 0x3141678335017d)))) (q (q (q (w 0xe2c043867500aa 0x3e9400e90970006 0x2b4c3eb4003803a 0x42c4170847515a2) (w 0x748468003003a 0xf3202bc01d1f12 0x212032c615018e 0x3ff484c4085970a)) (q (w 0x33c2458579011e 0xa7c52f80750f26 0x1efc3a48713185a 0x2142ae8b4318ae) (w 0xe2c85884ab15ba 0xc00e8087212e 0x747c480570d86 0x167420d82728007))) (q (q (w 0xc10340578b3e 0x38c1224003803a 0xdc41b98c29185a 0x1c2c38487350e82) (w 0x71a03ac1750716 0x1ec456640858dda 0x25e21d8df2810f 0x21e2558d53010d)) (q (w 0x2a62de85bb0d8d 0x7484680030d69 0x277c08b8040817f 0xcd43a08965009e) (w 0x158c02a80c50d32 0x172484d8fa502ea 0x10602980bf003a 0xdcc05482d31859)))))) (q (q (q (q (q (w 0x1cd43db874106e2 0xcf419a833b01b6 0x42fc3a5870b0e12 0x23c05880b7133a) (w 0x172484d808702ea 0x1b0c00180490082 0x7402980bf0716 0xc1a1801d1f12)) (q (w 0xe004801d040e 0xb6200ec5b51385 0x1dd42cf4041868a 0x14e03186508093) (w 0xf843138d4d0a11 0x14ac34040558e7a 0x31e1a68c32817f 0xd546ef861d1769))) (q (q (w 0x42a47d8822106be 0x377a06ac5ed0c26 0xe2c196867300ca 0x227c7d88b950442) (w 0x14bc09f40658c26 0x2c00a8a251da6 0x36e339871081b3 0x2c6c00b84e90b2d)) (q (w 0x3b4c08b85090b4e 0x240c1d1881c802f 0x143426783e281c7 0x83c04a40e98a12) (w 0x223c2908a34812b 0x2e82075c5ff0b8e 0x23c5db40f38d0a 0x289404a41018efa)))) (q (q (q (w 0x6ba04ac26509c6 0x23c1ef86191752 0x144437687790392 0x339c45c4103911e) (w 0x1cbc18d82cf116e 0x25408b81030f5a 0x89c2f18fa10d6e 0xcdc69b8c4510fe)) (q (w 0x223c30985110b6a 0x391c04ac343063a 0x3a62c580e88207 0x242c1b4814d1039) (w 0x242408c87f90d6e 0x358a082c31d1116 0xc4c57e87f9029a 0x70c1a18105056a))) (q (q (w 0x242418e888b0206 0x13407d4105812a 0x115426c827510c6 0x4740748bff0a12) (w 0x235447e81170236 0x358c57e404d90c2 0x144c02682b5029a 0x41428890170a2e)) (q (w 0xd0c18e888b1212 0x13608181c3012a 0x229a074c6310009 0x13604a80e9009a) (w 0x105c6b189af0c7d 0x242447d89911296 0x391c18e88d51116 0x2540e18343009a))))) (q (q (q (q (w 0x23a43e4863e81d3 0x391c0748631035e 0x25468b8095009a 0x27d40558ada809b) (w 0x305a04ac88f15c2 0x29bc59340e98b6a 0x20a081c5991bce 0x5d43148a6d0116)) (q (w 0x10446f880050046 0x1340e1831d111e 0x8e7bb80e90b32 0xebc398809907ad) (w 0x1e42d089110efa 0x40d4113848f0d82 0x311443f8d37049a 0x223c30985110b6a))) (q (q (w 0x201c29f4083863a 0x2d5451284e70dae 0x20a04cc88f14d6 0x184c011804d059e) (w 0x62041c31d111e 0x20540a687f10672 0xad404c81171652 0x22b442a88b71152)) (q (w 0x223c28886130106 0x8c2cc804d063a 0x1684080804a8033 0x40d4081848f029a) (w 0xad435a8099022e 0x8c00c888f0a22 0x32fa00cc599009a 0x647234023863a)))) (q (q (q (w 0x1fe41d790e28097 0x44420b824d1222 0x5d431880791de6 0x2f0480f80050d82) (w 0x13400c8023056a 0x12e00c8d170096 0x1aec3fc80df004d 0xa6c823850c804f)) (q (w 0x23c08b8511091e 0x71c0e2859d0b3e 0xe445c7870b0eea 0x158c013814d103a) (w 0x1477a81750c62 0xad45e0901f1a2e 0x12c01186b51c8e 0x39a002c04d0032))) (q (q (w 0x12ac81a4019863a 0x252a041c90d0097 0x45c08c80991986 0x1044041817515fa) (w 0xad402680050032 0x12c455401981d2 0x13407482b50032 0x25c3ef4019800a)) (q (w 0x1442b383a3165a 0x37c423a81c303b2 0x12e3db8a310e6a 0x1c2a028c3ed0359) (w 0x295c13b8eff0096 0x1f4057852903b2 0x1ad423a888f035e 0xc740268005191a))))))) (q (q (q (q (q (q (w 0x667bb801900a2 0x19442ea90571619 0x6bc2558f7514be 0x140268019056a) (w 0x5e26480168033 0x8a025c0191c8d 0x28ec07040238032 0x252c15a8b4b0d82)) (q (w 0x5d4002901f082e 0x6402580231782 0x8e00c8d17009a 0x1edc518873501c5) (w 0x12c5a0863e8097 0x5c4b6870b1462 0x3bd443383bf01ba 0x345c65f82b50d6a))) (q (q (w 0x8c72381af1782 0xc7402680050032 0x1845c980e4800b 0x18ea00bc2650b6a) (w 0x206c0ec898f14ae 0x17431488e90196 0x323403e8b93059e 0x14dc35b85b51eee)) (q (w 0x1418e8265002e 0x89c21f40179c8e 0x30fc38686eb0636 0xb3c2c188050232) (w 0x3ddc64686c10c52 0xc7400b8df100c2 0x5e723800509fa 0x6636c85b50085)))) (q (q (q (w 0xd62011ce7113dd 0x17b44f982b51b56 0x5e00280170087 0x2c4314808b0eb1) (w 0x14843d080610b1e 0x3ddc0ba888f09fa 0x5c00283431be2 0xad4334404b9c8e)) (q (w 0x2400280170096 0x132a00bcf89000b 0x12e331865f09c2 0x6c19686e70b91) (w 0x21b449581c91666 0xd9200dc119000a 0x133c10f90a3029e 0x1b5c1348007045e))) (q (q (w 0xa6414d82e90942 0x1adc00d808f0c8e 0xb3c18e82b50386 0x42c413288e502e2) (w 0x53440081752136 0x18bc00281692132 0x167a00dc01700c2 0x251484c85a101a6)) (q (w 0xfc0a6848f01f6 0x1f7440086470122 0x18bc858892b10da 0x1bb43bc81c7011e) (w 0x131c08d811d0232 0xad4030801b15fa 0x314002831d002e 0x87200dc005063a))))) (q (q (q (q (w 0x53441185810dae 0x46440086b50b82 0x239415a831d022e 0x18c2ee403f800a) (w 0xc8424786510ca6 0x42c401f86b50686 0x140e1831d0c5e 0x6c00b82b500c2)) (q (w 0x6e002831d018a 0xfe25780ab0c8d 0xc7415a801b2162 0x3e9200dc017000a) (w 0x6e004801b000a 0x6e00d8005212d 0x3dd432382931ea5 0x1418e82b514be))) (q (q (w 0x1b7200dc01b0956 0x17f4858404d856a 0x42c400d801680a3 0x543a54005800a) (w 0x2c7c0a18d1e802f 0x1b400dc9cf0172 0x213a02ec9cf0776 0x16d400c832d00e6)) (q (w 0x28fc15a834307ba 0x6c00288371bc2 0x123c024401984ca 0x15944288651171e) (w 0x31544068079050e 0x37641c18e0f1af6 0xad41ee8b0f07b6 0x210c41b8061147e)))) (q (q (q (w 0x12600280191082 0x2b40378ae100b9 0x6418e801b0e3a 0xc7406240198092) (w 0x6407340498032 0x370200cc049063a 0x13640d24049856a 0x1b600c8e4680bb)) (q (w 0x2922037c2b5090d 0x35d45e04083800a 0x207466f8ef50f66 0x276c6478079009a) (w 0x407c15a804900de 0x10c0418d170c62 0x1b403080192162 0x1418188428117))) (q (q (w 0x2be0458342812f 0x32e3708ff50ec9 0x3e407b85cf18c1 0x1b8409480cb0ba2) (w 0x276c1ee83db1fc6 0x3bd45e082b5004e 0x20c8588631203e 0x9e04b86b500c2)) (q (w 0x2bc01380432161 0x32fc045801900da 0x182013c31d0032 0x9c00c88d50c62) (w 0x144444789688033 0x10e0028a3e804f 0x24d2030c5270191 0x19fc29889971b72)))))) (q (q (q (q (q (w 0x16942fb8b4280db 0x20e25585270bea 0x1012036c6d900d9 0x2400c408b8bee) (w 0x25e06e863e8033 0x323c72b8f110429 0x12403782b520d6 0x21da024c019135a)) (q (w 0x2be2f68bbd1ad6 0x10c723893d104d 0x3a472340c98032 0x19c2069cf890197) (w 0x24442eb819b0d12 0x17cc6338b590462 0xa400d8d1f20ce 0x391c05c89cf163e))) (q (q (w 0x1b02014cf890032 0xa40698e4700c2 0xa600c80430192 0x2c3456884650b21) (w 0x297c2f78e3d078a 0x12ac15a86510ca6 0x1418e8de11492 0x132002c0290032)) (q (w 0x276c10c8a0d0092 0xa402882b500de 0x14c2002c019000a 0x4154057804392c2) (w 0x1403686d91bba 0x23a2002c0190052 0x64002802985aa 0x45c0b38a26800b)))) (q (q (q (w 0x19aa00ccec1006e 0x31845258a6f0a22 0x287c0b381770316 0x2e409c8aad144e) (w 0x12ac05c80ee806f 0x16f42db865e8093 0x1ccc6288a26809b 0x30a463b8741022e)) (q (w 0x1e2401e40518716 0x1ed40a8403d8cae 0x1ce439987790e82 0x3cc04586b080c3) (w 0xadc01f406d8a6a 0x1ea45dc80b4807f 0x35cc50d875280df 0x167c4c380588117))) (q (q (w 0xfa404a40af93ce 0xb4458b409593c6 0x30f205ac52f0bda 0xd5443b40c98ac6) (w 0x39c429a8fb1190e 0x37e26c874a81bb 0x20a202ec52f00b9 0x3a92070c8030dca)) (q (w 0x43f474840e3800a 0x3ac04780b9147e 0x16d4723840b11d6 0x38c7bb82cf01a6) (w 0x118404a40d39f12 0x22a204ac0b90822 0x34c35a40e58ffe 0x3be297888e81d3))))) (q (q (q (q (w 0x33682080cd08bd 0x27841a1804f1be1 0x1fc06689551246 0x3ddc069830d01c6) (w 0x1fe7c4800501d2 0x391a066ce5b1071 0x1f203fc00900fe 0x25946f8407d81d2)) (q (w 0xd0c42483330232 0x391c07780951006 0x1fc7bb80d30c52 0x3a603e8f8901c6) (w 0x391c7c480ef00fd 0x20141a1878c81e7 0x1f407180d301e6 0x254425407d81d2))) (q (q (w 0x1fc72380e900fa 0x6a03ec0091f12 0x2e41ef401b9cda 0x3e2451f8e4700ff) (w 0x25603e80050006 0x1f472384fd1f11 0x347c513407d812a 0x2e407a40958172)) (q (w 0x34c550807281a7 0x228418682071c9a 0x140018839119e 0x26d2039c6b50b6a) (w 0x425c68b80d383ae 0x38e0028003106e 0x3782074c5b500e6 0xc344278a4901a2)))) (q (q (q (w 0x16d403980050006 0x18c32640d181d2 0x28547bf86911a02 0x3ce03e8079061a) (w 0xcd416787290031 0xa7c07940198172 0xcd400c874107a2 0x3a403985c92162)) (q (w 0x16d4061401981a2 0x361410984508187 0x3ce6cc8eeb0eca 0x18c45dd8fab08f5) (w 0x289435b80f30342 0x1e40028fa103ae 0x3ce19a85b500fa 0x22430d846d0ca1))) (q (q (w 0x1a4c10b8177158a 0x2eea010ce6f0042 0xe0c01080e10c62 0x1c543948741079a) (w 0x3dfc11382311a82 0x2f9c7d08079000a 0x16d40eb8a2500fa 0xedc1d986da8043)) (q (w 0x1574095872b0bb6 0x1de44d49019044e 0x1d143a3872912ea 0xadc2358f630e82) (w 0x3cc35b8021053e 0xc3419a80c3171a 0x16d4039807d00f2 0x6406880e9059e)))))))) (q (q (q (q (w 0x30e069901e8043 0x16d403980190042 0x257200cc00901a2 0x1ad400c807d0052) (w 0x86775808a8033 0x464039c52f1005 0x1adc84d408b9d82 0x16841e880bd133e)) (q (w 0x1ca437687790e82 0x14103808b0e5e 0x42c401f87df212e 0x1ad431989ff0a22) (w 0x1f400c81550c5e 0x45c04a408b861a 0x2f66a08ec1044e 0xf44247829f0c8d))) (q (q (w 0x1ca43bc87410b42 0x1a0c05c80bd0e5e 0x1410380790116 0x27fc28890b1212e) (w 0x640aa86b50c66 0x1ca045c30d00fa 0x18bc4ff808b0666 0x81c0aa8fa50c66)) (q (w 0x1ce00c807d000a 0x24c46f5861b0c4d 0x21dc3468b95084e 0x1e42da85d91122) (w 0x642f686371d76 0x1ce03986b500fa 0x1f40aa85270089 0x10d2022c0730032)))) (q (q (q (w 0x17b47f9862501ba 0x1403980451d76 0x1f403c8637061a 0xaa00cc0090032) (w 0xcd402840459c3a 0x423400185c91bc2 0x425c00282070032 0x31cc14e4073a162)) (q (w 0x59c13280df0d16 0x36405f85c1044e 0x2b1c84c909b04b6 0x9041b889c11a82) (w 0x45c6f087290e66 0x30a463b80510e82 0xe2c858807d061a 0x141038019211a))) (q (q (w 0x1460399097059e 0x14e408b8511005d 0x1ca402f909b0636 0x1d040b881750e12) (w 0xe2c8588c2d0a0e 0xbe438892f059e 0x1ce40b880910109 0x14e202cc05900d6)) (q (w 0x1e5c02f865f1832 0x1d040b885cd0e12 0x1646168507005e 0x24bc438893f0fbe) (w 0xbe19682cf0716 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136352328269855),(2,1581242),(4,33),(7,98967590600843),(9,98967590600851),(11,126456924553350),(12,16980066359),(13,113811937026205),(14,127558852468851),(16,1035915336006967398),(17,136905372786895),(19,9150593980686123450457),(20,1843395),(21,1035927981665894568),(22,15503646784),(23,22747184012683422552840393109286472421254036193311),(26,136903090692231),(27,343041848439040443416427522272083837411360),(28,8486434621296122732641),(29,101716906524814),(30,616562149279298550198025732129),(31,132505044172945),(32,136901480063123),(33,623997044324473767965692018803),(34,76171514199764311611932842),(35,623989487689375270816709279792),(36,132506252337311),(37,111838108831314865574789138),(38,203417369485362),(39,309514329630174497402702463008),(40,69520097334603884718907424),(41,132505111232683),(42,5111783787106088967552364245598323),(43,517287686287229437162144291390661566562336),(46,136903895752851),(48,6389575557072351248608943141249056),(49,1941675),(50,5111783787106088913445938946031648),(52,123707273224246),(54,75264524520495183090098290),(55,65894131946879341313622151),(57,9150620990736532168736),(58,390664928725113805696076414406416201408535),(59,1085493966584332461),(61,127005875159182),(62,16107651127),(63,127008694198431),(65,76171514199761565316145346),(67,76171477306276167078764686),(70,4888617853391826006118048977059872),(73,963203790936997240536834424849),(74,932347388588449942),(75,8892344073304755683442),(76,74962293187205209953534102),(77,9187514493733734596722),(78,8523377660584516837490),(79,127007486042227),(80,1121520014421336178),(81,623989487688920364919254409242),(82,1121528813870047413),(83,1121522765348094066),(84,208915598712892),(87,1282437145256402877394963038084279458156773405),(90,76171514199764860696469619),(95,1135044011469906035),(96,1117006519592108152),(97,614088083290275820820689854519),(98,15436529718),(99,1121498574078943347),(100,5050916748228279694517825171841056),(101,136355549864051),(102,127006478434334),(103,614091105863399083881348481192),(105,69823804943398693314764855),(106,76473745654668519332560950),(107,480376957082565696043135058035),(109,136901546942581),(113,74961739582161082521174071),(114,296757132197735258853165371616589058015264),(115,127007486033974),(117,1121523314701435022),(119,136904701501593),(122,127007485796494),(126,7748434236364347834515),(132,132503433461929),(137,56826155056903920744022156),(152,113810125070489),(155,1884355),(158,113811735560327),(163,626472924402976964624937893966),(165,123708078530705),(172,5111783787106089102680146289229939),(185,9664471073),(195,1139543210769096880),(196,1532063),(204,1085497268072366281),(213,1008913529519079457),(216,47524444648866386554464397614224851078),(229,1747451636638908488),(235,69823804727221513154469943),(236,16107405340),(251,1008905832937685025),(256,1324114368224616454),(258,203417369329699),(259,15436611648),(260,873790146729820294),(262,873796743799586950),(264,113811266052235),(267,873797843311214726),(272,1121528813870317745),(273,102266863411315),(274,98967590600846),(281,1040455771018895529),(286,1035927981128999046),(291,277330306866150144393750085666),(304,170159794802573447013674270624883251871770),(306,14698537099),(324,130872344585080843985477654),(330,1121499123834839191),(351,309504657079788835163043348512),(363,8265006121920630620221),(365,1121528810648805490),(367,136351992373368),(369,100617327632498),(371,819754100241612915),(372,69520097636385747455000710),(373,752188559281275026),(378,981898531509198990),(388,13825359962),(398,1581239),(403,9187514500330670375112),(404,8597025012095827361942),(417,1794162),(428,1121502422503915692),(433,1116998273120780440),(438,824256599820648586),(440,94905288935630121780789279),(446,67706930258886040453578785),(460,113811735601266),(467,842272646657892496),(469,1121520015293784209),(477,8486484172436829192351),(479,1135020366264770651),(498,50475051293364720217825302),(503,1859771),(513,1040445325188522118),(514,116561924391106),(537,1040432129908039794),(547,12175328513094859710474),(553,119860459298954),(560,113813212414094),(567,113811937222791),(569,11806461178467179749408),(588,1400655221998616608),(590,986388934379659398),(594,1135043461982560371),(595,1040434330541932691),(602,13873000950870357991480),(603,1135020366264541245),(614,14351814606019314769930),(618,117112149532786),(637,4888575735318684794046332956573725),(638,136904701649103),(645,127008761004201),(650,14351832620417824284678),(654,36271464338120168576712728),(672,309514329630138468605683499040),(695,15975290212992829071374),(706,4543799551110257259754182165364767),(709,119310703411353),(710,76171218862681559227793547),(711,119311240388743),(729,8523269559349046206610),(730,1859699),(738,9335174030109292724418),(740,16644882552),(745,1117019166458962054),(751,136904701427881),(754,69521278336081311319507059),(765,1035941726299537547),(767,13893132430),(774,7708172341677700124820318760296474),(777,14564114486),(779,2535585955985303143781221217329166),(787,136903761952962),(810,19647110820264355939172366),(813,132502560841867),(819,837770148085891244),(820,1121528813869990002),(821,2880342351894699334834249099640858),(823,7637825843261164798098),(832,9298280541962477576307),(842,8892195421527541555231),(844,96718677800160054364004384),(854,1121499123901980838),(858,2072690),(864,138553096355955),(870,132503433453707),(871,98968060395688),(874,114852565094406982325723196),(875,1085484072456282306),(876,139104932995265),(881,14315123789751604543522),(891,93700311349829279406284822),(896,15101091960),(897,37783174906860529969782809),(898,3514653),(900,3383583),(906,98967859069096),(909,842273747646120104),(911,3186983),(915,136905372598441),(916,3383607),(918,1035941726232428703),(921,3383611),(923,869298644482130088),(927,80273610948709),(932,3547457),(933,126453636219014),(935,8523377660582100615283),(936,711649014735487006),(941,3187019),(945,3187027),(952,702641815480746012),(956,3514721),(959,80273610948714),(971,3383667),(972,3416435),(973,9298280541963484414123),(975,98967590625448),(987,3416445),(988,1687747),(990,1035949424625729650),(993,711652313672458273),(1000,18136064199188913963876374),(1012,9187514500330804592840),(1014,684627416971264024),(1018,864778000075456545),(1058,1013431425616593053),(1062,69521278381151396480745587),(1067,837749804301860922),(1069,864771402066083904),(1074,981864992377716826),(1083,9187564043223227007144),(1084,7708108006276379231926934898696224),(1087,1085494518957596849),(1095,15503917263),(1098,851283145722757277),(1111,1085491218274820249),(1141,8855477611153214087283),(1160,98967590600871),(1163,8892172917275649982630),(1179,132503232209073),(1206,10551947470165694996502),(1210,3449209),(1212,596758433233301089616807788576),(1214,36574286124867380446691360),(1215,36574286124865180886564896),(1216,8486484160886587252763),(1221,118761216139399),(1232,1008911880251637793),(1242,127007485845654),(1243,981898528287678579),(1244,10551974489564368805902),(1249,127558852821175),(1250,136904768422041),(1251,19647258394216945615552526),(1263,3383643),(1264,15503843417),(1265,1121523314701467842),(1268,1134987379708313724),(1269,1008886590141939808),(1278,29319845722916825407553568),(1283,2547999),(1287,127005875388566),(1296,824241204979908742),(1299,113810125045910),(1300,132504104698040),(1304,3416411),(1310,981898531508961418),(1311,16107421726),(1313,1532018),(1314,127005875323022),(1316,13825720350),(1322,19647110820264355939139598),(1323,1013393482733314071),(1326,113812004274315),(1328,118761551487123),(1335,1135030266030686301),(1348,9150449853955188408377),(1352,9298275992726473170974),(1358,571996609764109550677930729494),(1359,102265722617994),(1360,1116998272919207993),(1361,2398346975798534291481),(1366,13892837511),(1367,770066411365351035276938838048),(1373,9150449851754554531870),(1378,66497856869814173953056908),(1379,11585073225236054728730),(1383,118761349963929),(1384,1085491220020134095),(1388,10201194520),(1392,127007486197902),(1395,14094229639),(1398,114363102478495),(1413,13893132447),(1419,9298280537014675341427),(1422,100617260679225),(1424,12953518253),(1426,136905573990569),(1429,864778000343957537),(1431,309504657042854804172140847118),(1433,16926990841650492131688462),(1441,1135039612819579088),(1446,132506722214096),(1450,127007687565462),(1451,12765709902292852490266),(1458,1085494518957400233),(1461,127008761233591),(1463,9298086840439994327101),(1465,4612122915974116999197),(1472,1035948324644380819),(1473,136904298954960),(1478,15034073184),(1479,126035128862779262621941786),(1482,1121530463808970968),(1495,8043712753078981705863),(1502,9187564043226246914162),(1504,14631419994),(1506,14497136663),(1507,873795096142897298),(1515,864778000343892001),(1532,132504104689789),(1542,6863013045421294633075),(1547,9150666051479267827827),(1549,75264524556531677361733805),(1556,11806479192865622130720),(1558,11806479192865622065184),(1562,119856365101171),(1566,5050916748228279694518374927654944),(1570,127558852821199),(1572,1121515068766748853),(1577,74962293182698311858643142),(1579,14020088512500852293692),(1582,1135039612819472587),(1590,1035927981263011974),(1597,981904029939548275),(1599,127007485812883),(1621,66497856833785376934101137),(1622,136904768463029),(1625,111611974123661),(1631,13825916982),(1634,4612122915974116933661),(1644,114363102445727),(1655,132502762373262),(1673,118760544723082),(1675,13825949754),(1676,873796744135131270),(1677,8486340043503045820550),(1683,1121528813870080169),(1686,873778601589293190),(1687,114363102314635),(1688,16711950544),(1691,127008761307302),(1694,108864201736338),(1696,11437499272096421175334),(1701,127008760782983),(1706,1121528813870399654),(1724,56826413423925238221193367),(1729,1135039612819210412),(1733,100616455315603),(1747,9187519004479986278547),(1752,102815478538382),(1763,1044962120163614886),(1765,950359589014364275),(1774,1135039612752502985),(1776,15436333086),(1784,16107913306),(1791,8080547694432385982598),(1794,14496981139),(1806,1135044011469701289),(1821,16174817467),(1822,128106460790951),(1827,1966286),(1830,13825998912),(1831,933474495296642634549762899982),(1835,1085489020795371696),(1841,9150666051479267647654),(1848,136905372786883),(1849,1121530463808970936),(1853,113809252540446),(1878,85222285762590),(1881,1008911880251703329),(1883,127005942538418),(1884,8080547705428643233947),(1885,136904701403248),(1891,810742502202212376),(1892,98967590600810),(1914,16913121404),(1915,15436283928),(1917,12282224782),(1918,1035926881885814886),(1924,873792346222944394),(1941,986402681496264843),(1946,9187564032779745771693),(1961,1049465169229775018),(1970,14020088509750865256508),(1988,1966310),(1990,113811265994887),(1993,1135039612752101545),(1997,1121528813870096557),(2000,15503999111),(2001,13825671192),(2002,15436873824),(2006,873801143523885190),(2015,12987070831177367224352),(2026,6973711525362110013470),(2034,1135026959979126877),(2048,3579078221848289452046),(2059,9150512885652569923662),(2063,16644685944),(2068,569514684466392648590369620102),(2074,8892371094902654230704),(2093,7158178974346951868550),(2113,9150666051479267631272),(2115,127005942538416),(2118,16913318012),(2123,15436562490),(2124,15436316700),(2125,15436824666),(2131,132506654687401),(2135,977390532828741798),(2136,1884366),(2143,309512515282083774287235506190),(2147,1085491219214647472),(2165,136347495153691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577892 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ed402cc0db0d8d 0x1814307836f0e66 0x185c025405f859e 0x1c2c000801f0f32) (w 0x1c7c3b180930402 0xa8415f40018dc6 0x200fc38b04ba 0x2cba000c2cf0622)) (q (w 0x47426685150122 0xc6c50380928097 0x7c37180010096 0x24ac40087dd00be) (w 0xe2c017862f10da 0xccc197832d059e 0x3cac84d40018662 0x317471e84fb153e))) (q (q (w 0x123c5768cd90876 0x4c484c8571015e 0x2e4199892f1006 0xfc02880011bc2) (w 0x425c039807d061a 0x648468005040e 0x4a404a401fa162 0x1c1407f81a2805f)) (q (w 0x94288873902c2 0x59c68d866b158e 0xbc05c830d144e 0x8484c85710252) (w 0x378400f862f1002 0x14419683330002 0x42c41c58073007e 0x42347d28207212e)))) (q (q (q (w 0x6403e830d000a 0xa7c02240018012 0x2e0c2ae8878803f 0x1ccc3a087b50a4e) (w 0x1c4174402186e2 0x2e457683bb00de 0x426c0108de10036 0x423418680730106)) (q (w 0x1410380290032 0x42c42559097059e 0x378200dc07d0002 0xfc00d80490d2a) (w 0xc3400280012162 0x14c015400180fa 0x185402c401b8e4e 0x9603684a10ca2))) (q (q (w 0x431a015c0010685 0x3782017c4bd056e 0xc3485880030e5a 0x7c1304045800a) (w 0x1840ba837304b6 0x18dc015909b1fca 0x425c00c908d0716 0xc340228005040e)) (q (w 0xc3c4b6401f80fa 0x1d0c38583711852 0x26042b18b8f00c2 0x7c317802b2136) (w 0x425c00c908d0716 0x7e0228005040e 0x169415587bd1835 0x28429d8ec90057))))) (q (q (q (q (w 0x3bf2025c7271006 0x2004050853b0056 0x2a8c164804b0c5e 0x1c9c84d81750042) (w 0x3e9401484ab0106 0x42341c590b1003e 0x1410390970032 0x7e000804500fa)) (q (w 0xba405386d71a5d 0x59c1648a270062 0x42341c5837306de 0x1410390970032) (w 0xeec17a825b1616 0xd0c85880b9061a 0x86000804500fa 0xccc14f80251ded))) (q (q (w 0x1ed46148c2d065a 0x2c2c01087330e82 0x403e801f1bc2 0x64846838b2162) (w 0x1140028207212e 0xa4024803c803f 0xfc00f81731f4a 0x1400090b1008a)) (q (w 0x334000c07d061a 0x2f5a00fc0050006 0x16d40714021915e 0x34c4284025803e) (w 0x176a015c5b51dea 0x2b1c11390eb096a 0x1ca439989751a82 0x461487410e8a)))) (q (q (q (w 0xe2c2da80050006 0x2aec19a80c28063 0xc000830d0062 0x6401585b5000a) (w 0x7c00280030002 0xae0048025804a 0x100c14f834301c9 0x22e4000830d155a)) (q (w 0x205468b81310032 0x22ac41b89e116e6 0xc3468b88b91512 0x1400180010032) (w 0xa72018c01f0056 0x45c14f880b07ca 0x100c57080f500e2 0x24a401b89b5155a))) (q (q (w 0x6477a88510172 0xac00280030002 0x210201bc031003e 0x29244f0804f0686) (w 0x41868abb1086 0xdc01580050006 0x1bda01ec01f0062 0x2a842478649155e)) (q (w 0x45c66c8511053e 0x223c556840301ea 0xc3405c89b50822 0x181c23b8446808b) (w 0x1d6c2a4854700b6 0x117456781cb098a 0x1b2c28885130a2e 0x2f042b18fbf0a82)))))) (q (q (q (q (q (w 0x1261c580a90686 0x407c28d8ad9202d 0x12c02783088097 0x277c3db87790092) (w 0x1a643a087430e8e 0x1145c6901f066a 0x7c0188037007a 0x4015807d000a)) (q (w 0x1044046401f8012 0x213c41c8a490686 0x1f4000830d1576 0x9400f80050006) (w 0x7c03f80008057 0xd0c01480968063 0x94015803100fa 0x8c00fc009003e))) (q (q (w 0x702012c00100fa 0x2c5c7cd808109f2 0x14bc05a8b9502b2 0x16cc32d402b8bda) (w 0xac1aa81590ee2 0x3e8c4e2852f00ba 0x16d43818d550472 0x7c2f686371d76)) (q (w 0x6477a807d0002 0x345c0028e4d1492 0x2f042ae85710686 0x2e3468b80c9187a) (w 0x140128ef51c9a 0x7c000801900fa 0x37fc0eb81d08057 0xd0c2da8d550472)))) (q (q (q (w 0x2e3468b80c91782 0xac0128ef51c9a 0x18dc75d8019000a 0x2403e8001003e) (w 0x18dc75d8042804b 0x149c110402b9bba 0x940158bbd1b06 0x64000801f0bda)) (q (w 0xe4421400180fa 0xc0008835109e 0x40734019800a 0x961088666803f) (w 0x27c018c01f1f11 0xfe407540379f12 0xd0c04e403993c6 0x3e240188037007b))) (q (q (w 0x82458e90be8063 0x215c4f4885b041a 0x1c041cc88651cf6 0x1a6c35a846f000a) (w 0xde058808f0686 0x7e00f80010189 0x2fc3138c490809 0x189c53084048087)) (q (w 0xc6f04045817e 0x1045104049800a 0x122428082250896 0x148425084611e6a) (w 0x13e23780310b8a 0x14602485c50061 0x192c14886a901ad 0x14430d81870942))))) (q (q (q (q (w 0x31c237804f0162 0xc40028147003e 0x13e09b84750092 0x1b04132846f0e95) (w 0x4a028c01f009e 0xffc2508f350082 0x13c0638051008a 0x5c00f80310092)) (q (w 0x13c360826508de 0x2e477d4017803e 0x5e00b801f0093 0x6404383991cf5) (w 0x5c35a80050006 0x9200cc01f0062 0xc4366800f0556 0x17fc1cc8d2c804b))) (q (q (w 0x1edc30687d0809f 0xe2c0ba85631462 0x27a4432870b00ea 0x1cfc42b89eb10b6) (w 0x143bf8e7b0362 0x26a028c6b50002 0x1c9c009405989aa 0xb8c02c86d71e6a)) (q (w 0x14202cc2db002a 0x940278059006e 0x6401a834305b6 0x12400f8031002e) (w 0x7c04f8017803e 0x2400f8017007a 0x662258488802f 0xbaa00fc0171c8d)))) (q (q (q (w 0x179409d8b81093a 0x88c09d8c0d046e 0x2b41064025802e 0x4ec03d8a0f0166) (w 0x5c52440318866 0x42c2001c0050006 0x5c68b4037802e 0x140168884807b)) (q (w 0x7406a40498002 0x7c2f68001000a 0x1400e8064800b 0x17b4000803d0092) (w 0x160018037003e 0xac430980a510ed 0x7c00082ab0442 0xc002801f0cd2))) (q (q (w 0x32fa001c009006e 0x92002c0170002 0xc00282371b16 0x1401b8031006e) (w 0x18cc47240038006 0x22241f383ed16d6 0xc00b88d50002 0x2001ca430003)) (q (w 0xb7400040058d7e 0x761ce8000802f 0x200fc3a50001 0x64c0004025832a) (w 0xde0c180008063 0x201ec37f0001 0x1ae4000404982fe 0x1461c08000809f))))))) (q (q (q (q (q (q (w 0x202cc3790001 0x99c000405b84c6 0x17e1cf800080bb 0x2030c3770001) (w 0x297400040658752 0x1b66d8800080d7 0x2037cd3d0001 0x371c00040719af2)) (q (w 0x1d638d800080e7 0x203cc7370001 0x3ae4000407b87de 0x1fe7ea800080fb) (w 0x2040cd270001 0x1ab40004083912a 0x22e14a8000810b 0x2046c9170001))) (q (q (w 0xca4000409197f2 0x2562fd80008127 0x204bc4a70001 0xb7c000409b874e) (w 0x27e0608000813b 0x2050cfad0001 0x624000407780ee 0x29e71d8000814b)) (q (w 0x4f2000d05b0001 0x8b404240ad816e 0x2ebc7c640af869a 0x31ec57340b3816e) (w 0x30d414d80331a26 0x19d40014007800e 0x200c31780268067 0x2d6209874a804f)))) (q (q (q (w 0x25e405084d30dad 0x3c2403189b70a12 0x2de2e4908d0cea 0x2e603b8f531b05) (w 0x167c30a848f12f1 0x1d1c3db87790d8a 0x2e414f83d10e86 0x144428d8027016e)) (q (w 0x158c103833512fa 0x426c84680910cea 0x13c7c480950b92 0x9e00180c5000a) (w 0x38741ac80791451 0x1240284079856a 0x1df45e282888123 0x123c14d859f0902))) (q (q (w 0x3874059801b047a 0x1dc03c8207012a 0x2de84d908d0ac6 0x426400f8ac50169) (w 0x2d5c231816702d6 0x122421d84531966 0x426c3cf828f147a 0x262c0478c6c816b)) (q (w 0x31434d851d1372 0x2a433d845d0a22 0x158c0018f650d96 0x242054c41b091e) (w 0x2464c5874b1c0a 0x2f61c183972132 0x167c24780b50152 0x1c244ef87b70ef2))))) (q (q (q (q (w 0xf443a087430e8e 0x25405b829f0562 0x1dc03c8207007e 0x144484d908d0ac6) (w 0x40040419098817f 0x1a3c085808f0616 0x5c24786d70536 0x1c5400d874b047a)) (q (w 0x25403b8e1d0166 0x1a3c359401ba136 0x1e7c05a86d70c92 0x192404840b38562) (w 0xe5c84c80b30d62 0x1d244ef83cf0706 0xfc04a877d0ee6 0x1d2a048c29f00ee))) (q (q (w 0x4264209806d158a 0x118c1e78383072e 0x1dbc2298cb30e92 0xa3405a8a3d0912) (w 0xa7c04a879f051e 0x1c243db80a880db 0x2f41e787410e86 0x2442cf848f00da)) (q (w 0xcb400d829f0562 0xfc04a8511017e 0x158c03b8079040e 0x2da036d09b211a) (w 0x360c00d832d0d52 0x26c3f6401b80ee 0xffc297858f1d8e 0xccc84c80910c4e)))) (q (q (q (w 0xac41e88cc5065a 0x1df43a4801b053e 0x4234103806d1f7e 0x1e46f080c52136) (w 0x1dc01f8095004e 0x3e94002804f1f12 0x6c05389a08037 0x6e8588f89007e)) (q (w 0x9e00d80ad0ba5 0xfe01b8049042d 0x3cd2013c0272161 0x3b24036c3ff0942) (w 0x13c0578041008a 0x10c250801880ef 0xa746778911068a 0x284058804f015e))) (q (q (w 0xd403b80198e96 0x1e7c1a280848087 0x1de057805b0526 0x6c01380431f11) (w 0x6601a80188087 0x104022806d1df9 0x13c057862f0032 0x6c01380431f12)) (q (w 0x6605280032162 0x12ac043828f00a5 0x42c402780191f12 0x13c15a80b88037) (w 0x81c52b8a54804f 0x184c2948aa11bc2 0x33c5a1808f15a2 0xac485884ab010e)))))) (q (q (q (q (q (w 0x9c02780b9053e 0x1400c801b1f12 0xbc01087f48037 0x6e004801a8043) (w 0x34c2013c6d900f1 0x6c017c0190956 0x17400340359f12 0x2c943248f532052)) (q (w 0x213425e84eb0d56 0x149c34083270fd2 0x147c4804f006a 0x294001801b0032) (w 0x20c03282c6800f 0x13c14980868037 0x174000801906da 0x42ba000c007015a))) (q (q (w 0x2d340438ad10522 0x194c1558075009e 0x314c0008109019e 0x642558007000a) (w 0x68588f89005e 0x1e00185b5182e 0x391a00ccfa10141 0x17c4884007800e)) (q (w 0x7c488402f803a 0x372c5aa403580ca 0x10e05380068083 0x104469b829305e9) (w 0x11600085b5000a 0x315a029c2b11f25 0x1edc5e08ef5077e 0x17e72684730e86)))) (q (q (q (w 0x2e345e086d51de9 0x393423987430f6e 0xc2c252808880db 0x22bc4228363158a) (w 0x32fa03cc1070296 0x20e80f806d80da 0xf4434f8205048d 0x1d243cb8975098a)) (q (w 0x1df43b9877701fa 0x25fc28b859f0096 0x123c5c68bc10ac6 0x171c33a839512f2) (w 0x14c3cf82ed0c6e 0x3e84050805b009e 0xcd477a85b50002 0x66403c8e4d0106))) (q (q (w 0x41c02e805900c6 0x28402d80530f3e 0x16d402780051f42 0x10c0228001000e) (w 0x12e0228cbf203e 0x393402cc4b700bd 0x13c002804b00c7 0x32fc80f8043008a)) (q (w 0x5c00c404b808a 0x12c02780530f3e 0x16d402d80070002 0x2a8454e40198012) (w 0x128404c858b022e 0x1444309802f0956 0x223c69b887f206a 0x16d4853809f0822))))) (q (q (q (q (w 0x2ec14e402f8002 0xd400f814b001e 0x17c65f400f80ca 0x3e841c1806d001e) (w 0xbc80f85b50002 0x1400090a7014e 0x64003804f00a2 0x12ac68c8098801f)) (q (w 0x3e8443f903500d6 0x395c655402f8002 0x3b467785090176 0x1b3c49b8071001a) (w 0x485382e71b96 0x1bc08b8b32801b 0xd614c858d011e 0x1b14289860500ad))) (q (q (w 0x1de44be804d0cbe 0x158c33a87970f6e 0x3bd43a087430e8e 0xa7c1e88b8d1782) (w 0x32fc31b8335006a 0x1264726404b9c9a 0x295c01a8317053e 0xd645780691542)) (q (w 0x292401a804b203d 0x3410f8017042e 0x3e8403082c9009e 0x640218005005e) (w 0x1c2da800f0002 0x32fc02c901e801b 0xbc00680199c9a 0x10c00285b5009e)))) (q (q (q (w 0xc0048007001e 0x2006c03d000f 0x2ec696400f8196 0x463f8bc6805f) (w 0x3c43f8007001a 0xba01ac5b50002 0x1f415b802f9f42 0x3c0038031004a)) (q (w 0xd42da8001001a 0x1240538062804b 0xa6404e8cbf178e 0xd4007800d000e) (w 0xba006c04f004a 0xadc00c8049006e 0x94027800d056a 0x400785b5006a))) (q (q (w 0x2682003c009000e 0x1c001400d8042 0x398c1199086800f 0x1c03d82372106) (w 0x1d41b6400f8002 0x16c02e85b516ca 0x4003800f046e 0x192432289788033)) (q (w 0x1ec52a85db1522 0x3adc0068117065a 0x27414f82b7141e 0x291414b808d011e) (w 0x8dc016831d0032 0x4003800f009e 0x11472340078006 0x1d3c475813e801b)))))))) (q (q (q (q (q (w 0x14000807b001f 0x14403880408033 0x10442ef801300ca 0x640068001000e) (w 0x7642b7877c8043 0x1612012c59d1be2 0x28fc012892905ae 0x29bc288808f1642)) (q (w 0x223c01c80ef1b4e 0x4003804f09fa 0x16d428580130b6a 0x1400680010042) (w 0x942c240138032 0x3bc537808f147e 0x1c02784fd0072 0xc1c35785110002))) (q (q (w 0xe0c00f801d05fe 0x64009801700a2 0x391c002800d000e 0x1463f800e8027) (w 0x391c00980010b6a 0xa7403d8d4a801f 0x2400740138472 0xc000800d0026)) (q (w 0x1c40788bc68013 0x21dc7cd82ab00aa 0xc2da879b0102 0x39ca006c001009e) (w 0x2dba007c2fd05ee 0x2e344fe8a490146 0x393402381f714de 0x59c01f80230056)))) (q (q (q (w 0xadc288800f00a2 0x360c013829f0442 0x8e4006821f195a 0x16d400280730f36) (w 0x13c00480030bda 0x44a004c001000e 0xcac04980610502 0x16d44e1834f012e)) (q (w 0xec03b8003052e 0x1c11b8085068a 0x271a006c0090002 0x6c03f83ab06fa) (w 0x22c028838300ca 0xb418e800d022e 0xa5c14f808f069e 0xd1401d8077015e))) (q (q (w 0x40038237010a 0x19bc723400d8012 0x295408b80970656 0xc740068b2b147e) (w 0x23c1a7832d005a 0xec03b8297053e 0x8dc0038085068a 0x1d42006c0090002)) (q (w 0x3e0478655186a 0x3c75983ab0f85 0xc7400180050092 0xa7c1a7832d005a) (w 0x19c0b38077052e 0x2141a2803b001a 0x40048237000e 0x25c00281968007))))) (q (q (q (w 0xc59586551d5a 0xc74006816700ce 0x23c1a7832d005a 0xec03b8297053e) (w 0x8dc0038085068a 0x21da001c0010012 0x1dc14b80030556 0x2bc04283450076)) (q (w 0x40038009046e 0xe0058001814a 0x2002c3f30001 0xf9c000400787d6) (w 0x2e00880008013 0x2006c0150001 0xfd4000400f87d2 0x4e3dc80008023))) (q (q (w 0x560078009091a 0x3c00980090909 0x3e04780148013 0x5600a80ab0025) (w 0x1a7200bc48f0011 0x23cc47b8e4f0066 0x13c28885e3022e 0x223c6228b551ce2)) (q (w 0x4c0d584c30e96 0x400780a5002e 0x2c03d80070012 0x4400a800d0006) (w 0xa40004003800a 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h80 h87 h95 h107 h111 h117 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577892 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3934,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2697⟩,⟨⟨Z287,Z4016,Z287,Z287⟩,(R u82 Z1114 82),Z1991,Z2991⟩,⟨⟨(R Z484 u2 2),Z4108,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1328 82),(R u107 Z2205 107),Z3439⟩,⟨Z651,(R Z1494 u95 95),Z2367,Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3952,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z912 82),(R u34 Z1815 34),Z2799⟩,⟨⟨Z331,Z4050,Z331,Z331⟩,Z1196,Z2040,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z541,(R Z4136 u117 117),Z541,Z541⟩,Z1375,(R u107 Z2252 107),Z3521⟩,⟨Z671,Z1529,(R (R Z2460 u47 47) u64 64),Z3849⟩⟩,⟨⟨⟨Z176,Z3971,Z176,Z176⟩,(R u18 Z972 18),Z1866,(R u55 Z2869 55)⟩,⟨⟨Z382,Z4069,Z382,Z382⟩,Z1226,Z2060,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,Z1421,Z2276,Z3614⟩,⟨(R Z723 u80 80),Z1550,(R u98 (R u82 Z2583 82) 98),Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3993,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1046 u23 23),(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4090,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1274,(R u34 Z2125 34),Z3320⟩,⟨Z615,Z1442,Z2331,Z3691⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z859 65) 82),(R u107 Z1777 107),(R u55 Z2704 55)⟩,⟨⟨(R Z296 u66 66),Z4037,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),Z3001⟩,⟨⟨Z492,Z4112,Z492,Z492⟩,(R u82 Z1334 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3460⟩,⟨Z656,Z1503,Z2371,Z3801⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3956 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,Z926,(R u98 Z1828 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z335,Z4055,Z335,Z335⟩,(R u87 Z1211 87),Z2044,Z3117⟩,⟨⟨(R u107 Z545 107),Z4140,(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R Z1392 u95 95) u123 123),(R u107 Z2256 107),Z3572⟩,⟨Z703,Z1534,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3860⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3976 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z997 82),Z1880,Z2904⟩,⟨⟨Z389,(R Z4074 u117 117),Z389,Z389⟩,Z1235,Z2083,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z593,(R Z4158 u117 117),Z593,Z593⟩,Z1426,(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨(R (R Z749 u31 31) u47 47),Z1617,(R u55 Z2595 55),Z3899⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4003,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1074 u117 117),(R u98 Z1942 98),Z2946⟩,⟨⟨(R u65 Z434 65),(R Z4094 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1286,(R u98 Z2148 98),Z3328⟩,⟨Z621,Z1446,Z2341,Z3735⟩,⟨Z786,(R u98 (R u65 Z1692 65) 98),Z2667,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3942,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R Z900 u2 2) 18),(R u107 Z1789 107),(R u55 Z2716 55)⟩,⟨⟨Z302,Z4042,Z302,Z302⟩,(R u87 Z1161 87),Z2013,Z3010⟩,⟨⟨Z504,Z4127,Z504,Z504⟩,Z1349,Z2223,Z3465⟩,⟨Z660,Z1510,Z2377,Z3818⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3960,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u87 Z950 87),(R u98 Z1838 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u87 Z342 87),(R Z4060 u117 117),(R u87 Z342 87),(R u87 Z342 87)⟩,(R u87 Z1215 87),Z2051,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z550,(R Z4144 u117 117),Z550,Z550⟩,Z1399,Z2261,Z3579⟩,⟨Z714,Z1540,Z2511,Z3866⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3980,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1008 82),(R Z1901 u117 117),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4078,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1251,(R u107 Z2093 107),(R u125 Z3209 125)⟩,⟨⟨Z600,Z4162,Z600,Z600⟩,Z1432,(R u125 Z2308 125),Z3635⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2623,Z3904⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4007 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),(R u98 Z1949 98),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z443 65),Z4099,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),(R u98 Z2157 98),Z3341⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),Z2345,Z3756⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z2680,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3947,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z906 82),Z1795,Z2776⟩,⟨⟨(R Z323 u23 23),Z4046,(R Z323 u23 23),(R Z323 u23 23)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2029,Z3017⟩,⟨⟨Z518,Z4131,Z518,Z518⟩,(R (R Z1366 u31 31) u59 59),Z2241,Z3491⟩,⟨Z667,Z1520,Z2435,Z3835⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3966,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u87 Z962 87),Z1850,(R u55 Z2860 55)⟩,⟨⟨(R u87 Z346 87),Z4064,(R u87 Z346 87),(R u87 Z346 87)⟩,Z1222,Z2055,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u107 Z556 107),Z4149,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1404,Z2267,Z3595⟩,⟨(R Z719 u80 80),Z1546,(R u34 (R u18 Z2557 18) 34),Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3987,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1012 82),(R u34 Z1911 34),Z2922⟩,⟨⟨(R Z405 u80 80),Z4084,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1264,(R u107 Z2103 107),Z3221⟩,⟨⟨Z611,Z4166,Z611,Z611⟩,Z1438,(R u125 Z2322 125),Z3654⟩,⟨Z778,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨Z276,Z4011,Z276,Z276⟩,(R u82 Z1107 82),(R u55 Z1968 55),Z2969⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R u98 Z2163 98),Z3417⟩,⟨Z646,(R u125 Z1482 125),Z2359,Z3762⟩,⟨Z794,(R u98 Z1735 98),Z2691,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3935 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2699⟩,⟨⟨Z288,Z4034,Z288,Z288⟩,(R u82 Z1115 82),Z1997,Z2992⟩,⟨⟨Z486,(R Z4109 u117 117),Z486,Z486⟩,(R u82 Z1329 82),(R u107 Z2211 107),Z3452⟩,⟨Z652,Z1500,Z2368,Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3953,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z914 82),Z1824,(R Z2801 u117 117)⟩,⟨⟨(R u87 Z332 87),Z4051,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1199,Z2041,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u107 Z542 107),Z4137,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1381,(R u107 Z2253 107),Z3525⟩,⟨Z694,Z1530,Z2472,Z3854⟩⟩,⟨⟨⟨Z184,Z3972,Z184,Z184⟩,(R u18 Z974 18),Z1867,Z2897⟩,⟨⟨Z383,Z4070,Z383,Z383⟩,Z1227,Z2063,Z3177⟩,⟨⟨Z588,Z4155,Z588,Z588⟩,Z1423,Z2281,Z3615⟩,⟨Z724,Z1551,(R u98 (R u82 Z2586 82) 98),Z3895⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3994,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u87 Z1051 87),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1277,(R u34 Z2135 34),Z3321⟩,⟨(R Z616 u80 80),Z1443,Z2332,Z3697⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),Z2647,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R u65 Z862 65) 82),Z1778,Z2706⟩,⟨⟨(R Z298 u66 66),Z4038,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1126,(R (R Z2009 u111 111) u119 119),Z3003⟩,⟨⟨Z495,Z4113,Z495,Z495⟩,Z1337,(R (R u107 Z2220 107) u123 123),Z3462⟩,⟨Z657,Z1504,Z2374,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z940 u23 23),(R u98 Z1829 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u87 Z336 87),Z4056,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u87 Z1212 87),Z2045,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,(R (R Z1393 u95 95) u123 123),(R u107 Z2257 107),Z3574⟩,⟨Z704,Z1536,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3861⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3977,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z998 82),Z1882,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z391,Z4075,Z391,Z391⟩,Z1236,(R Z2086 u43 43),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z594,(R Z4159 u117 117),Z594,Z594⟩,Z1427,(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z761,(R (R Z1628 u31 31) u64 64),(R u55 Z2601 55),Z3901⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4004,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),(R u98 Z1943 98),(R u125 Z2955 125)⟩,⟨⟨(R u65 Z437 65),Z4095,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1287,(R u98 Z2151 98),Z3333⟩,⟨Z622,Z1447,Z2342,Z3737⟩,⟨Z787,(R u98 (R u65 Z1694 65) 98),Z2670,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z901 82),(R u107 Z1790 107),(R Z2725 u61 61)⟩,⟨⟨Z305,Z4043,Z305,Z305⟩,(R u87 Z1167 87),Z2016,Z3012⟩,⟨⟨(R Z509 u66 66),(R Z4128 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1362 u31 31),Z2235,Z3467⟩,⟨Z663,Z1513,Z2378,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,(R u65 Z130 65),(R u65 Z130 65)⟩,Z952,(R u98 Z1839 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u87 Z343 87),Z4061,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u87 Z1216 87),Z2052,(R Z3123 u128 128)⟩,⟨⟨(R u107 Z551 107),Z4145,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1400,Z2262,Z3589⟩,⟨Z715,Z1541,(R Z2537 u117 117),Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3984,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1009 82),(R Z1903 u117 117),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4079,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1259,(R u107 Z2094 107),(R u125 Z3211 125)⟩,⟨⟨Z601,Z4163,Z601,Z601⟩,Z1433,Z2309,Z3637⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1643,Z2624,Z3905⟩⟩,⟨⟨⟨Z244,(R Z4008 u117 117),Z244,Z244⟩,(R u18 Z1094 18),(R u98 Z1950 98),Z2965⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),(R u98 Z2158 98),Z3352⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),Z2356,Z3758⟩,⟨Z791,(R u98 Z1730 98),Z2681,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3948,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z907 82),(R u34 Z1810 34),Z2793⟩,⟨⟨Z328,Z4047,Z328,Z328⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2031,Z3071⟩,⟨⟨Z524,Z4132,Z524,Z524⟩,(R (R Z1367 u31 31) u59 59),Z2242,Z3495⟩,⟨Z668,Z1526,(R (R Z2456 u47 47) u64 64),Z3837⟩⟩,⟨⟨⟨Z172,Z3967,Z172,Z172⟩,Z963,Z1852,(R u55 Z2862 55)⟩,⟨⟨Z348,Z4065,Z348,Z348⟩,Z1223,Z2056,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u107 Z557 107),Z4150,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1407,Z2268,Z3596⟩,⟨(R Z720 u80 80),Z1547,(R u34 (R u18 Z2560 18) 34),Z3876⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3988,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1023,(R u34 Z1916 34),Z2932⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,Z1265,(R u107 Z2106 107),(R Z3229 u128 128)⟩,⟨⟨(R Z612 u80 80),Z4167,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1439,(R Z2324 u111 111),Z3661⟩,⟨Z779,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨Z277,Z4012,Z277,Z277⟩,(R u82 Z1108 82),(R u55 Z1974 55),Z2971⟩,⟨⟨(R u65 Z452 65),Z4105,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2166,Z3432⟩,⟨Z647,(R u125 Z1483 125),Z2362,Z3763⟩,⟨Z795,(R u98 Z1736 98),Z2692,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 (R Z1745 u66 66) 98),(R u55 Z2701 55)⟩,⟨⟨Z293,Z4035,Z293,Z293⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),Z2994⟩,⟨⟨Z489,Z4110,Z489,Z489⟩,(R u82 Z1331 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3456⟩,⟨Z653,Z1501,Z2369,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),(R Z2802 u117 117)⟩,⟨⟨Z333,Z4052,Z333,Z333⟩,Z1202,Z2042,Z3111⟩,⟨⟨Z543,Z4138,Z543,Z543⟩,(R (R Z1389 u95 95) u123 123),(R u107 Z2254 107),Z3553⟩,⟨Z695,Z1532,(R (R Z2482 u111 111) u128 128),Z3858⟩⟩,⟨⟨⟨Z185,Z3974,Z185,Z185⟩,(R u18 Z981 18),Z1872,Z2898⟩,⟨⟨Z385,Z4072,Z385,Z385⟩,Z1228,Z2064,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,Z1424,Z2285,Z3616⟩,⟨(R (R Z747 u31 31) u47 47),Z1552,(R u98 (R u82 Z2587 82) 98),Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3998,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u87 Z1052 87),(R u98 Z1937 98),(R u125 Z2944 125)⟩,⟨⟨(R u1 Z421 1),Z4092,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,(R u34 Z2137 34),Z3325⟩,⟨(R Z617 u80 80),Z1444,Z2333,Z3726⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2655,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3940,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),(R u107 Z1780 107),Z2710⟩,⟨⟨(R Z299 u66 66),Z4040,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u87 Z1156 87),(R (R Z2010 u111 111) u119 119),Z3004⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,Z1341,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3463⟩,⟨Z658,Z1506,Z2375,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3958,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u87 Z948 87),(R u98 Z1836 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u87 Z340 87),Z4057,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u87 Z1213 87),Z2046,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u107 Z547 107),Z4142,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1394,(R u107 Z2258 107),Z3575⟩,⟨Z705,Z1538,(R (R Z2487 u80 80) u128 128),Z3863⟩⟩,⟨⟨⟨Z194,Z3978,Z194,Z194⟩,(R u82 Z1000 82),Z1887,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z395,Z4076,Z395,Z395⟩,Z1242,(R Z2088 u43 43),(R Z3202 u61 61)⟩,⟨⟨Z595,(R Z4160 u117 117),Z595,Z595⟩,Z1429,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z1629 u31 31) u64 64),(R u55 Z2607 55),Z3902⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4005,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),(R u98 Z1944 98),(R u125 Z2956 125)⟩,⟨⟨(R u65 Z440 65),Z4096,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R u98 Z2152 98),Z3337⟩,⟨Z628,Z1452,Z2343,Z3739⟩,⟨Z788,(R u98 (R u65 Z1695 65) 98),Z2678,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z902 82),Z1791,Z2753⟩,⟨⟨Z309,Z4044,Z309,Z309⟩,(R (R u87 Z1176 87) u95 95),Z2020,Z3015⟩,⟨⟨(R Z510 u66 66),Z4129,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1363 u31 31) u59 59),Z2236,Z3488⟩,⟨Z664,Z1515,Z2379,Z3830⟩⟩,⟨⟨⟨Z139,Z3964,Z139,Z139⟩,(R u87 Z960 87),(R u98 Z1840 98),(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨Z344,Z4062,Z344,Z344⟩,(R u87 Z1217 87),Z2053,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u107 Z554 107),Z4146,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1401,Z2265,Z3591⟩,⟨Z716,Z1542,(R Z2539 u117 117),Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3985,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1010 82),Z1905,(R Z2911 u128 128)⟩,⟨⟨(R Z403 u80 80),Z4080,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1260,Z2100,(R u125 Z3212 125)⟩,⟨⟨Z605,Z4164,Z605,Z605⟩,Z1436,Z2320,Z3639⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z1653 u80 80) u95 95),Z2630,Z3906⟩⟩,⟨⟨⟨Z262,Z4009,Z262,Z262⟩,(R u18 Z1095 18),Z1958,Z2966⟩,⟨⟨(R u65 Z447 65),Z4101,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3385⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),Z2357,Z3759⟩,⟨Z792,(R u98 Z1731 98),Z2682,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3949,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z909 82),(R u34 Z1811 34),Z2794⟩,⟨⟨(R u87 Z329 87),Z4048,(R u87 Z329 87),(R u87 Z329 87)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2034,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z529,Z4134,Z529,Z529⟩,Z1369,(R Z2247 u43 43),Z3496⟩,⟨Z669,Z1527,(R (R Z2458 u47 47) u64 64),Z3841⟩⟩,⟨⟨⟨Z174,Z3968,Z174,Z174⟩,Z967,Z1854,(R u55 Z2865 55)⟩,⟨⟨Z363,Z4066,Z363,Z363⟩,Z1224,Z2057,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u107 Z558 107),Z4152,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1412,Z2269,Z3601⟩,⟨(R Z721 u80 80),Z1548,(R u34 (R u18 Z2561 18) 34),Z3878⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3989,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1032,(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1267,Z2115,Z3317⟩,⟨(R Z613 u80 80),Z1440,Z2329,Z3670⟩,⟨Z780,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2643 u119 119),Z3912⟩⟩,⟨⟨⟨Z281,Z4013,Z281,Z281⟩,(R u82 Z1109 82),(R Z1980 u47 47),Z2989⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,(R u82 Z1323 82),(R u107 Z2198 107),Z3434⟩,⟨Z648,(R u125 Z1491 125),Z2364,Z3764⟩,⟨Z796,(R u98 Z1737 98),Z2695,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z840 1) 18),Z1746,(R u55 Z2703 55)⟩,⟨⟨(R Z295 u66 66),Z4036,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1120 82),(R Z2007 u119 119),Z2995⟩,⟨⟨Z491,Z4111,Z491,Z491⟩,(R u82 Z1332 82),(R (R u107 Z2218 107) u111 111),Z3458⟩,⟨Z654,Z1502,Z2370,Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,Z917,(R u98 Z1827 98),(R Z2804 u117 117)⟩,⟨⟨(R u87 Z334 87),Z4053,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u87 Z1210 87),Z2043,Z3113⟩,⟨⟨Z544,Z4139,Z544,Z544⟩,(R (R Z1390 u95 95) u123 123),(R u107 Z2255 107),Z3560⟩,⟨Z702,Z1533,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3859⟩⟩,⟨⟨⟨Z186,Z3975,Z186,Z186⟩,(R u18 Z983 18),Z1875,Z2901⟩,⟨⟨Z386,Z4073,Z386,Z386⟩,Z1234,Z2070,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z591,Z4157,Z591,Z591⟩,Z1425,(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨(R (R Z748 u31 31) u47 47),Z1606,Z2594,Z3897⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4000,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u87 Z1063 87),(R u98 Z1938 98),(R u125 Z2945 125)⟩,⟨⟨(R u1 Z423 1),(R Z4093 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1285,(R u98 Z2145 98),Z3327⟩,⟨Z618,Z1445,Z2339,Z3733⟩,⟨Z785,(R u98 (R u65 Z1689 65) 98),Z2656,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3941,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),(R u107 Z1781 107),(R u55 Z2713 55)⟩,⟨⟨Z300,Z4041,Z300,Z300⟩,(R u87 Z1158 87),Z2011,Z3007⟩,⟨⟨Z498,Z4126,Z498,Z498⟩,Z1344,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3464⟩,⟨Z659,Z1508,Z2376,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u87 Z949 87),(R u98 Z1837 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z341,Z4059,Z341,Z341⟩,(R u87 Z1214 87),Z2047,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u107 Z548 107),(R Z4143 u117 117),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1395,(R u107 Z2259 107),Z3578⟩,⟨Z707,Z1539,Z2488,Z3864⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3979,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1007 82),Z1893,(R Z2908 u119 119)⟩,⟨⟨Z398,Z4077,Z398,Z398⟩,Z1248,(R u107 Z2091 107),(R u125 Z3208 125)⟩,⟨⟨Z599,(R Z4161 u117 117),Z599,Z599⟩,Z1430,Z2307,Z3633⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z1630 u31 31) u64 64),(R Z2618 u59 59),Z3903⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),(R u98 Z1948 98),(R u125 Z2957 125)⟩,⟨⟨(R u65 Z441 65),Z4098,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),(R u98 Z2154 98),Z3339⟩,⟨Z630,(R (R Z1469 u31 31) u61 61),Z2344,Z3741⟩,⟨Z789,(R u34 Z1714 34),Z2679,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3946,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z903 82),(R u107 Z1792 107),Z2755⟩,⟨⟨Z315,(R Z4045 u117 117),Z315,Z315⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2026,Z3016⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3489⟩,⟨Z666,Z1516,Z2380,Z3833⟩⟩,⟨⟨⟨Z160,Z3965,Z160,Z160⟩,(R u87 Z961 87),(R u98 Z1841 98),Z2859⟩,⟨⟨(R u87 Z345 87),Z4063,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u87 Z1218 87),Z2054,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z555,Z4148,Z555,Z555⟩,Z1403,Z2266,Z3593⟩,⟨(R Z718 u80 80),Z1545,(R u34 (R u18 Z2551 18) 34),Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3986,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1011 82),(R u34 Z1906 34),Z2912⟩,⟨⟨(R Z404 u80 80),Z4083,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1262,(R u107 Z2102 107),(R u125 Z3213 125)⟩,⟨⟨Z607,Z4165,Z607,Z607⟩,Z1437,(R u125 Z2321 125),Z3641⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1654 u95 95) u128 128),Z2636,Z3908⟩⟩,⟨⟨⟨Z275,Z4010,Z275,Z275⟩,(R u82 Z1103 82),(R u55 Z1961 55),Z2968⟩,⟨⟨(R u65 Z449 65),Z4102,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R u98 Z2161 98),Z3412⟩,⟨Z645,(R u125 Z1480 125),Z2358,Z3760⟩,⟨Z793,(R u98 Z1732 98),Z2690,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3951,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z910 82),(R u34 Z1812 34),Z2795⟩,⟨⟨Z330,Z4049,Z330,Z330⟩,Z1182,Z2039,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z539,Z4135,Z539,Z539⟩,Z1370,(R u107 Z2250 107),Z3498⟩,⟨Z670,Z1528,(R (R Z2459 u47 47) u64 64),Z3848⟩⟩,⟨⟨⟨Z175,Z3969,Z175,Z175⟩,(R u18 Z971 18),Z1860,(R u55 Z2866 55)⟩,⟨⟨Z380,Z4067,Z380,Z380⟩,Z1225,Z2059,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z559,(R Z4153 u117 117),Z559,Z559⟩,Z1413,Z2275,Z3613⟩,⟨Z722,Z1549,(R u98 (R u82 Z2577 82) 98),Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3992,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1043,(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4089,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1273,Z2117,Z3318⟩,⟨(R Z614 u80 80),Z1441,Z2330,Z3684⟩,⟨Z781,Z1659,(R (R Z2645 u119 119) u123 123),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z282,Z4014,Z282,Z282⟩,(R u82 Z1113 82),Z1985,Z2990⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,(R u82 Z1325 82),(R u107 Z2200 107),Z3437⟩,⟨Z650,(R u125 Z1493 125),Z2365,Z3765⟩,⟨Z797,(R u98 Z1739 98),Z2696,Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
