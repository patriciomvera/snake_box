import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089971177462849682) (lf 138553297830044) (lf 100066027552796)) (node (lf 14161191059) (lf 846779546229620890) (lf 1071985919098699946) (lf 138553901154406)) (node (lf 121508719730843) (lf 118211393151111) (lf 133605898215603) (lf 121508719730843)) (node (lf 15637749897) (lf 1728595) (lf 139104664527037) (lf 15637749897))) (node (node (lf 92919001325703) (lf 4353710855362368127014) (lf 4353927054535982596134) (lf 131953610063926)) (node (lf 10268893331) (lf 139100906021045) (lf 1080994218401956012) (lf 10268893331)) (node (lf 14966513807) (lf 1663051) (lf 139104933028021) (lf 14966513807)) (node (lf 12684992683) (lf 14832836821) (lf 974943) (lf 12684992683))) (node (node (lf 15944059559947) (lf 31339772715033) (lf 1071984270166769830) (lf 1572928)) (node (lf 7896026202252887867526) (lf 532543) (lf 16175194319) (lf 7896026202252887867526)) (node (lf 12953329817) (lf 15906611405) (lf 2039929) (lf 12953329817)) (node (lf 7583703057) (lf 122609976631447) (lf 3350935) (lf 7583703057))) (node (node (lf 13892706439) (lf 136901614280857) (lf 1117024664621220008) (lf 126458199326806)) (node (lf 32437539397651) (lf 106115489988768) (lf 1085498367919587536) (lf 32437539397651)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 8389615723) (lf 127005875314855)) (node (lf 1466419) (lf 136903761928345) (lf 105562780467216) (lf 1466419)))) (node (node (node (lf 9799024774) (lf 7852204085) (lf 6376054863) (lf 1277980)) (node (lf 12013756563) (lf 846779546229620890) (lf 139104396091627) (lf 138554169589866)) (node (lf 8117288054694580748428) (lf 1035941177416278150) (lf 1099011914909499570) (lf 8117288054694580748428)) (node (lf 7181017131) (lf 133605092925651) (lf 139104597278908) (lf 7181017131))) (node (node (lf 900812294652502150) (lf 101717107957927) (lf 128108608643271) (lf 105565599039546)) (node (lf 12282175639) (lf 106115557138589) (lf 7584211051) (lf 12282175639)) (node (lf 122056529363086) (lf 113813212455051) (lf 1135041812513849524) (lf 122056529363086)) (node (lf 15906250925) (lf 14832803989) (lf 778303) (lf 15906250925))) (node (node (lf 95118293049483) (lf 66524816023577) (lf 62129454243913) (lf 133053792796736)) (node (lf 101715094462613) (lf 1581121) (lf 1080995317913796814) (lf 101715094462613)) (node (lf 106113677861009) (lf 4058707078566841499718) (lf 4722911483302723125304) (lf 106113677861009)) (node (lf 106114751766673) (lf 999917878962077846) (lf 3326259) (lf 106114751766673))) (node (node (lf 97317584773263) (lf 136901614182553) (lf 4501501009324950503466) (lf 136353804124246)) (node (lf 12550643867) (lf 1745097) (lf 1085497268139327664) (lf 12550643867)) (node (lf 126455112851590) (lf 62127843434513) (lf 1007731) (lf 126455112851590)) (node (lf 63225610002451) (lf 549490837760393290) (lf 128652524994576) (lf 63225610002451)))) (node (node (node (lf 10134610055) (lf 16443154611) (lf 1859683) (lf 138548935098396)) (node (lf 15944596496403) (lf 68723839311931) (lf 139104127639725) (lf 136355683172466)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 13724918087124272185396) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 117661972979858) (lf 1056887) (lf 102815948431499))) (node (node (lf 13624254603) (lf 101167352135830) (lf 128108608413863) (lf 126456320278586)) (node (lf 118209782161559) (lf 139101174472861) (lf 7449960551) (lf 118209782161559)) (node (lf 18143888220177) (lf 1679437) (lf 8121147479) (lf 18143888220177)) (node (lf 8707709976289488486540) (lf 4353854988144777773078) (lf 8658067577) (lf 8707709976289488486540))) (node (node (lf 5301739535) (lf 106115288719529) (lf 136904835915977) (lf 1687630)) (node (lf 119309428072601) (lf 4722659250934043246624) (lf 4722875450107657584688) (lf 119309428072601)) (node (lf 1482921) (lf 114912858300615) (lf 136904835801273) (lf 1482921)) (node (lf 132504104607913) (lf 48934106505241) (lf 3342661) (lf 132504104607913))) (node (node (lf 7674638256168252850316) (lf 1531963) (lf 130307900334283) (lf 1966192)) (node (lf 12550627467) (lf 47834058006599) (lf 64329148424243) (lf 12550627467)) (node (lf 12416524455) (lf 114912858284177) (lf 1007675) (lf 12416524455)) (node (lf 133602945179827) (lf 1810525) (lf 138548129792016) (lf 133602945179827)))) (node (node (node (lf 13355901063) (lf 12685058197) (lf 16242229475) (lf 117659958689846)) (node (lf 954862087250813074) (lf 106115557187757) (lf 132507057627309) (lf 954862087250813074)) (node (lf 10805764239) (lf 15638077641) (lf 136905641320629) (lf 10805764239)) (node (lf 128655344107691) (lf 7852433491) (lf 1007735) (lf 128655344107691))) (node (node (lf 11476885643) (lf 1515577) (lf 131407143297191) (lf 136351925076026)) (node (lf 12282159239) (lf 9298010295745849426076) (lf 909415) (lf 12282159239)) (node (lf 10805813401) (lf 15906480331) (lf 7986896951) (lf 10805813401)) (node (lf 495430046690099214) (lf 119311441748119) (lf 8658034753) (lf 495430046690099214))) (node (node (lf 9731956871) (lf 136901614297257) (lf 132506789159081) (lf 133054732320846)) (node (lf 7969822190145161576596) (lf 106115288670369) (lf 132507192074417) (lf 7969822190145161576596)) (node (lf 3691323431) (lf 131405532684431) (lf 1121530463204868280) (lf 3691323431)) (node (lf 1080969475564863656) (lf 136903762043081) (lf 3342709) (lf 1080969475564863656))) (node (node (lf 3025491222364862709779) (lf 4501284809600976371738) (lf 1071986469458690250) (lf 128658296356966)) (node (lf 103914654638235) (lf 118211393167559) (lf 4501537041969656250418) (lf 103914654638235)) (node (lf 11879653513) (lf 941365585509941392) (lf 4722929499901061201980) (lf 11879653513)) (node (lf 133602945163411) (lf 139103053652125) (lf 1245208) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 1089973376486105234) (lf 1826911) (lf 102265050841116)) (node (lf 10403111059) (lf 103366643826858) (lf 1941613) (lf 131957099724906)) (node (lf 121508719763613) (lf 127007486173319) (lf 134156727894226) (lf 121508719763613)) (node (lf 8560118009301034123400) (lf 5839167571) (lf 139104664395965) (lf 8560118009301034123400))) (node (node (lf 110512261177481) (lf 4353710855362368126998) (lf 4353927054535982366758) (lf 133053121708086)) (node (lf 100615582834835) (lf 103916399599773) (lf 1135037413930401964) (lf 100615582834835)) (node (lf 87971266216078) (lf 5302231115) (lf 136905641074869) (lf 87971266216078)) (node (lf 15906218155) (lf 16443449557) (lf 974911) (lf 15906218155))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 1071983720075411622) (lf 126456722931776)) (node (lf 1253401) (lf 4228341815) (lf 16040943847) (lf 1253401)) (node (lf 12953329809) (lf 14832738445) (lf 4722911483303528562776) (lf 12953329809)) (node (lf 62126769446957) (lf 999917878962176198) (lf 3178789) (lf 62126769446957))) (node (node (lf 927820697673220230) (lf 106115288604825) (lf 1925227) (lf 128657222615126)) (node (lf 3959660571) (lf 106115221553312) (lf 1085498367919587504) (lf 3959660571)) (node (lf 127004935774343) (lf 8781650092016033906830) (lf 1024123) (lf 127004935774343)) (node (lf 63225610018867) (lf 1117012018962530504) (lf 117657408552976) (lf 63225610018867)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 14967038159) (lf 126454307012636)) (node (lf 14161240211) (lf 102816283967642) (lf 132507057873101) (lf 133057014022256)) (node (lf 8117414157133615939732) (lf 1035945575462789254) (lf 133605831098546) (lf 8117414157133615939732)) (node (lf 3959775243) (lf 118211795902611) (lf 139104060407996) (lf 3959775243))) (node (node (lf 900812294652559497) (lf 101717107957911) (lf 128108608643239) (lf 113262180548666)) (node (lf 14429659287) (lf 139101174472885) (lf 7584211047) (lf 14429659287)) (node (lf 122056529330318) (lf 129206509461643) (lf 1135043461982617780) (lf 122056529330318)) (node (lf 12684992653) (lf 16443416725) (lf 4722915986902753198142) (lf 12684992653))) (node (node (lf 95118293082253) (lf 106115288719541) (lf 136905372803303) (lf 136352327729216)) (node (lf 101715631349911) (lf 4722659250934311747632) (lf 1974385) (lf 101715631349911)) (node (lf 864779649611399312) (lf 4058707078566841499662) (lf 136905641238745) (lf 864779649611399312)) (node (lf 132504104607917) (lf 999917328870719638) (lf 3350935) (lf 132504104607917))) (node (node (lf 114909770817679) (lf 7084382990303170461848) (lf 4501501008774590709802) (lf 138552827412566)) (node (lf 102814874558611) (lf 1745101) (lf 1990771) (lf 102814874558611)) (node (lf 126456052375686) (lf 132505178595533) (lf 8255332411) (lf 126456052375686)) (node (lf 11289920813158069854226) (lf 549490837760393242) (lf 131951059927056) (lf 11289920813158069854226)))) (node (node (node (lf 11208351879) (lf 12685090997) (lf 63229100089443) (lf 102266795671606)) (node (lf 29139004497941) (lf 68723570860061) (lf 130307900154029) (lf 138554706460786)) (node (lf 10805797015) (lf 15638012103) (lf 13724936101522781667380) (lf 10805797015)) (node (lf 129205167038635) (lf 1089988771796639890) (lf 1056879) (lf 129205167038635))) (node (node (lf 10403045515) (lf 828762948696850582) (lf 131407143526599) (lf 128655343566906)) (node (lf 12282159251) (lf 139100905906333) (lf 7449960527) (lf 12282159251)) (node (lf 35736342732825) (lf 7315529805) (lf 8121147447) (lf 35736342732825)) (node (lf 495430047092785190) (lf 4353854988144777674774) (lf 8658067569) (lf 495430047092785190))) (node (node (lf 5301723143) (lf 106115288719513) (lf 136904835915945) (lf 126457662455886)) (node (lf 119309428007049) (lf 106115557171377) (lf 132507192107241) (lf 119309428007049)) (node (lf 1482925) (lf 122609573945543) (lf 136905574121688) (lf 1482925)) (node (lf 132503030800529) (lf 66526426882073) (lf 3318163) (lf 132503030800529))) (node (node (lf 7674638256168252850312) (lf 4501284810151336230954) (lf 130307900334251) (lf 1982578)) (node (lf 837755303000948874) (lf 56630151028807) (lf 4501537042520553046098) (lf 837755303000948874)) (node (lf 11342766217) (lf 132505178579089) (lf 2072701) (lf 11342766217)) (node (lf 133603213615283) (lf 8389369885) (lf 100065759117336) (lf 133603213615283)))) (node (node (node (lf 13356032135) (lf 16443220149) (lf 16242262243) (lf 1490998)) (node (lf 954862087519248530) (lf 106115557187741) (lf 139104127393965) (lf 954862087519248530)) (node (lf 14966595735) (lf 14027399305) (lf 139104664576213) (lf 14966595735)) (node (lf 128654404575370) (lf 14564368595) (lf 1007711) (lf 128654404575370))) (node (node (lf 13624369291) (lf 31339772813337) (lf 1071984270166999238) (lf 138550948364346)) (node (lf 14429642887) (lf 9298023808193998979228) (lf 909391) (lf 14429642887)) (node (lf 10805813393) (lf 14832771277) (lf 7986798679) (lf 10805813393)) (node (lf 1450033) (lf 122610110881991) (lf 8657969217) (lf 1450033))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 136904835670185) (lf 136353267253326)) (node (lf 7969822190145161576584) (lf 869298094524989600) (lf 132507191877809) (lf 7969822190145161576584)) (node (lf 3691307015) (lf 8191291231262545068174) (lf 136904768684216) (lf 3691307015)) (node (lf 1080961228892078224) (lf 119311441666201) (lf 3187075) (lf 1080961228892078224))) (node (node (lf 10134659219) (lf 103916399648939) (lf 1071986469458690218) (lf 131956831289446)) (node (lf 121506840682651) (lf 127008023060679) (lf 134706483716307) (lf 121506840682651)) (node (lf 15637815465) (lf 1080978823360118928) (lf 4722929499900524331068) (lf 15637815465)) (node (lf 133603213598867) (lf 138553297895628) (lf 131951596797976) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 1482805) (lf 778327) (lf 105563585773596)) (node (lf 12013723795) (lf 103366643826842) (lf 68727060930667) (lf 133056611369066)) (node (lf 103914386137229) (lf 127008023044231) (lf 134156727894194) (lf 103914386137229)) (node (lf 1400875) (lf 7718232147) (lf 139104597410012) (lf 1400875))) (node (node (lf 900803498022609030) (lf 4353710855362368028694) (lf 4353927053985891008550) (lf 136351656640566)) (node (lf 118207768879251) (lf 139100906021037) (lf 1135039063399170220) (lf 118207768879251)) (node (lf 999887088542466190) (lf 7181295691) (lf 1135043461982863540) (lf 999887088542466190)) (node (lf 12685025453) (lf 14564368533) (lf 909407) (lf 12685025453))) (node (node (lf 86321394720907) (lf 35737953542169) (lf 1908841) (lf 128655746220096)) (node (lf 31337759285257) (lf 516155) (lf 16040943823) (lf 31337759285257)) (node (lf 106113677893785) (lf 8707854109071898132620) (lf 4722911483303528562744) (lf 106113677893785)) (node (lf 62126769446953) (lf 999917878962176150) (lf 3309861) (lf 62126769446953))) (node (node (lf 2951695242168969052168) (lf 136902151184553) (lf 4501501009324950700106) (lf 131955757547606)) (node (lf 10537361555) (lf 178126521466952) (lf 1085498367919390896) (lf 10537361555)) (node (lf 127005875298439) (lf 1712209) (lf 8389615675) (lf 127005875298439)) (node (lf 32439284424723) (lf 977398781112287384) (lf 1179664) (lf 32439284424723)))) (node (node (node (lf 9597689991) (lf 12685058227) (lf 1827031) (lf 131951865233436)) (node (lf 14161436819) (lf 1548349) (lf 132507057873069) (lf 136355548954736)) (node (lf 8117414157133615939724) (lf 3837319128084159971336) (lf 2007157) (lf 8117414157133615939724)) (node (lf 7181131819) (lf 133605092909203) (lf 1139544861982818492) (lf 7181131819))) (node (node (lf 9597722763) (lf 100617327796375) (lf 131407277777095) (lf 117660227125306)) (node (lf 100615582834823) (lf 106115557073053) (lf 7584211023) (lf 100615582834823)) (node (lf 122056126677134) (lf 113263389532298) (lf 8121147507) (lf 122056126677134)) (node (lf 15906349229) (lf 1761367) (lf 1958111) (lf 15906349229))) (node (node (lf 1171471) (lf 101717107974297) (lf 132506789404873) (lf 138551351017536)) (node (lf 119307817394327) (lf 4722659250934311747616) (lf 4722875450107926216752) (lf 119307817394327)) (node (lf 160532187676712) (lf 4058707078566841466894) (lf 136905641238713) (lf 160532187676712)) (node (lf 132503030833297) (lf 1777753) (lf 3178821) (lf 132503030833297))) (node (node (lf 6493974569610265067656) (lf 9150418326558640242840) (lf 131407546245347) (lf 1884262)) (node (lf 102814874558603) (lf 14228750536) (lf 65428794531939) (lf 102814874558603)) (node (lf 1384489) (lf 114912858316945) (lf 1007723) (lf 1384489)) (node (lf 102816619602099) (lf 549490837760327706) (lf 133050571571216) (lf 102816619602099)))) (node (node (node (lf 13355835527) (lf 12416622741) (lf 133606435250403) (lf 105565330604086)) (node (lf 46731190542357) (lf 68723839311901) (lf 139104396091597) (lf 138555109113976)) (node (lf 10805797007) (lf 13490512009) (lf 139104933028083) (lf 10805797007)) (node (lf 129205167022219) (lf 133055135768722) (lf 1056863) (lf 129205167022219))) (node (node (lf 11476787339) (lf 101167352037526) (lf 131407143526567) (lf 131953878499386)) (node (lf 14429642899) (lf 7084401006900703232156) (lf 909419) (lf 14429642899)) (node (lf 35736342732817) (lf 14027432139) (lf 7986896999) (lf 35736342732817)) (node (lf 495430047092785166) (lf 122610110882003) (lf 8658067521) (lf 495430047092785166))) (node (node (lf 9731956875) (lf 136902151184567) (lf 136905372803273) (lf 128656685744206)) (node (lf 6789122479188201341064) (lf 106115557171361) (lf 132507192107217) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 114912858267791) (lf 136905574121656) (lf 12081004712)) (node (lf 132504104607889) (lf 136903762043093) (lf 3342701) (lf 132504104607889))) (node (node (lf 7674638256168252833928) (lf 4501284810151336230938) (lf 131407411962027) (lf 2031736)) (node (lf 3394471143134332141588) (lf 56630687948871) (lf 4501537042520553046066) (lf 3394471143134332141588)) (node (lf 15637749927) (lf 132505178546321) (lf 4722929499901061333084) (lf 15637749927)) (node (lf 102816619585683) (lf 68725718556701) (lf 102264782405656) (lf 102816619585683)))) (node (node (node (lf 7305658333200028598407) (lf 9002857885867424759956) (lf 1892455) (lf 126456051843126)) (node (lf 1237015) (lf 139101174472891) (lf 1135039063399416012) (lf 1237015)) (node (lf 14966546583) (lf 15638143177) (lf 139104664576181) (lf 14966546583)) (node (lf 1417261) (lf 14832804051) (lf 1007679) (lf 1417261))) (node (node (lf 13624500363) (lf 35737953558553) (lf 1071984270166999206) (lf 113262583201856)) (node (lf 14429905047) (lf 4362592315) (lf 16175194347) (lf 14429905047)) (node (lf 12953329821) (lf 15906513101) (lf 7986798647) (lf 12953329821)) (node (lf 4362477585) (lf 122610110881943) (lf 3162371) (lf 4362477585))) (node (node (lf 13892722831) (lf 106115288703129) (lf 1080992019110232232) (lf 138552290541646)) (node (lf 7969822190145161560200) (lf 106115490054320) (lf 132507057856721) (lf 7969822190145161560200)) (node (lf 6912663591) (lf 8781587041621250719886) (lf 1121530463204868280) (lf 6912663591)) (node (lf 1080969475564863632) (lf 136903762043033) (lf 100065222246416) (lf 1080969475564863632))) (node (node (lf 10403094675) (lf 103916399648923) (lf 1071986469458493610) (lf 133056342933606)) (node (lf 103914386186389) (lf 118210990497927) (lf 134706483716275) (lf 103914386186389)) (node (lf 12416524425) (lf 1080978823360086160) (lf 4612235521360850026556) (lf 12416524425)) (node (lf 837769598330101906) (lf 121510263619740) (lf 136349643374616) (lf 837769598330101906))))) (node (node (node (node (lf 1204363) (lf 7852171315) (lf 778319) (lf 117658213859356)) (node (lf 14161207443) (lf 103366643761306) (lf 13429788193594314162220) (lf 136355146301546)) (node (lf 6936696433977169445004) (lf 963883583378350214) (lf 134156727763122) (lf 6936696433977169445004)) (node (lf 3959791659) (lf 5839151123) (lf 139104597409980) (lf 3959791659))) (node (node (lf 900812294115631238) (lf 4353710854812276670486) (lf 131407277777123) (lf 138550679928886)) (node (lf 10268893319) (lf 139100906021021) (lf 1957999) (lf 10268893319)) (node (lf 122056529363094) (lf 5302214667) (lf 1117027414004367540) (lf 122056529363094)) (node (lf 11879686285) (lf 16443482325) (lf 909375) (lf 11879686285))) (node (node (lf 95117487743115) (lf 35737953443865) (lf 66528037642343) (lf 131954281152576)) (node (lf 48932092911641) (lf 516151) (lf 16040911055) (lf 48932092911641)) (node (lf 106113677893777) (lf 1695823) (lf 4722911483303528431672) (lf 106113677893777)) (node (lf 62126769446929) (lf 972895731106496662) (lf 3326245) (lf 62126769446929))) (node (node (lf 97316511015049) (lf 136902151184537) (lf 4501501009324950700074) (lf 133055269191766)) (node (lf 10537361547) (lf 1679561) (lf 1085498367650955440) (lf 10537361547)) (node (lf 100066833784966) (lf 62127843434569) (lf 8255332459) (lf 100066833784966)) (node (lf 63225878470707) (lf 1117012018828214424) (lf 126453501706256) (lf 63225878470707)))) (node (node (node (lf 11208302727) (lf 12148170901) (lf 1827023) (lf 136349911810076)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 139104127639757) (lf 138554572243056)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 68727597867123) (lf 8117414155484147122316)) (node (lf 7181000715) (lf 133055269994707) (lf 1056891) (lf 7181000715))) (node (node (lf 10403029131) (lf 101167352135846) (lf 131407277777063) (lf 1523770)) (node (lf 118207768879239) (lf 139101174472877) (lf 925807) (lf 118207768879239)) (node (lf 1318945) (lf 128656552321162) (lf 8121147495) (lf 1318945)) (node (lf 15906218125) (lf 4353854988144777773126) (lf 1949918) (lf 15906218125))) (node (node (lf 1140973575) (lf 136901614297269) (lf 132506789404841) (lf 117661569302606)) (node (lf 101715094462601) (lf 4722659250934311682080) (lf 4722875450107926020144) (lf 101715094462601)) (node (lf 1417385) (lf 4058707078016750108686) (lf 136905641107641) (lf 1417385)) (node (lf 106114751733905) (lf 48934106603545) (lf 3293509) (lf 106114751733905))) (node (node (lf 7674638247921714299016) (lf 9150449853405299277976) (lf 131407546245291) (lf 1917034)) (node (lf 12550627475) (lf 1630279) (lf 64329148555315) (lf 12550627475)) (node (lf 11879653543) (lf 132505178595529) (lf 8255266875) (lf 11879653543)) (node (lf 100617462112403) (lf 549489737577611290) (lf 136349106503696) (lf 100617462112403)))) (node (node (node (lf 11208417415) (lf 16443187381) (lf 15705358563) (lf 113261912113206)) (node (lf 954848893111279762) (lf 106115557187765) (lf 139104396091565) (lf 954848893111279762)) (node (lf 14966595739) (lf 14564335817) (lf 136905641320661) (lf 14966595739)) (node (lf 102266125508746) (lf 133055269986450) (lf 1056831) (lf 102266125508746))) (node (node (lf 13624270987) (lf 100617260679318) (lf 127008828350631) (lf 133053390143546)) (node (lf 118209782145171) (lf 9298023808194401697964) (lf 7449927759) (lf 118209782145171)) (node (lf 35736342700049) (lf 14832738507) (lf 7986896983) (lf 35736342700049)) (node (lf 495430047092752398) (lf 119311441748167) (lf 8658034801) (lf 495430047092752398))) (node (node (lf 113809185431691) (lf 101717107875993) (lf 136905372803241) (lf 131955220676686)) (node (lf 7969714099905612644488) (lf 106115557105825) (lf 132507192107185) (lf 7969714099905612644488)) (node (lf 1368103) (lf 113813078204559) (lf 136905573990584) (lf 1368103)) (node (lf 864788446778294416) (lf 119311441764505) (lf 3309941) (lf 864788446778294416))) (node (node (lf 5570453523) (lf 4501284810151336165402) (lf 129207851638955) (lf 2064508)) (node (lf 3394471143134332141580) (lf 47834057990151) (lf 4501537042520552914994) (lf 3394471143134332141580)) (node (lf 12416589993) (lf 1080978823360118984) (lf 4722929499901061333052) (lf 12416589993)) (node (lf 133603213631667) (lf 139103053717661) (lf 105563317338136) (lf 133603213631667)))) (node (node (node (lf 13745036271623) (lf 1499191) (lf 4353927054535982596166) (lf 128655075131446)) (node (lf 47832447000599) (lf 103916399665309) (lf 1135039063399415980) (lf 47832447000599)) (node (lf 14966546575) (lf 15638012041) (lf 139104933028053) (lf 14966546575)) (node (lf 11879686315) (lf 16443416787) (lf 974959) (lf 11879686315))) (node (node (lf 7453250302387237781643) (lf 66524816023607) (lf 1044962122311188646) (lf 117660629778496)) (node (lf 118209782145159) (lf 4362592311) (lf 16175194343) (lf 118209782145159)) (node (lf 10805780625) (lf 14027432077) (lf 7986667575) (lf 10805780625)) (node (lf 7583834161) (lf 119311441649815) (lf 3293443) (lf 7583834161))) (node (node (lf 13892706443) (lf 136902151184565) (lf 1117020816129196200) (lf 1753174)) (node (lf 1269787) (lf 106115490054304) (lf 132507057856689) (lf 1269787)) (node (lf 100616656707719) (lf 8781650092566125297806) (lf 8389615731) (lf 100616656707719)) (node (lf 1080969475564830864) (lf 136903762026649) (lf 102264245534736) (lf 1080969475564830864))) (node (node (lf 12013707411) (lf 102816351084699) (lf 1062978719843958954) (lf 136354877866086)) (node (lf 121506572230805) (lf 127008023109831) (lf 134706483585203) (lf 121506572230805)) (node (lf 15637881001) (lf 1080978823225868432) (lf 139104664527069) (lf 15637881001)) (node (lf 1089973376620331187) (lf 138553297895580) (lf 138548666662936) (lf 1089973376620331187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x178234bc1c10bc9 0x194a2f0c1c1037e 0xbb234cc4ab095a 0x12bc33d469b862e) (w 0x6f4168469d8972 0x1a860ae84248d3f 0x1a8e33684470ce9 0x10ea352c31707cd)) (q (w 0xf6c17646a7882a 0x1aae2b885aa8d53 0x8dc356c1710461 0x1ac611c82308d5f) (w 0x1a6a359c17508c1 0xbb235ac361066a 0x6ca1b6c36d06e2 0x7dc141437182ba))) (q (q (w 0x1ae60df82d08d6f 0x184a35dc0af0791 0x198235ec2bd057e 0x19ea35fc52f0a62) (w 0x19a2360c4a90962 0x1afe35f867f0a76 0x1892361c4050cbd 0x1862362c5310a7e)) (q (w 0x1b1e36286690a66 0x187235ac6b506c5 0x19fa364c52f0a66 0x1b2636486250a7a) (w 0x22365c18d0369 0x2f409646cd83f6 0x1b4614882ca8d9f 0xf22369c2170a55)))) (q (q (q (w 0x152236ac30f062e 0x82c0fe46d7888e 0x6840d185868db3 0x1b7624484e08db7) (w 0x141a36fc3dd0ab5 0x9740aa46e18a2a 0x1b96055812a8dc7 0xb8a373c2bd059d)) (q (w 0x158c31d46e983a2 0x1bb62da86768dd7 0xb7c17181a50571 0x162c0d482e08ddf) (w 0x98c37146f1855e 0x1aa61eb86a88de7 0x1bd6004805f0ca1 0x1a5237bc2390449))) (q (q (w 0x89a37cc66b0a62 0x14fc30a46fb83ce 0x5d40aa46fd8c7e 0x190411f86748dff) (w 0x14c433a47018c36 0x96c11847038cbe 0x1c1e02f81288e0b 0xa64379470981e2)) (q (w 0xb1c309470b8c26 0x1c3e2af85788e1b 0x18e2388c26302a9 0x171a389c62d0a62) (w 0x49a2e0c14d0b82 0x1c5607785c78142 0xa0a38bc5150aad 0x1c6614c82dd033e))))) (q (q (q (q (w 0x155c2ad85190dfd 0x1c6e14e82848dff 0x1c7614280390505 0x185238fc0350515) (w 0x192a390c2c1058e 0x19d2391c6150a66 0x1c9e30d87258a66 0x192631f85370c91)) (q (w 0x1412394c4a70b5d 0x105423d472b8a2a 0x16d42d8864a8e5b 0x1cc61c283ea8e5f) (w 0x192a399c5150aa5 0x198239ac5b70b76 0x19d239bc6650896 0x16dc33a47398b62))) (q (q (w 0x1cf624a84e48e77 0x1cfe32085b90ce9 0xabc3a0c1cb05c1 0x15b42b886328e87) (w 0x1d1e1c2867c8e8b 0x1846148828f0c21 0x182a3a4c55f0b55 0x26a305c631051e)) (q (w 0x1d2e03e83a901fe 0x26a3a6c4130cdd 0xe2c1e2420f841e 0x117a3a7c3d70717) (w 0x1d4627284e30632 0x1d4e25884ab0d05 0x1d5629d85350ccd 0xa0a39dc73b0ce1)))) (q (q (q (w 0x8c23abc29703da 0x139a3acc0a303ea 0xdfa3adc317063a 0xd841b18317066a) (w 0x12bc25a86828ebb 0xec23e841a8ebf 0x1d8e25a866e8ec3 0x1d9630483f30ced)) (q (w 0x1d9e0d081ad08f9 0xdfe17482eb06fd 0xb323b4c09f0449 0x63413b476b852a) (w 0x54c136476d8526 0xf4c2a3476f829e 0x1dce0f382748ee3 0x128a3bac48508cd))) (q (q (w 0x1dde27384e3067a 0x4e4093477982fe 0x7d4142477b8156 0x1dfe0bb81d68efb) (w 0x13d23c0c38109e5 0x78427a478383ce 0x1e1e14982768f0b 0x1e2610582130509)) (q (w 0x66a3c5c18d0371 0x1e36142828b0342 0x16f23c7c4070ca1 0x42e185bd8bb6) (w 0x6240c785c3829a 0x176e1d2809a831f 0x15ea3c8c2930e1d 0x90c112457b890a)))))) (q (q (q (q (q (w 0x1e5611e82248f27 0x8923cbc1e10445 0x8fc2fe479982ae 0xdbc17645fd847a) (w 0x1e76030812a8f37 0x1e7e01c803b0901 0x1c0412181410bf1 0x12023d0c675043e)) (q (w 0xb423d1c035006e 0x122423d47a5847e 0x1ea60ae82208f4f 0x6d23d5c1e70441) (w 0x1a5c0da47ad809a 0x1ec61d185268f5f 0x8923d9c15d036d 0x86c2c247b5813a))) (q (q (w 0x104c35047b78b16 0x1eee24184648f73 0x1bd23dec25105b9 0x1efe3c7834700c2) (w 0x162a3e0c0ef0c5d 0x27c11147c3874e 0x1f1e04f85f88f8b 0x17aa3e4c29d0b11)) (q (w 0x6ca3e5c1bf037a 0x90c32547cd831a 0x1f3e20185ae8c97 0x5a23e8c485099d) (w 0xbfc1b146ad8d5a 0xa4c30247d3898e 0x5c00d83ca8c0b 0x1f5e1d082ec8fab)))) (q (q (q (w 0x1f66009801b06b5 0xf123edc01b0791 0x5ec22f47dd8622 0x1e1a3efc4e109ca) (w 0xf2a3c3c5a90b36 0x16843c947e18602 0xc4417647938b52 0x1f960a7826e8fc7)) (q (w 0x14a23f3c39d05d9 0x1fa62a9855b042e 0x9e23c3c18d0f0d 0x143c2a247eb83c2) (w 0x77c0a781dc8a8b 0x77e0ae842083bb 0x79c27b47ed888a 0x1fc61a883c28fdf))) (q (q (w 0x15d4222850d0aa5 0x16942cd8595099a 0x1fce22384cc8aeb 0x9aa3c9c15d0f25) (w 0x5fc22e47f58416 0x156a3fbc5530aae 0x1ab411b47f982f6 0xb8c10982e08ff7)) (q (w 0x42de85cc8ffb 0x83416f45bd85ca 0x14aa2e6c6d903fa 0x9b23ffc5830436) (w 0x200617082df02ee 0x8da401c0550251 0x111c268480583ee 0x20260fb828a900f))))) (q (q (q (q (w 0xb7a405c299050d 0x15e2406c2e3034a 0xe8c2c2480f8a1a 0x204e28a85849023) (w 0xc1a011c02305d9 0xbac20048158622 0x1aa435d43ff87fe 0x205e1d385028803)) (q (w 0xb3240cc28f0dcd 0x154a40dc59d0b1e 0x155a40ec45b07b2 0xf2a40fc55302fe) (w 0xd0c03747dd8fba 0x130c39648218676 0x208e0fb850a8e5b 0x1cc2412c52d0b55))) (q (q (w 0xc9c2de47318ae2 0xc3c22043238646 0x16d43b543278632 0x84427f85268b7b) (w 0x209e1a084a28ed7 0x138a414c5bb0b55 0x1214232482b83a2 0x139a416c5610952)) (q (w 0x51416f482f8896 0x13840d488269063 0xc94235482789ce 0x84410d82829067) (w 0x102c17f83ca906b 0x20e625d85aa906f 0x141241dc52f0b55 0x784283483d83ee)))) (q (q (q (w 0x15409f8122907f 0x20fe286883e9083 0x10f2421c1951011 0xb8a422c161089e) (w 0x5bc0b44847839e 0x212e15882de9093 0x16aa2e8c5d105c9 0xac4418484d8aca)) (q (w 0x214626285ae909f 0x16aa429c05f0259 0x13742a948558ac6 0x216622b855490af) (w 0x60a42dc1950d99 0xbd41a4485d804a 0xa4c071827490bf 0xf0c00c83c490c3))) (q (q (w 0x21960bf82e290c7 0x29c095800d01ad 0x21a60e882dc90cf 0x21ae43183090785) (w 0x8c4436c01702d1 0x544436486f845e 0xeba436c22f0462 0x12f42d7487185ea)) (q (w 0x21d6128822e90e7 0x16ba43bc0870461 0x5c42ad48798986 0x10f243dc453087a) (w 0x141243ec45302c2 0xc1a43fc51903e2 0x10ec440c43d0036 0x221618184429107))))))) (q (q (q (q (q (q (w 0x1ace21d86b30885 0xfaa443c44b0aa5 0x14f42d5488981be 0x8c2446c5631117) (w 0x5d422e488f8a9e 0x141a449c55b1123 0xb9244ac51903e2 0x84429542e58b9e)) (q (w 0x150a2e7c5030a16 0x225e223852f0b6e 0xfb244cc37309c9 0x1f7a44dc57101c6) (w 0xf4196489d897a 0xb7244fc47b08f2 0xbfc1e148a182fe 0x229622584e09147))) (q (q (w 0x16b409380330255 0x22a6031812c914f 0x8ba455c23d05a1 0x16ba456c231002e) (w 0x9542ab48af881e 0x83e03f820e9163 0x19c23ffc3a70ffd 0x94c38548b38b76)) (q (w 0x296052874e8e17 0x1b423a7c40b0fc1 0x94c38642bd857a 0x1c362b2876c8da3) (w 0x16aa3b6c56307d1 0x16fc00047e18a7e 0x5362e2814c8003 0xb92000c5d30001)))) (q (q (q (w 0x172c2e442e58ba6 0x17161cf876a8b7f 0x1c3215ec5b50579 0xe43b045c9858a) (w 0x174e20287308b97 0x1c36258832510bd 0x1412398c22b0db1 0x4c11b4761811a)) (q (w 0x140c3b083908ed7 0x217e2b685aa8ec3 0x139245ac32507d1 0x4406048b78682) (w 0x8bc05c88489173 0xe40cd48bb8462 0x1404387fa917b 0x1c045878c917f))) (q (q (w 0x230e14886e69183 0x142a40bc39d102d 0x20b2462c505073e 0x12cc42f482d864a) (w 0x231e25f85ae90bf 0x128a464c4b30b55 0x232e27084e70352 0x1282466c4c70b5d)) (q (w 0xa12467c589035a 0x15842d548d181d2 0x235628b888691a7 0x235e05c80b30011) (w 0xe4246cc2ad05c1 0x59411a48db810e 0x237e01a819a91bb 0x141a470c5330b55))))) (q (q (q (q (w 0x1407948e38702 0x239e059823091cb 0x10ac11748e983f2 0x112c41348eb8aaa) (w 0x1ac60f086b0904f 0x16aa476c29d0b15 0xe341e548ef8ade 0x1db6192876c91e3)) (q (w 0x16aa278c4f107d5 0x13042d748f38a72 0x23de07183ea91eb 0x15a42bc84f110c1) (w 0xb7a278c0e30526 0xa9c2c448618de6 0x23ee2b4882491f3 0x13ca178c2f10645))) (q (q (w 0xe1443843238a1a 0x23f602c812a90e3 0x16aa47fc41308c9 0x12142bb49018ad6) (w 0x232629688c89207 0x5a23c8c3f30f21 0x6940ed490584a2 0xb82483c2e305be)) (q (w 0x1612484c1cb0532 0x242e28f88cf919e 0x13c2486c48d09c5 0x9440ed44f187e6) (w 0x22fe04688be921f 0xfa2488c21b0a4d 0x541e549138ad2 0x1614488858a922b)))) (q (q (q (w 0x245e19288fe9223 0x246620680ab0789 0x246e1fb83f905d9 0xfa248ec40d0b5d) (w 0x17042ea491f8702 0x20461d088108bab 0xf241e180870729 0x248e0ea82e09243)) (q (w 0x1382492c40d0791 0x138a493c313061e 0xf22494c4e50632 0x934118492b8156) (w 0x1aee18286ba925b 0x173a353c4c30d4d 0x105423c492f882a 0x144a499c4c31263))) (q (q (w 0x140a104c5490412 0x150a289c51b0712 0x2c41e442098412 0x24de28e8504926b) (w 0x12f436e493983e2 0x24ee28685048dbb 0x24f622183130879 0x24fe14582a50335)) (q (w 0xb324a0c29d050d 0x1b4c43649438472 0xcdc44f486d8a56 0x161a498c4151262) (w 0xc141e4494589fa 0xa1c1068200928f 0xf0a4a5c28b1293 0xc7436e494d924e)))))) (q (q (q (q (q (w 0x1b34145494f862e 0x12244a7894c92a3 0x7cc282494d897a 0x13ec2c349538a3a) (w 0x654076828692ab 0x25564aa889e92af 0x23024acc0890461 0x67c45e48c1811a)) (q (w 0x64c252495b850a 0xa1a4aec48108f2 0x258614c895f8326 0x258e17482fb1241) (w 0xb9c25f844d1195 0x232e24a8910889b 0x24ea488c1f7045d 0x1ec04d493b8822))) (q (q (w 0xd2a03dc0db01ba 0x75417140dd864a 0x259e05d894692cb 0x59a4b4c25505b9) (w 0x12542c2496b8036 0x10f44b5843a92db 0x8d4105820292d7 0x2e40b2896f846e)) (q (w 0x209e25f882692e3 0x25ce17d83d90791 0xbb24bac45505d9 0x220a4bbc3d907aa) (w 0xbb24bcc43b0622 0xb8a4bdc3e107be 0xcec34d497d84ce 0x11543f4469b8742)))) (q (q (q (w 0x99c2ad47e985d2 0x1484127855492ff 0x1244152858a9303 0x148415085889307) (w 0xa1c0448200930b 0x10624c4c283130f 0x93c2ab498b8986 0x263e10d8528931b)) (q (w 0x114c4c8c2590ab5 0x265620688789327 0x138c4cbc1770ab5 0x266624484bd08ae) (w 0x266e2a8842b0469 0x10ea4cec0191029 0x14d4438499f8776 0x223e447850490e3))) (q (q (w 0xa0a4c6c5191319 0x25aa4d0c1f70326 0x247c28149a390f6 0x12640e684e8923f) (w 0x113618b844c934b 0x16224d3c4c90b5d 0x2b446e49a9835a 0x26ae0fb828491bb)) (q (w 0x26b628c81f30a0d 0x204c2c382a707f9 0x125c2c349af8a2a 0x26ce20887609363) (w 0x21ba4dac29905b9 0x4ec09449b783ee 0x5ec22e49b980ba 0x26f624582ec9377))))) (q (q (q (q (w 0x26fe26382ff0875 0x1fda291c5230aad 0x5a24e0c2e90a3e 0x161a4e1c4570896) (w 0x73427249c58922 0x156c12d89a2938f 0x242e48582ec9347 0xff2387c50f0e1d)) (q (w 0x7142e049c985d2 0xa7414141c38386 0x17060098166838b 0xb7a4e5c1bb0999) (w 0x95416f49cd828e 0x274619b87d6939f 0xf12195c32b06bd 0x204a1afc38d016e))) (q (q (w 0xdac3cd49d3873a 0x1e6e1c683c486d7 0x12244a7881105d9 0x27560bb84e6929f) (w 0x275e17382eb07c5 0xd8c4ecc03b0251 0x276e10681fc86c7 0x20aa4eec13d05c1)) (q (w 0x7ec14549df889e 0x1f9e19b87e693c3 0x268e2d6844b1345 0x1102013c067004d) (w 0xe524f1c1650606 0x20c41b49e58736 0xc7435949e78116 0xbac46549e98876)))) (q (q (q (w 0xb942eb82089197 0x175e20585ae8413 0xec24f5c2eb0941 0x1aa449549ed870a) (w 0x27be05981269257 0x155a4f8c1e1045d 0x1a6c2a949f38a42 0x38c2e949f58b0a)) (q (w 0x27de28e85888ba7 0x244a4fcc51d0b0d 0x9942ad49fb870a 0x27fe0d4858693fb) (w 0x14a2500c1bb05b9 0x28162aa8a038746 0x80a503c21b0aa9 0x282611782350166))) (q (q (w 0x4aa505c13d05bd 0x10442104a0d8152 0x284602e812a941f 0x4ac0bc8067120d) (w 0x1114268406781b6 0x285620a86b29427 0x285e00b80870011 0xf2250cc0bb0259)) (q (w 0x12cc30b4a1b8602 0x6140da4a1d8c3e 0x28861248624943f 0x1ad2511c4150901) (w 0x1d3c18083c90736 0x289e25487d0944b 0x15ea514c1950515 0x6fc167457b8ac2)))))))) (q (q (q (q (q (q (q (w 0x1cf61b9873c859f 0x28ae143820d0515 0x20da516c40f06c1 0x103c3944a2f871a) (w 0xe8c1cd85029463 0x28d615382869467 0xe4251bc4151465 0x8342c44a398736)) (q (w 0x28f620788509477 0x185a51fc58b0c4d 0x236a518ca310976 0x7cc14148db8736) (w 0x3c407780089483 0x11ec19c832c9487 0xb8a523c481148b 0x292e0e78a4984c6))) (q (q (w 0xaa4526c25d05bd 0x23660e488d8949f 0xa12528c2c50b55 0xaa416f4a5383f6) (w 0x25e418e82ec94ab 0x295e20a84c3146e 0x29660f985190a09 0x296e09580150791)) (q (w 0x247a52ec14305c5 0xa5c0aa491f8a1a 0xa0a530c29914bf 0x1392531c2870112) (w 0x287c1454a65834a 0x27b629b89ec943f 0xfb2533c0e30b91 0x7dc3394a69864a)))) (q (q (q (w 0x1c041ee85f894d7 0x5f40154a6d847a 0x6342334a6f81a6 0xc0402d835a94e3) (w 0x29ce20188f480b7 0x80253ac157036d 0xc8c2a94a778422 0x29ee12486b894f3)) (q (w 0xf223e7c4c70f9d 0x110a50bc3c3142e 0x4400447998f32 0x5743ca4a7d810a) (w 0x29fe0c6846a8f2b 0xde2540c6a309a1 0x4f43204a83866a 0x8f41664a858c12))) (q (q (w 0x2a1e14785a90b2a 0x22544c9e50791 0x3c43618a8b8176 0x100c09581290f82) (w 0x2140044a8d8c5e 0x140c10881fc951f 0x104c2124a918a16 0x2a5618883089527)) (q (w 0xd8a54bc3cb078a 0x5d40b3436380be 0x19ba0b3c43b0886 0xb8c0dd88510f9a) (w 0x2a343c785a50b52 0x2d437a86f70806 0x1b0c2d085a90176 0x2a660ae878f068e))))) (q (q (q (q (w 0x1a5c22284e70ce1 0x16a40db84230376 0x19ba54dc5a10b4a 0xd5454d4a9d831a) (w 0x22c1e582ef06b2 0x49c02687bf00ba 0x100c54c8a9b8256 0x2a660ae86c30f1e)) (q (w 0x2a6a54fc8510cdd 0x100c0ae8a99013a 0x49a54cc6c30f1e 0x4aa54dc0b513ce) (w 0x2a6c3df80090176 0x100c26382ff06c6 0x8da54dc6c30f1e 0x1840448231120a))) (q (q (w 0x2f409581270f7e 0x2a6c361878f0806 0x241454c861a920b 0x2a1a482ca9b0cda) (w 0x186c07386090266 0x2ac05e80090bf2 0x4ac0948a8d0176 0x190436184030f7e)) (q (w 0x4d440c4a87920a 0x179430481bd1033 0x49c02e87c101ca 0x100c54380b50256) (w 0x1904361878f0b2a 0x29b430d47c1920a 0x1d3c1cd83c8920b 0x16a41124a6d8602)))) (q (q (q (w 0x20643044a878b42 0x2a3654e862e9033 0x110254cc0b5024d 0xbfc2214a9b863a) (w 0x2a8e17784249543 0x59a543c15d150d 0x16945494aa585fe 0x8c2553c15d0b42)) (q (w 0x5a40a881710406 0x1fac3fd4aa992de 0x107406f859b0b52 0x24078862f031a) (w 0x19023f5c7c10226 0x1f0434b81bf0286 0x2ab61b8861a9557 0x16942d4818d0fd6))) (q (q (w 0x2aac00480f10c5e 0x100c42847eb8ce2 0x19b453987eb0cde 0x100c004803b0fa6) (w 0x1fae28586728fa7 0x19b42318aa7082e 0x10962088424954f 0x1fec30d8aa7153d)) (q (w 0x44c20183cb05de 0x279c044808b0f82 0xd041fe47d38fa6 0x9f4553c5890b0e) (w 0x230c5424aaf8a0a 0x1f0409785950f0e 0x29ec33a47879556 0x17e432085890a2a)))))) (q (q (q (q (q (w 0x4f407c80fb072a 0x4bc2d485950272 0x1e1c33b80f30f82 0x1400180df0c5e) (w 0x1314337874f14da 0x44c51284c10ce2 0x3e620187d30f82 0x143428a88970ce9)) (q (w 0x1e1e074866d155e 0xfbe2cd832107dd 0xfbc1ad8365144d 0xe543c386770eca) (w 0x19c455580f901d2 0x1304263866f082e 0xe041e68a25098a 0xc04536874f0792))) (q (q (w 0x37c08987d3000a 0x3e63e085950806 0x12143c985750ce9 0x2aac20188510cde) (w 0x1516351854487df 0xee430d83ef0bf1 0x4b404e80bd0156 0x1d9433b80f90806)) (q (w 0x15d63c9867487df 0x6cc0db804f031d 0x214433785a50b52 0x574555840303d2) (w 0x142a027c0bd0c36 0x13c3398851082e 0x78432081430bca 0x89c120823b047a)))) (q (q (q (w 0x186c2fc815d044a 0x100c04e80bd0156 0x10743e085a10b52 0x3e420183ef025a) (w 0x8ee22284cc809f 0x2a1c30d43ef8ab6 0x27420180f90d9e 0x190409e804e8b37)) (q (w 0x2ac2fc859b047a 0x3e4367861b0f82 0x100c07c812d0806 0x166e0df88aa809f) (w 0x186a210c4450841 0x1e1e20180f90d9e 0x1e4e1dc89c10729 0x16942018aa30785))) (q (q (w 0x1686209815d0b42 0xfc14e82af0331 0x1a6c19e833f0b16 0xefc4bb832906b6) (w 0xb541fe85888fa7 0x14543fb855705ce 0x22ae4e087c1027a 0x2d43c985a10ce5)) (q (w 0x13c3c3841d0996 0x118c2ba87d31156 0x107426580f90806 0x2742cd8641009e) (w 0x16542d4812f0f0e 0x17e42018a9f0f82 0x2d405d80090156 0x13e07c8403025a))))) (q (q (q (q (w 0x13e02787cf0cd9 0x108a07cc1bb0365 0x72c4da457582ba 0x13c53986708b2b) (w 0xc7418983c8809f 0x1e1e02881b68b43 0x9aa027c04f0f1d 0x155c40f821305aa)) (q (w 0x1f3e0c682728f27 0xf2c1e280151529 0x22ae0d684a48fa7 0x29ce554801312dd) (w 0xa1423785c50b0d 0x542214a7b850e 0x29d421f4a858026 0x1fec3d9861a950f))) (q (q (w 0x1794336808d0382 0x16942d486710f7e 0x1304030805d009a 0x1e3c1ac83cb098e) (w 0x1f0402781190806 0xa12027c4030b5e 0x1c06045a5927e 0x235c09640c18006)) (q (w 0x1f060ab81b28f7f 0x27c249fc1850f59 0x2e454749f182ae 0x141254ac235045e) (w 0x13c3614aa3882e 0x1b0e0ae866c809f 0x10f2555c5070ce5 0x1d6c4de4ab18896)))) (q (q (q (w 0x2ace189830a937b 0x4a2185c3110615 0x10c2e14ab581ce 0x145441e40418082) (w 0x170e22a84e08087 0x9ec0fe4ab78982 0x161c19b820d08fe 0x1d8255cc48f0b0a)) (q (w 0x140c0468ab912ee 0x2ae651985150a0a 0x55424882a50b0d 0x155c40f86d90416) (w 0x1414281808d1572 0xce42404ab98a2a 0xed43b04abb88f6 0x140c51985af157b))) (q (q (w 0x19b42d9888c957f 0x1342446c61b0cee 0x17840da4ac186d2 0x2b1605d88da9587) (w 0x5740dc804d025a 0x2b0c34e86210cf6 0x4b402c804d0d3a 0x16b43908503158a)) (q (w 0x216c13d82dd157e 0x5ec2a8818504fe 0xc7422e815103fa 0x2afe2828503011a) (w 0x186a446c88d0ce1 0xb1c30d46c38d86 0x2ae43c7888d1587 0xbb455d84c5094e))))))) (q (q (q (q (q (q (w 0x1d823c7ca33063a 0x2afc3c7488d9466 0x14f416387a88f1f 0x155411c861b0cda) (w 0x1e3e28281e10f1e 0x28cc2818abd10f1 0x5dc2aa478f8f1e 0x1e3c55e8872957f)) (q (w 0x11ea3c7c5031466 0x215255ec4bd091a 0x19dc32f8ac58a7e 0x103c1964ac78c36) (w 0x6b424082870076 0x5540c98abb08f6 0x155c36c881f0416 0x140c3c78505011a))) (q (q (w 0x16ec3474ac98b5e 0x2b3601d832c9597 0x6b414380f11515 0x2ac1354acf8db2) (w 0x2b3c0d8829915a3 0x2af426187f70b42 0x82c0aa86d90326 0x140c046881f0aae)) (q (w 0x16b43c785530a0a 0x2b341434acf9592 0x64c0d481a508fe 0x11fc018832c959b) (w 0x13145668acf035e 0x2b2426187f705ce 0x55436c8193157a 0x23440f85570416)))) (q (q (q (w 0x1d843c785050a06 0x2b2426187f705d2 0x82c0aa8193157a 0x1e3c2ab881f0db2) (w 0x1e3e2828503011a 0x2aec23d88ab050d 0xb1c162870a9157 0x16a42ce83ec8e17)) (q (w 0x1c2c0a082e09593 0x21e4403861c8e17 0x169c2cb83250c3e 0xfc41f98a3e8b4f) (w 0x11f42d685a6900f 0x2b2419083250c3e 0x103c3ce45a7858e 0x185c1b485a68f3b))) (q (q (w 0x180405388070f3a 0xa1c06f80e91486 0x24240e486210bba 0x1bcc312819f0352) (w 0xb4c16286d1058e 0x94c38581bb05b2 0x3c414345a784ce 0x13da385c1910da3)) (q (w 0xe741ca4807870a 0x161c1d38526947f 0x1b4a566c58b1593 0x18a2567c505118a) (w 0x3bc0964ad3858a 0x104c41940a18142 0x2b5e044823695ab 0x4aa56cc38509e5))))) (q (q (q (q (w 0x103448c8adb81a2 0x169e2d3864095bb 0xa1256fc0f10011 0xc1a570c28b0342) (w 0x6b41414ae3927a 0x10542214ae588f6 0x190c17a863e95cf 0x2bae20a843c95d3)) (q (w 0x260a576c2130505 0x2b2615284911592 0x2622577c13f11f9 0xe741c84af1854a) (w 0x1f0e3e1852695e7 0x66a57ac6db0335 0x2bd41d3858b0346 0x26a64d4858495ef))) (q (q (w 0x2bb22d3c2c10b4d 0x1f0c2924aed8416 0x1f0e521862e8a4b 0x285a56ec0a915b9) (w 0x8dc00d801315b6 0xe4077827f0012 0x16ba57cc0a9081a 0xb0456944398872)) (q (w 0x2bee2d0845e95a7 0x29ba57ec2c50c5d 0x29be1e4801d07b2 0x1af431482c30c29) (w 0x1af624484e28587 0x2a5a57fc0e51531 0x3bc54c4b01871a 0x6c5444a99881a)))) (q (q (q (w 0xb043204b038faa 0x2c1e02c8008960b 0x1e240aa4b0980aa 0x2c3626184409617) (w 0x994587c25f02a9 0x2c1412a8ac29623 0x2c5600a812c9627 0x22a258bc2010509)) (q (w 0x2ec58a4b19951e 0x2a2e05a8a8a962b 0xa1a58ac40d1629 0x1c2c0044b1b8322) (w 0x1c2e58282d515fa 0x55258bc789162d 0x2b0c58ec2510496 0x1df2385cb050e16))) (q (q (w 0x2bf43858ac301de 0x105a385cb0505aa 0x2b3c0b2877d88ea 0x7dc40285af0506) (w 0x151e1e68546963f 0xe6c1e488891629 0x16a42ce8381072a 0x16a605d8005081a)) (q (w 0x1d942d4854710c5 0x2b0c58f86730a1e 0x168c2cb86750cee 0x2c4c57e840d0472) (w 0x2ec58282d5027a 0xe842c445478e16 0x201418887b107ce 0x16a63ea88630796)))))) (q (q (q (q (q (w 0xff40aa81a311d9 0xf9c0fb82e70506 0x1f56002839b072a 0x8dc51f85c50b11) (w 0x1f541e4801b100a 0x1034128824b0b52 0x169c56180bb000a 0x2c1416a813d1626)) (q (w 0x151e57e85470e16 0x76c10b84d70b0d 0xe54402876f04da 0x4c1e583c90736) (w 0x2ec0958059002a 0x16a60bb8a99081a 0x3c40948035050d 0x66c43981da8e17))) (q (q (w 0x16ba3eac177033e 0xb8438580090b52 0x2c1420685a7053a 0x2bf42a38a991626) (w 0xf2458f89e48b53 0x169c57688010796 0x16a454c8b13160a 0x103405d812b002a)) (q (w 0xb822d4cafd0a8e 0xc58285a90faa 0x103405d812b00b2 0x12fc20b45a98a8e) (w 0x8dc56147d5897a 0x49c00985a904fa 0x151c20680bb0256 0x2f456145a995fa)))) (q (q (q (w 0x2a6400480f1024e 0x2bf42a385a9081a 0x4a453e82848a8f 0x218e28a85868b53) (w 0x17722d4c70b0b51 0x176c06a4a7d80a2 0x176e053802101b6 0x1282589c29705bd)) (q (w 0x5e406a4b1f8682 0x238e28688e29643 0x119a591c26505c5 0x22c2834b258822) (w 0x2c7c2c44b2794a6 0xcec1fe4b1f8b0e 0x1b6c594c3a71236 0x2cae0d081a30b16))) (q (q (w 0x155c596c31d1121 0xba44494b2f8aaa 0x224e59785290746 0xdf2598c4af09a1) (w 0xde21bdc37b05ce 0xe4142437d85d6 0x2cce108821b106a 0x162a59ac29d05b9)) (q (w 0x138a594c5871652 0x23ea59bc44b097e 0x15c447b4b39880e 0x13a425f845e91ef) (w 0xa842c3445f89ca 0x99459a4b3b8a42 0x2cfe0e88b34967b 0x13e25a0c4890b0d))))) (q (q (q (q (w 0x9942aa4b43870a 0xdd61ba82ec968b 0xc225a3c535083d 0x2d261ca8921000a) (w 0x11825a5c9771471 0x2d362a8817f063a 0x2d3e18e83110d4d 0x8c2230c46112d5)) (q (w 0x272c16e4b51959e 0xd6c2d6835c9397 0xd762d9890286b7 0x19da481c2551369) (w 0x1bb432047398e72 0x2d4e12a822e8ddb 0x2d5626084c708b9 0x17e25abc2550ab5))) (q (q (w 0x2d6e33a8b5987a6 0x27ba5aec25105c5 0x80a56bc0b315ae 0x84427f8b5f811a) (w 0x2d8e5ad865e96c3 0x21aa5b2c1170b5d 0x26f25b3c3c30626 0x156c3bb85550746)) (q (w 0x2da652186ce937b 0x156a5b5c4570eed 0x2d8a5b6c3c30626 0x5525b7c3cd0ab6) (w 0x2dce0e88b718396 0x7245bac1cf02a9 0x2de625a85aa96ef 0xf92365c4b50d95)))) (q (q (q (w 0x2df61738b7b85d6 0x28fa1dcc3b911b5 0x12fc45248db8116 0x1b3e20686ce914b) (w 0x292a0a2c145149d 0x2d6432f4a3f8292 0x277e25f89de949f 0x230a451c40b1145)) (q (w 0xdcc4d248c38b6a 0x26e620789b8934b 0x16a513c5b3144d 0xdbc55b405b8816) (w 0x29b62058a6c86df 0x15ea387c5b10e1d 0x10144f6457b8b66 0x2ade0538aee93db))) (q (q (w 0x2a8235ec4bd0d79 0x101c3864aa1898e 0x21c620388708e1b 0xd8a482c2c91209) (w 0x54c5644363881e 0x2b062568ac09593 0x2db2538c56f14e1 0x144b84aef87b2)) (q (w 0x24ae206892a92e3 0x2a9215fc2bf0b35 0x5442ed459b898e 0x2a960a78b6a8bb7) (w 0x1342412c5b11049 0x10141f444d18b66 0x2dae16081b496b3 0xeba549c4b11525))))))))) (q (q (q (q (q (q (q (q (w 0xb0435c43af8812 0x2dfe2b88a5096db 0x1e621f7c5b307dd 0x14e453c47998a66) (w 0x2c9e0fd8b2694f3 0xafa538c4b514e1 0x142ed42bf8b76 0x2da62068b688bb7)) (q (w 0x20ca412c55f1049 0x101c42f4b818966 0x24c6261893090bf 0x289250ac4c31429) (w 0x14d45494a258816 0x101620289fa9527 0x12824fdc5bb16d9 0x85c16e44a18346))) (q (q (w 0x2e0e01d832e96db 0x2e16462852b0a09 0x220248ac0111229 0x2392440c6a7082a) (w 0x1dbc16e4b878006 0x2e2e20788f49713 0x2e3612582ab05b9 0xde25c7c24b05b9)) (q (w 0x46c1714b7b96f6 0x2e4e04482029723 0x2e56101800502d1 0x8d25cbc3090791) (w 0x3944f74b998022 0x2e7608d82349737 0x2e4a5cfc08b0a15 0x2e4e09682310422)))) (q (q (q (w 0x2e86059895913dd 0x19b432888710ce5 0x2e9640b87609747 0x65a5d3c0a9024d) (w 0x2ea623d8479007a 0x1412425c13d1095 0x5bc5044bab886a 0x2ebe09e8a54975b)) (q (w 0x19425d8c44b0aa9 0x8c25d9c5e506d2 0x16225dac5550422 0x2b8c2214bb7856a) (w 0x2566059895895c7 0x19cc5dcc9ed0cbd 0x2ef61cf83c49777 0xa25dfc32508d1))) (q (q (w 0x72c4814bc1863e 0x2f1604182849787 0x1d5c5e3c8bd0509 0x1ef23abc29702a6) (w 0x7dc56747bd83a2 0x2e140b084169793 0x125c29289b09797 0x2f3e0d18282979b)) (q (w 0x289a5e8c4471581 0x5bc4884bd386d2 0x7b40aa4bd5936e 0x13e620984f897af) (w 0x3d404880930081 0x2f5c3ab404181ee 0x2f6614a857a81ef 0xa1a5edc1610831))))) (q (q (q (q (w 0x2f761458bd70546 0x262e23e898b08fd 0x2f7e0e481cf17ad 0x7dc48880170461) (w 0x57c5eb823097c3 0x236c2c44be3802e 0xc443eb4be58b8a 0x2b223ebc3c50796)) (q (w 0x2f9e14c81930d6e 0x2c7c56689eb0a4d 0x147c1d0855697d3 0x2e660098b9897d7) (w 0x2fb618c83170ab5 0x14a20e3c1c71581 0xa2a294c1f703da 0x6a456640838106))) (q (q (w 0x2dc1184bef97d2 0x8d40b08bd697e3 0x238c2bc4bf38462 0x28145ab43eb87d6) (w 0x156a5fac45711c7 0x114c5fbc5551406 0x90c3b44bf984ca 0x15545a28b0e8ed3)) (q (w 0x93c12c8154961f 0x2fee1508284968b 0x225fec26b0aad 0x23042834bff8172) (w 0x300e12881549803 0x138a13bc2c504ed 0x77a602c5550b02 0x77e25a84130a7a)))) (q (q (q (w 0x301e2c384df0aa9 0x19e2604c0e304f1 0xf92605c4b9096a 0xb143654c0d817a) (w 0x301e60382dc981f 0x552608c41314e1 0x72c4348c070a42 0xabc0aa486985ba)) (q (w 0x21a4609c2ab180f 0x60c5c9816a982b 0x141f28025016a 0xbb41b980630282) (w 0x13a41b585ad17da 0x145428f882b13be 0x1c2aa855b0b02 0x115c591829d000a))) (q (q (w 0x9660a81d110d2 0x301260bc5150aa9 0x12d42344c058982 0x301260cc56f031a) (w 0x30540e8886908ae 0x306e1928650980b 0xc01f8119152d 0x2ec58a83ca983b)) (q (w 0x2c561ca8c1d0012 0xe540798003152d 0x1dce2b58772983b 0xcfc58a81131839) (w 0x156c0cc837907ca 0x13a42d68bed1506 0x160428f882b13be 0xa740a08c050aaa)))))) (q (q (q (q (q (w 0x2c8c35e82b1055e 0x305c01281d110d2 0xbb2012cc1508ae 0x147c2748bed06e6) (w 0x115c0e888690b02 0x216460a4199982a 0x552012c0250332 0x99412f8199892e)) (q (w 0x12fc4b5433f804a 0x14f40ae87aa90b3 0x12f43d34869858e 0x30165888024962b) (w 0x216260ac29d0b0d 0x15344d848598896 0x307e09e83fc983b 0x30862b585670c65))) (q (q (w 0x307a611c53d0cf9 0x72c17084e90676 0x942c3854d0a3e 0x307e19f8c05055e) (w 0x30960f385390445 0x30141578c1f0b15 0x14e43d5433f867e 0xaac16f47ab858a)) (q (w 0x307e02785aa980b 0xb82613c4bf0879 0xb1413a4c298286 0x30ae54783c484eb) (w 0x1792616c1bf0595 0x552617c6511582 0x6140d94c3182ee 0x30d61d186d29867)))) (q (q (q (w 0x27f261bc15d0ed1 0x148439f4c3988a6 0x103c3284c3b8dda 0x19ca61fc4bb187b) (w 0x310e33b8c418a3a 0x30fc2d585650ad6 0x2c1461d804f0c5e 0x2ccc5e28008988b)) (q (w 0x8bc11880170436 0x19ca599c211042e 0x1c0c29b8c478a32 0x2ccc622840d0cbe) (w 0x16cc29086769667 0xb7a622c6710e76 0x8c410d8b330236 0x19d2599c2170422))) (q (q (w 0x14e429986730a32 0x15a42b18c429893 0x103c41c86509887 0x3124561804f1897) (w 0x1e2626cb330c36 0x40f283870122 0x27c0ac815b029a 0x6d40c3818b01c6)) (q (w 0x1824028862f036e 0x197c32882850bf2 0x103c08b8141175e 0x31140ea85e5081a) (w 0x6ec6218c4d0b26 0x84410282df05ba 0x186c56182170436 0x310c60f40019666))))) (q (q (q (q (w 0x30ec30d8c491586 0x1d22000cb330002 0x30fc0004079809e 0x4e440c86408003) (w 0xe143f740918282 0x14442df85d882b3 0x199a0adc20703d6 0x191a0c3c5390a7e)) (q (w 0xb2a0c5c7cb0bc2 0x19520f2c2bd1596 0x7620f5c4bb096a 0x16e434641d982ee) (w 0x121453842078b76 0xa640c886b6857b 0x16fe0fb85068a23 0xb822ecc4750335))) (q (q (w 0x12dc1a645e18392 0x54c3f2474985ea 0x16cc1b487d08f97 0x16a62d4812686d3) (w 0x3942e347d181d2 0x61c20a86608b8f 0x39c40141878a7a 0x3a409e85a88fcb)) (q (w 0xb1442647ef8536 0x16d416282cc9033 0x68c3bb4acb8522 0x12a43ba4b33966e) (w 0xb1460f47758aca 0x1192621c5651877 0x23141c84465864a 0xab40aa4c458a16)))) (q (q (q (w 0xb843fe8b231893 0x31261548c48989b 0x155a627c18504ed 0x203a628c51904be) (w 0x113c35e480f87e2 0x31560d3810698a7 0xb4262bc39d07f9 0x15ac52842d18b76)) (q (w 0x115c4bd855a98b3 0x2dfa62dc269092a 0xe940884c5d809e 0x1dce16287728223) (w 0x133a62fc5150b11 0x50452444cf895a 0x31860df88c29493 0xa442da82c51285))) (q (q (w 0x318e1928c189287 0xb141394c65890a 0x15da634c1e718cf 0x24ee2b28a711276) (w 0x31240aa825f05bd 0x312662681d10396 0xdaa5bcc2c516f1 0x105455c4c4d8a3e)) (q (w 0x31b62298b0e98d7 0x1622637c08d03f9 0x12f42724c718a36 0x9d263ac48918e7) (w 0x106c21f4c77851a 0x6a423e4b0d961a 0x12644ba4c79833e 0xdd24bac4e509ce))))))) (q (q (q (q (q (q (w 0x31ee4ba837586e6 0x31f60e981cd02a9 0x31fe59782111125 0x320610b82130b0d) (w 0x199a641c9291651 0xc744dd46678a5a 0x246a4ddc717182e 0x1c5c60b8c5f063a)) (q (w 0x117418e8556990b 0x2c7a643c9810a42 0x32260a98521041a 0x121a645c4151271) (w 0x148458f44878baa 0x32362238b308bab 0x96c22883e10ab5 0x834109822e991f))) (q (q (w 0x107e179841e9923 0x324e0db81571411 0x138a5b5c05116d5 0x112c43749bd937a) (w 0x1d4c33c4c9584aa 0x14dc34846c18d82 0x6f43d247538a62 0xa2c0d082ba8f4b)) (q (w 0x68c14342bb850a 0xfaa64cc1ad192f 0x1c042de43eb8ac6 0x19ca2dec6410e42) (w 0x8c264dc1f70e1e 0x16f464d82bb0f12 0xa5408b811b0eca 0x190409781390c12)))) (q (q (q (w 0x18822dec6770cea 0x11f264dc15508ae 0x157c34244938926 0xbd43504c9d8ac2) (w 0x327e22b89bc8d43 0x32860d681a5166d 0xaec11880cd1319 0x1a4a651c25b03ee)) (q (w 0x64c2494ca58ad2 0x1c843768c4a994f 0x19dc2b1861b0a7e 0x32ae25d86509953) (w 0x328c33985371071 0x4e420781170ca2 0x158c65485bd0dda 0x16f632082c10cee))) (q (q (w 0x328e25984a90cad 0x202a64fc1d1193d 0x8d2654c9b5033e 0x158c6524cad82ea) (w 0x12e43294ca583ee 0x16f2658c4bb195f 0xe9c29445bd8282 0x32d62d986709967)) (q (w 0x32de29f853b0c39 0x32be2d58839195d 0xf9240dc23d1035 0x155c2aa83a1063a) (w 0x32ee1f2855a9973 0x17ce2fe8a210be5 0x17de2fe864b0bed 0x16aa2fec1931579))))) (q (q (q (q (w 0x112c2ad464b83d6 0x148413085569443 0x32fe28a8760997b 0x33062b4856d0d09) (w 0x330e15282a102a9 0x25aa3d9c4b90f65 0x8fc35c4cc582de 0x95c1268154847f)) (q (w 0x2f3e1528bce998f 0x19ba663ccc70461 0x332e2d58cc98ada 0x1d8c25784890ce1) (w 0x54c0d18986999b 0x1c0cd8a62930f 0x261c58f85210402 0x57417a8a92999f))) (q (q (w 0x2f1e5e382829527 0x16b422b81d309c5 0x257e152895e99a3 0x25ea64bc2a5192d) (w 0x1d8420b8cd3891e 0x207c60b83df08a6 0x14540f9815504d2 0x12bc244865699ab)) (q (w 0x80266bc4bb03d6 0x1254003897b197a 0x325c1438ccf0336 0xcdc4bd881e999f) (w 0x14542d6847d02aa 0x6f45b54cd99026 0x336e42f866e96d7 0x3364664495f92be)))) (q (q (q (w 0x33542c3827b1072 0x1f8241cc51503e6 0xeb441c86730ad2 0x20e630d853f0976) (w 0x20e4145818516d5 0x179425d853f12be 0x4fc32086510c36 0x20e62de840f022e)) (q (w 0x67c28f8c8312e9 0xa9464b82871362 0xa8466749b18b5a 0x335462d848902aa) (w 0x14344034ccf9362 0x115c60b85550ce6 0x333c59d815504d2 0x287c4d883ad03c2))) (q (q (w 0x16ec0de80510ce2 0x4fc32086510bca 0x163c2de840f022e 0x20e641c85930b22) (w 0x195a4d8cc5b19a1 0x179250fc4bb095e 0x4fc32087010d3e 0x1c0641c873f025e)) (q (w 0x12ec41cc1bd0f0d 0x55c32086510bca 0x96c08d813f046a 0x2b32667c701081e) (w 0xa140aa81f7192e 0x9340aa8c97854a 0x12ec47d424d84ae 0x7dc33a86510ce6)))))) (q (q (q (q (q (w 0x45c08d824d0462 0x1cfc38085bd081e 0x74c629424d999e 0x12e450f81550ca6) (w 0x325a0e9c4bb03d6 0x2c141264701829e 0x23ee19d8378849b 0x325e30682950d1d)) (q (w 0x662667c309078d 0x1dfc2ad419998b6 0x3346206865e98b7 0x1e9433a424d849a) (w 0x194c0e68b368f4b 0x12e466b8a1f03a6 0x7dc20a8b5083a7 0x329665285aa99af))) (q (q (w 0x1fb266ccbd7198d 0x12ec42a47ed8822 0x184c315863b0a7e 0x337e25d87e099bb) (w 0x19dc328861b0aca 0x337632f86ed19ba 0x18bc2f281bd0121 0xbd42ba4091849a)) (q (w 0x3386222866d0aeb 0x338e24486dd114a 0x19b463587730ce5 0x19bc67183650e92) (w 0x6f414780e30d96 0x1794338860900a2 0x16ec09c86510c36 0x2442c885930c5e)))) (q (q (q (w 0x93432f8ad319ba 0x1792048c13f081e 0x2b4c30d812f0f4a 0x4fc048873f049a) (w 0x38c13a40918c82 0x20e60ab88388f4b 0x194411a85e50976 0x96c207811b027e)) (q (w 0x3376048824d15a6 0x28220ebc17b03ad 0x1d142d54ce382c2 0x194425d86aa99cb) (w 0x1c0c3178ce7881e 0x33761268ad319ba 0x16b40cc89c702a9 0x8d441c85e4938f))) (q (q (w 0x103c08d813f0ca2 0x33742c9873f04b6 0x246048824d15a6 0x2a0a126cbdb1411) (w 0x122423e8c751252 0x24432048398b5a 0x2f6e53a82348123 0x552048c40d0121)) (q (w 0x261c0aa4cdd979e 0x2f84004498799ba 0x33a65eb886e99bb 0x325e16686b9192d) (w 0x16b464c819308f5 0x3541d2820e99d7 0x2f5c5fd420f81b6 0xa8c58d4bfb82aa))))) (q (q (q (q (w 0xa144ab86cc9637 0x33be108815499db 0x22b411a800f041d 0x2a0c272400f815a) (w 0x73448640ad9252 0x11542ad420f8b5a 0x156a678c97b05da 0x75c2704cf388ae)) (q (w 0x21320ebc5ad09ca 0x5cc11a484d8a76 0x33de22b86de99eb 0x2fca67cc0030611) (w 0x196267dccd904ae 0xa944d04cfd8a5a 0x34060fb8cc719ff 0x218a681c1f7198d))) (q (q (w 0x1cf2682c4910566 0xf344f6473d8b5a 0x8fe2dc823e9a0f 0x16aa684c0010a49) (w 0x27c40dc4d0b8e7e 0x14a42ab427384e6 0x5fc0b8843c93e3 0x238433a4d0d8b5a)) (q (w 0x20ee41d866c91c3 0x271a687c9310b15 0x32f44d881991906 0x306c33749c78b5a) (w 0x34464bc89a29907 0xa0a523c5ad148d 0x2ae4248847319aa 0x334c65e4cd590c6)))) (q (q (q (w 0x3c0044cd39676 0x1d4c33386689a27 0x105c0b280088ccf 0x3a40788d128cd3) (w 0x268468147538eb2 0x33ce1348cf29a07 0x344e13085190aad 0x22662d6848b1131)) (q (w 0x1a0a68ac53f10bd 0x1a2268bc68f0ac2 0x1a0a68cc5630ada 0x14fc3504d1b8ada) (w 0x155c1d580d88d43 0x33c612d897b19e2 0x32dc330853d0c31 0x9a422985548c33))) (q (q (w 0x32966528230996f 0x1d5433085370cf9 0x1d5607388408cc3 0x1044420c1e71685) (w 0x22946478b289a3b 0x138c0d687769a3f 0xadc0d581089a43 0x348e20886a0856f)) (q (w 0x16b423d81a11751 0x141404686d888f7 0x31bc2824d258a06 0x28e42814d278a06) (w 0x305c38b88e91336 0x266e054825b0a2a 0x1d82694c5191761 0x155c2aa83df0856)))))))) (q (q (q (q (q (q (q (w 0x34b655d82ec9a57 0x79c697c6e10ce5 0x161413a839d03c2 0x31ec304851f01c6) (w 0x6640aa828d0566 0x26c44bd8cbd138e 0x19c439e85710b5a 0x6ec0de85e5037e)) (q (w 0x205c2c249c78c36 0x318c23584830822 0x194425d8c1b031a 0x342a698c51b0ae2) (w 0x194425d8b05138e 0x19ba4e3c571081e 0x34ce241848918c6 0x271c0548cf11a15))) (q (q (w 0x6f433885e50e7a 0x2c1404881bb037e 0x15c420786510976 0x11ec5bc866e8e7b) (w 0x154a4e3c2710b0e 0x1334247844512f6 0x34cc63186710cde 0x143420889c70906)) (q (w 0x15c425d81591082 0x11146928c169083 0x12ec35085750822 0x26cc23549c78a2a) (w 0x19bc60d818d1a62 0x14544e3866d18d6 0x12ec32f88410ce6 0x186c2b882710ca2)))) (q (q (q (w 0x194425d87cc9083 0x11e419b858a8f9b 0x122423d889f1367 0x10640ae87cd0cde) (w 0x318e13885ad0cda 0x344622585ad1a21 0x197c3398c631a3a 0x271c3284c638ae2)) (q (w 0x22924e3c61b04e2 0x221c4bd849513ea 0x14544e3866d0896 0x21042dd867118c6) (w 0x2c14685861b0cbe 0x103c32884bb081a 0x161a420c73d0ae2 0x1f3433749c79a12))) (q (q (w 0x16b423d89b28f9b 0x318e65081549367 0x112c68f81611302 0x3426054825b046a) (w 0x9c43e684191365 0x246c00747cd892a 0x1f3460b88131386 0x55c17384951a12)) (q (w 0x96c338823519e2 0x2a4673873f0b76 0x2c14048873d1082 0x266c339400f881e) (w 0x14ec29b861b0cda 0x197c00787030a7e 0x2c142d5400f881a 0x15c420786510976))))) (q (q (q (q (w 0x179239ec00f0dda 0x19c42228755038e 0x15e468888830eca 0x24695850d09fa) (w 0x8c447488dd046a 0x19cc054825b191e 0x14ec29b861b0cda 0xa4439e87030a7e)) (q (w 0x15c400786ed0cee 0x1944206865f0b5a 0x3c4523400f881e 0x197c29f8c4a838f) (w 0x19cc2b4873d881a 0x348c33647558c36 0x34543378c6b0f1e 0x103432f87550a2a))) (q (q (w 0x186c20786510976 0x83c54188a48eab 0x25ec0aa8499194e 0x221c130826907c2) (w 0x83e2d6844b1762 0x1d541f0c8550ced 0x14fc20786510976 0x1266206865f0c36)) (q (w 0x140c3b0819913a5 0x2a4c339851512a6 0x19bc32f866d082e 0x66466185868eab) (w 0x305c28a826104d2 0x1d54688844b0836 0x26c40eb41998ca2 0x11e40c9833502aa)))) (q (q (q (w 0x334c2d687a7113e 0x115c60b41d78912 0x1d5666a8cc304d2 0x10641c28323041d) (w 0x75c20887550ce6 0x1bb42dd86710332 0x103c58284990b1e 0x186c29f800f0c5e)) (q (w 0x332a0ccc40d0cbe 0x14fc0ebc6510976 0x2514141420f8cbe 0x186c39f820e8647) (w 0x1f7a107c40d081e 0x227c23c82e7066a 0x1a8c33884890b5a 0x19dc35085750822))) (q (q (w 0x12ec3368cdf0ac6 0x103c32f853f0ca2 0x343c4e34499881a 0x1a8639e861a8aeb) (w 0x275c0c08d0d00f5 0x260c0aa82a705d6 0x16b44988575113e 0x36a2bac41512a6)) (q (w 0x6046868ae3014e 0x124452b815502ea 0x10342d68575091e 0x15d620a8953081e) (w 0x1d8403d858119d9 0xb9c17487c3113e 0x22040b9816302e2 0x15d421e896b12f2)))))) (q (q (q (q (q (w 0x15a4339841512a6 0x103c20685ad0d42 0xf84317861b0932 0x14fc0cc873f041e) (w 0x197c58280910c36 0x103c32884bb081a 0x14dc27c4173801e 0x16ec4af8ca48333)) (q (w 0x344446e86710f86 0x106c0cc866d19f6 0x103c32884bb0cde 0xe142b4853703c2) (w 0x96c11881f70ce6 0x103432f862f0152 0x106464c8cfa8333 0x6543d180371316))) (q (q (w 0x1d4c0918b990012 0x1d6411881f70332 0x2a431785ad04b6 0x1cfc20781d68333) (w 0x5cc0cc840d0e06 0x75e0488b05001e 0xf3412b8cf501b5 0x19cc564887119b2)) (q (w 0x64c0e340db9a02 0x13dc0f08cc719d6 0x19cc20c83850a1e 0x2a4206865f081e) (w 0x2d440ab8424838f 0x2a40e381f7100a 0x19b417a86750e06 0x103c328840d0cbe)))) (q (q (q (w 0x36c33b85630cee 0x1944206865f0cda 0x340a06dc0a9081e 0x2b920e3cac9054a) (w 0x13dc27981e10822 0x158c33983850a1e 0x64c0e3867719ae 0x19d40eb80db19f6)) (q (w 0x5cc05481990e06 0x194425d800f0c5e 0x2c14206840f0cbe 0x3e32080910b5a) (w 0x24623b84710645 0x155206dc2a502a9 0xf744d141738a32 0x104c5a141999a22))) (q (q (w 0x75e0a082de838f 0x552107c3fd0b15 0x14d430e4323833e 0x308c31143e18a72) (w 0x11c6325842587c2 0x308431b856f0d09 0x1266660847088ef 0x2fa427bc1d102a9)) (q (w 0xa740eb44f9853a 0x20cc32845758c5e 0x19b42ba818d0826 0x12642c7866f0ce6) (w 0x16aa24cc1eb001e 0x15d621281eb08ee 0x1a8614e89871599 0x55439ec2af1799))))) (q (q (q (q (w 0x97435085750e76 0x3c24c826704c6 0x54c1088bc68933 0x15541ef8a03131e) (w 0x159c344457592fe 0x1264238855f0d43 0x1a14469869288e3 0x126421281eb08e2)) (q (w 0x1d4e14c815488e3 0x63456a4755850a 0x18bc21085748eb3 0x19b40ae84130eb2) (w 0x1944337861b0ce6 0x11c42c7873904ce 0x7ac00784250932 0x1bcc5e68bee884b))) (q (q (w 0xb8416f826704ba 0x23ca238c141053a 0x19bc30d86730ace 0x163c604449983d6) (w 0x99c4278609031a 0x2f34388457583ce 0x5160a282b11096 0x6340a28c090c11)) (q (w 0x79c2c785750e76 0x66433841458ce6 0x66633b87390b66 0x19bc30d862f028a) (w 0x1264212841b001e 0x5142388198828b 0x3c20d84250932 0x66636485aa828b)))) (q (q (q (w 0x1096315856f0ca9 0x1ea238c2ab02a9 0x1104183881505d2 0x176c0bc817b02de) (w 0xb7c17182ab1826 0x1ee0a0840d0b5a 0x5e60a982ab163d 0x834183c21b0a09)) (q (w 0x1a54533860e8933 0x18ca2bac6390d0e 0x158431d47598aca 0x63434147a38ade) (w 0x1c4417147a78c6a 0xa5c52644f789ee 0x1ff415787108f9b 0x2932388c2e105c6))) (q (q (w 0x21060aa88338556 0x234e38881d10396 0x186c4be873911c1 0x179402886ca91bb) (w 0x234c46e81bb03aa 0x192a470c62f0ade 0x192e33a873b0a66 0x15bc131817b182e)) (q (w 0x19bc31781410e22 0x6a4431864a91e7 0x20cc4798155055e 0x18bc0a0856f0e22) (w 0x10443ba464b8cde 0x3c12e82df0932 0x23ce5d98a268eeb 0x23cc52581c902a9))))))) (q (q (q (q (q (q (w 0x19dc46e81bb0eea 0x50447086710c96 0x3c317856f031a 0x19bc328814503d6) (w 0x306c1a541458c36 0x7242f28bb300a2 0xa7433882df0de6 0x192e328871111a6)) (q (w 0x13de3e6890909ed 0x292c2f2869706d1 0x3c32586770ca2 0x7241b485e48e23) (w 0x55414c82e10376 0x19dc27b86710e22 0x7ac00787cd0c96 0x5040a2866f0ca2))) (q (q (w 0x2a411a4145801e 0xb7c157884086d3 0x5bc1b444f784a6 0x5440a981da8c97) (w 0x1dd60a489648e23 0x2106129814105c5 0x192e171864b120d 0x192a469c16f0469)) (q (w 0x9ca325c2530282 0x7b45e34273831a 0xa7459a81cb16e6 0xb8c5ef823091bb) (w 0x94c0a080a90c96 0x251629a867891c3 0x9cc1468a010d95 0x9ce2f280510ade)))) (q (q (q (w 0x32b2365c2530eea 0xa5c32f81550162 0x26d416e85bd0eee 0x16f612985ad05c6) (w 0x74407bc0f702a9 0x18bc46e85bd0396 0x19bc00782530d96 0x16ac27686728b7b)) (q (w 0x16cc538893b0aee 0xa341068677090a 0x72416f815509ee 0x15bc12981491496) (w 0x7ac337862f1082 0x3c129862f04e6 0x19442de86710cde 0x16f447081eb028a))) (q (q (w 0x3c0f581450ca2 0x9ce0b78154828b 0x8c411a81a5041a 0x50405482df05c6) (w 0x3c0a28ac30b4e 0xb7c0d28470828b 0x2ec430c44ed85c6 0x33842aa44f78d8a)) (q (w 0x12ec42a87391762 0x13dc328861b0cee 0x197c27681550436 0xb7c0d28ac3081a) (w 0x13b600782e303a2 0x19b203dc84f00f5 0x103403d865f0e92 0x55452585e500a2))))) (q (q (q (q (w 0xb8c16f81a50556 0x19c45258bb30ca2 0xb7c0d282ab02aa 0x1ee00784ed05c6) (w 0x197a27bc5710dd5 0x2b0c50f840d0fc2 0x16cc31785650c36 0x13b403d86710cee)) (q (w 0x1234056876680f7 0x50403d40ad8b5a 0x33c091407b801e 0x105402a85cb00da) (w 0x1d9c55e8751065a 0x55424681a10356 0x16b40ea8c291132 0x50412e826304ce))) (q (q (w 0xb840568154819f 0x5040678b71015b 0x1a4a067c25d04c6 0x18da276c56b0aca) (w 0x13b6276863b0abe 0x3c03d80cf0289 0x1b1c5bf862e819f 0x33c39d8a1f081a)) (q (w 0x1ee007807b04ce 0x292c3e6890902a9 0x1f3405640cf8292 0x2b606781411492) (w 0x33e0a087cd02a9 0x51405681d10396 0xb7a056c07b001e 0x3c0a080cf0532)))) (q (q (q (w 0x24456345a780f6 0x3c44c48c79148e 0xa644b0819305c2 0x16b42068141019e) (w 0x99c12e873b143e 0x3c56181450b4e 0x17c2048c0ad00f6 0x16cc56240cf8ac6)) (q (w 0x186c33886770cbe 0x10340a082df053a 0x98c56180ad143e 0x1ee007807b0122) (w 0x8c40d2820d02a9 0x50405482e305be 0x14c432d409184a6 0x3c048807a815b))) (q (q (w 0x29240e8864a8123 0x16cc4264145947e 0x19c432f86770cda 0x51404845a78c5e) (w 0x1782007c00f00f6 0x33411a407b8532 0x5160bd8b348123 0x3a2dec1cb05b9)) (q (w 0x32e42c4400f881e 0x1884299868c8b97 0x18de2b886128bc3 0x192e2d6899f10f5) (w 0x5842298c171411 0x1bae24489de8d97 0x27ca3a8c56d14d1 0x7246144775849e)))))) (q (q (q (q (q (w 0xb7408d88d28f9b 0x211a420c25105be 0xabc3e648478286 0x213e0fb88d0909b) (w 0x226651181a31265 0x21fc0f8841510dd 0x1c3e3b2870e91a7 0x23760e781471645)) (q (w 0x5bc0bd891111c5 0x327a470c25102a2 0x24ce128814f0b5a 0x193a49dc2510dd1) (w 0x299c33140ad815a 0x45c142495f8c0e 0x45c6548bf292cb 0x14c44af49878236))) (q (q (w 0x15d637c87130aea 0x8d411881f71125 0x2384591811b130e 0x1be612881511266) (w 0x2822499c0e9050d 0xea404c495f9922 0xb6a4c3c107021a 0x1d6216dc1470392)) (q (w 0xac44e647598f46 0x1c5c18e8b54931f 0x116c1f2499b982e 0x267e60b87171466) (w 0x145465c8c1318bd 0x1cf60a9873c9347 0x26c625e84891751 0x16bc4db87d51791)))) (q (q (q (w 0xa644d049b3918e 0x27360088804938f 0x1a8664e86a10d25 0x1d6434449d38b56) (w 0x1e8e2d587598f46 0x2a5a126c1510499 0x275e11a83cb0036 0x280615682d918a9)) (q (w 0x155216dc2ad05b5 0xaa40aa4a3f96c2 0xb6e16d814705be 0x2362523c33b07f5) (w 0x14bc31c48d9828e 0x2f2c43a4a4b8c62 0x10d420b4a4d82a2 0x201412a8bc914af))) (q (q (w 0x22533c1f70462 0x19f2534c0b7017e 0x1a4233ec52d0a5e 0x14b42f74a938a6a) (w 0x20943454ac58bda 0x258c359468b8d1e 0x338a359c2ff13d2 0x2f0c674482582a2)) (q (w 0x21cc35049e984aa 0x19f4549867e958f 0x19fe0f687568cfb 0xc144a38b4d087d) (w 0x7d411481910012 0x1a32549c285050e 0x5445fa468b8d16 0x33f432d4ad584a2))))) (q (q (q (q (w 0x194c29a865895cb 0x2d5617f83c896a3 0x2ca22dec2af0b79 0x125c0e584e90daa) (w 0x1f5449c8155055e 0x16bc25f833f15f6 0x2bee1288b3e8dab 0x8d459fc3b90a05)) (q (w 0x305c38b842f084e 0x144c1f3442f8a2a 0xf141e583110866 0x27fe4ff8b1e9797) (w 0x2cfe28a8b3f0e2d 0xf9a4e2c2af1389 0x2f7e1e283cb0622 0x1f625fac515165d))) (q (q (w 0xf9c35282e7065e 0x1a960018301142e 0x8bc437816f05b9 0xbfc26386b48fb3) (w 0x124429289c48d6b 0x2ef42934525855e 0x94466e45278f62 0x24e44118155117e)) (q (w 0xe426489c708ea 0xa7435b81f7050a 0x149c3eb85888f63 0x8d40b78bd6977b) (w 0x1dda604cb350462 0x1dde0a781d1089e 0x10be12a842f0b5d 0x308e4288417167d)))) (q (q (q (w 0x2052625cad513d1 0x1f0262ac019077e 0x6a40ed47c1831a 0x32662258b56991f) (w 0x3276388821b12d1 0x2822652c2b912d1 0x6c0b44cad9126 0x21bc5ca8a08998f)) (q (w 0x2fd4048897c972b 0x24612987171376 0x109c1ef83dd0ec1 0x305c38b85150122) (w 0x94c01285af04a6 0x21e438c80f6804b 0x246488816103ee 0x16bc33f84351709))) (q (q (w 0x3de43c81f71222 0x1446004851102a9 0x7dc43c8a4d0eae 0x5840bd843c8eaf) (w 0x334e0ca80089997 0x2ca266ac59519d1 0x14ec3314cd797da 0x256458c4cd98cf2)) (q (w 0x1c1a101c203000e 0x14ec332470781ce 0x32742aa49598cf6 0x2e640044cdf91c6) (w 0x49c09580e719c3 0x339e5cd80bd19c7 0x2ffe4748bff19c5 0x338e00481651529)))))))))) (q (q (q (q (q (q (w 0x23f24ecc05513b1 0x2f40954ce98172 0x14bc3434ceb9612 0x33c6280843e99db) (w 0xcc03189e70011 0x140b48ad693cf 0x1c418d802899eb 0xab43a0402980da)) (q (w 0xc6e073812680e3 0x2f409389e70255 0x33d4539812a8e83 0x128c2744cfb817a) (w 0xf941738bed19fb 0x2d4c5ea84570dfe 0x2a412a89e91786 0x299c5c288c5017a))) (q (q (w 0x231c439867f0faa 0x312a680c1f70b5e 0x14432d4c4b918e 0xcdc5c14d038bde) (w 0x2f060c08bc09707 0x2112007c403001d 0x14fc0c34403897e 0x21162618a22830f)) (q (w 0x2262511c0ed1635 0xb1413c48998986 0x1026204874884f3 0x1cf2325c4530c95) (w 0x54c292473d867e 0x1d2609d87e48a4b 0x2ed23f2c56d1701 0x130c4404b1b849e)))) (q (q (q (w 0x2e060428bc49103 0x2fe23b8c5310ee1 0x16ec35c4bb582a2 0x2f1622b8c948d73) (w 0x74a3f9c5b70fe5 0x54c38041d38976 0x1a7e160869e8e03 0x2b523e7c56f0f9d)) (q (w 0x102c35a4ad5867e 0x2fe62068cea8d6b 0x1da25e6c1531799 0x15a40ac47698a66) (w 0x79616281e482b3 0x2de2600c1fb1801 0xb1c3d94b798ade 0x2dae25d8b6a8f67))) (q (q (w 0x1b2a11fc2c7047d 0x12ec0da46cb84b2 0xb2e16082ca992b 0x1522675c4b50f15) (w 0x9544714d098a5e 0x13c616284f091c7 0x33ea64fc33f193d 0x102c3594cfb881a)) (q (w 0x10609880408d67 0x504372c40d0dc9 0x30961628c249a17 0x1d423f9c4ab0fe5) (w 0xb143e74407880e 0x56629f81588ea3 0x31ea365c1510d95 0xba41be47cf839a))))) (q (q (q (q (w 0xf41ad84c886fb 0xc445f680091086 0x244597851707ca 0xa2c4888be10dfe) (w 0x16bc0fb82850532 0x3dc3be8b84807b 0xa2c14b85af007a 0x23a408c8113050a)) (q (w 0xf60fb81410462 0x2684142811314cd 0xf458e82d50b5e 0x210c526403d83ee) (w 0x1d5c00489b701e2 0x2464748be103ee 0x2da208cc2990f99 0x1d5e05e81151606))) (q (q (w 0x2a4c00480610991 0xa1446f803503ea 0x1b3c05e82870b5e 0x245400a8a888efb) (w 0x654250820e9513 0x147c1f282e7152a 0x5bc0bd85550ab6 0xa744a08ca902aa)) (q (w 0xcfc59a8141027a 0x12860d18154841f 0x19a549c71117dd 0xb8c1e68b630152) (w 0x2c0e54982e080cf 0x31ee1558711171d 0x9ce15782731411 0x8dc622847514ad)))) (q (q (q (w 0x1adc142811301de 0x178a52bc29d03ee 0x2b468180510a62 0x178c29885ee815b) (w 0x17be0e08c0e8bc7 0x1a1a687c6630cca 0x343c298868d0bde 0x2b638980ad0bc6)) (q (w 0x204c2f7c46d082d 0x1c4e4d18cb9133e 0x1c2c4d1c19f0335 0x343e14e86b705c2) (w 0x19e5b1825300cd 0x30125aec1cf16b9 0x135c1704c058496 0x1df446d87d69a23))) (q (q (w 0x106c2c482dd0682 0x2f42938a93159a 0x13223bec29d18f6 0x3bc00481650d4a) (w 0x1adc142803915ee 0x16bc3be81f7100a 0x5040a180bd053a 0x1df66018c088d4b)) (q (w 0x1b545e64af797ce 0xa7433f877d029e 0x2d7c4eb477d90e6 0x1d5c6544b5f8462) (w 0x8c460481f51a2b 0x243a68ec0bd046a 0xb7c17081a91612 0x301414e8acd1532)))))) (q (q (q (w 0x29cc1288ba0921f 0x347e05e812b19f6 0x279c4268b5d02a9 0x30144878d1f12e2) (w 0x243e05e81270256 0x301405e8af71a1d 0xcc5d08ce093cf 0x2bde05e81270256)) (q (w 0xac42c38c8f05c1 0x4c11b80f309fe 0xcc5848009122a 0x94405e81270256) (w 0x2f2c67a4ce195ee 0x16bc4f38ce1071a 0x94c12880bd121e 0x231c67d490f95ee))) (q (q (w 0x1df436a8af704a2 0x2bdc12880bd121e 0x279e242866e921f 0x150e33a86a30a85) (w 0x233467dc69711e5 0x150c43c866f1a1f 0x150e33a86770a1e 0x197c5ad86730286)) (q (w 0x347e33881410e06 0xf431784af1031 0x19dc38186711a3e 0x23d443886509a3f) (w 0x231c33686730cbe 0x347c32f814116b6 0x1a47 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16443498677),(7,1826969),(17,954875282531164297),(18,76473745663670770852094105),(19,7379494858986439647366),(20,435805674616520401644369838214),(30,5111768931523054136771221501960353),(32,227799102591674334600346345478),(33,9335174031210079281335),(39,95),(45,7933036814230610911367),(51,614090803226043739262900502617),(56,1085473624679514269),(60,4722929497701970985022),(61,869297544030847121),(65,842270998262898835),(72,623996742166765290613531672759),(80,999901931882307726),(82,999917329071677587),(86,614090803668765604178956517495),(96,963870386017198219),(103,138548129783824),(109,1139514622124392616),(110,4058765633058645860366),(123,5111781311830473432707066165133495),(124,797197611345199142),(136,66498926925102680015872140),(140,106115422855313),(162,9335101946125633388713),(166,222104838832168),(172,522480784532529207),(173,36272091640008663909163026),(179,8781690634857772138630),(185,1121529913448792245),(188,9335151511563211907253),(195,1058470721364090935),(197,131954281414705),(199,3947837442596651810822),(204,614087779435367828187683471422),(225,1842034374364004401),(226,1139516821147631786),(227,36876591447820373215338546),(233,9335174010866026815599),(235,106115490054297),(236,1080969476101775532),(238,131954281685136),(239,517972787999858743),(242,76171181365643983679062064),(245,15705161839),(257,40213650077513233851589110203312898182),(259,136355549028417),(260,21270163250966663798660212061060563016),(263,42041886216585948131368671177644187802),(285,8596759261230744305712),(287,544997681681326112),(294,8929246551057766998185),(313,5132048851040531244748123684634801),(314,549472143847866394),(315,549472143847800858),(316,549471593488007194),(347,41875144472763757057525538908229812372),(349,76169411027718040785748122),(350,563012083009732667),(351,508942495712018457),(353,105565600006207),(357,576496490458316848),(359,4722875425365827223584),(360,4169256928722756698144),(365,869295894427836561),(370,222656742391880),(376,26297235985448174767718406),(387,1094498966950027442),(389,1035947225669755014),(397,999887088743792779),(401,98967926169768),(403,1071983718934585510),(405,71939757236698559762514059),(415,139104932995265),(429,936862535504150670),(430,4612235521361185693756),(431,8966117537701804040339),(433,1071970524056518795),(436,101167352037529),(437,132505379938511),(438,116562259992721),(439,1121528814205788361),(440,4058747601066272358442),(442,132505379938449),(445,131955422773392),(446,117112015798416),(447,131955691233424),(453,8191327264458348347539),(471,4353827965996922167366),(476,14564352151),(496,126456051982451),(501,601692661014597149105536335898),(503,616559428347343398083524132912),(511,16913244316),(512,8191322754810400415879),(513,1085494518957400233),(514,63228093325386),(515,58830046748698),(516,463918595744325646),(527,35667370430758769427865673),(528,8596714223584733315110),(530,1053955574985613390),(535,76473745663675720600658103),(540,127008492806311),(550,9298244509318174679241),(559,74962293209714411527602344),(560,614090803816416128958354342056),(562,4501501009324950700111),(568,1139516821281800360),(571,133056611958907),(573,8707921672963121193146),(579,37480832969660159670714408),(585,8781708637711677890730),(588,133605830926517),(592,130304208887976),(615,4722875449006535335984),(616,4612194985665400274992),(630,138554706968699),(632,4722929496051293839389),(635,16912957563),(636,5132063721132004198084110181605548),(648,601697196663397760725157036166),(649,1139544311555875029),(657,1121515068766748853),(658,9335169527061300125869),(659,74962440810696296556298390),(660,9298262511619103187123),(673,5111781305480402722881836044656728),(674,5030607072813923998752366710890552),(675,14429921343),(698,76171477274742170976485495),(701,563012083009683516),(714,1085473625619234989),(717,8523413693780991590534),(720,1049460773398061206),(722,9335106446426121650314),(723,623994323835474682788256137278),(724,999902483919929498),(734,1139543209829400749),(735,1099011913835569335),(736,100066833784975),(737,9187564047075276095689),(738,136355885244595),(739,999887088743817363),(740,563008781253058586),(741,76473745668169972097417368),(742,7121280982050149761170),(743,9298276039463033012434),(744,224306009833544),(745,517964540521439261),(746,76473745650166568704188588),(747,15973671119),(748,1076485117055426698),(749,6789163015433541066887),(752,1117024661198004336),(753,1117010364996706320),(759,131407546204387),(761,1116992773347090489),(763,1116998270905163831),(766,1085496717980688557),(770,7084252354570109820987),(773,8486340029205837258813),(776,1134992872366907451),(780,126458199982199),(795,102266796204086),(804,1089988770453708864),(805,9187519004481060266153),(816,133056343752823),(819,136355683942519),(820,8634098644228005576842),(830,136355684073591),(831,1053948428227633333),(837,623996742129952822724016193598),(843,9664602161),(844,126457662546031),(845,14832836817),(846,16108011631),(847,576496490189684753),(848,138554707361915),(849,136354877808745),(850,42041865998561619303600773720333279393),(851,1094503917638443206),(852,119311441690777),(853,4722897968105123201083),(854,8486326530505945825414),(855,100617260703894),(856,100615380738099),(857,614091408353144440515695665359),(858,8523373161384681005198),(859,1094478076094898346),(860,508942496181977120),(861,8523395679932774555783),(862,1139543212648366256),(863,136354878636151),(864,131957100691567),(865,15436529703),(866,136351656632407),(867,136353804632183),(868,136354878374007),(869,9335174024610325127337),(870,1094477525801844870),(871,118209782169742),(872,103366643761291),(873,1135043461982617785),(874,5132051341428937266602425405735062),(875,38690090871220856651710520),(876,837771247731761298),(877,139104596893867),(878,1139543212648366288),(879,1121523864993988761),(880,1139547611231568050),(881,869296444452176025),(882,118208238657678),(883,4722659249834732945440),(884,1085473625417785504),(885,9335137998015349399721),(886,16913006721),(887,76169447916704787734986908),(888,1139531664957218976),(889,106115288629401),(890,80273946493006),(891,6825826766117115576342),(892,76171514118679177689751721),(893,35667554709024130031992854),(894,963875885588340800),(895,9187573042176412975271),(896,9335169496821240537242),(897,16644751479),(898,1121496924475826326),(899,999912927468429451),(900,999912929280393355),(901,999902483919929483),(902,481941790816600143),(903,9297861643419081662524),(904,131953543487632),(905,42041886290877463979905236828230713496),(906,999901932352118931),(907,1139547611231617208),(908,869297544769192109),(909,1139516821147631770),(910,103366643826827),(911,842270997189091467),(912,12886392895),(913,1116998272918937664),(914,16643973175),(915,16644489335),(916,1818735),(917,1139547611231699122),(918,1094504467595583658),(919,136352327803005),(920,837771247530205330),(921,1139547611231748312),(922,136352327802993),(923,9187528005075795230806),(924,16913465473),(925,16644964481),(926,1139543762806513837),(927,16644571265),(928,69823657405488097817395334),(929,1139543209829310624),(930,15704998011),(931,1089997560506671187),(932,122056327962763),(933,121508115734677),(934,128650578813027),(935,968389382498336903),(936,58827899101234),(937,869298644482162856),(938,7121285484550198460570),(939,4908892834447809662257727370649746),(940,138554170097787),(941,1085498366644265136),(942,594283158134581366046397169806),(943,16108044399),(944,1099011914909532372),(945,1917039),(946,16912711773),(947,1071985917487980717),(948,4464503913093844484121),(949,824256598411174023),(950,4612167955270737739855),(951,1116994424628682904),(952,4722911482202070384665),(953,517946946456313882),(954,1139547609419407541),(955,76171219038350535688724649),(956,623994626362167563072124059817),(957,999917325313589401),(958,5132063720829330120405174665535638),(959,864792845160382608),(960,7785075503138941591650),(961,36876591452328370553446455),(962,6604483882421530288226),(963,4058639514674745622545),(964,102816753819802),(965,4058765615465050193934),(966,1053945129088532618),(967,9187577560622870315190),(968,4722929496602458939421),(969,75264635255000071962632344),(970,35667112000678809152200726),(971,6604465837232668205078),(972,4827785482278861670435830085640214),(973,8966117537701803770003),(974,113810192121991),(975,1071985919098314891),(976,136350246838327),(977,623992508823044435406704328766),(978,549472143847866397),(979,1080992565912535083),(980,4353895506245692350514),(981,517946396499173414),(982,644075224014651434),(983,5313171260463544352782),(984,5132051341127333068558416144195767),(985,56628540211214),(986,5571448169104933314598),(987,139104060407989),(988,35667554925223303646330935),(989,8744306190573187645514),(990,1085473625686335657),(991,999899732926120074),(992,6161707975406034313264),(993,10402971706),(994,35666521691354353029759001),(995,83568722632727),(996,1139544860908855483),(997,1116998273120706712),(998,106115489964177),(999,9187564047073665196177),(1000,999902483919929501),(1001,69521425950599287017750671),(1002,16175194339),(1003,8191349782456284315798),(1004,8486371572000918790322),(1005,8191327264455261339783),(1006,999917328870744214),(1007,74962293218737005958660296),(1008,38690127728669760617431095),(1009,119311240364231),(1010,58830449401898),(1011,121510196502728),(1012,9298280542513911234761),(1013,124258908258418),(1014,8597205120342633013303),(1015,122058744225949),(1016,67103352950441144355512523),(1017,544997684567400496),(1018,7084382990303103352984),(1019,9187577558973267247304),(1020,1121515066820534441),(1021,1035928531555762310),(1022,106115020226720),(1023,136355885326525),(1024,74960522106096258303393944),(1025,999887088542425227),(1026,1094477526070509718),(1027,4501537042520552955954),(1028,1094477526070542490),(1029,869297544030929050),(1030,106115221528736),(1031,9039899962012462956604),(1032,139104060383445),(1033,1139547611231781084),(1034,977398780709625990),(1035,133605831188693),(1036,4722929497701635309627),(1037,4538191809097368862745),(1038,1121530462063894697),(1039,136905573990569),(1040,8154384215269987958920),(1041,1094498968359362743),(1042,8929264565456276480169),(1043,76171514199766513923891408),(1044,36876591438814822623879230),(1045,8892402629997260972201),(1046,563012083009732687),(1047,9187564047074940551344),(1048,869298094524833945),(1049,1139516820744831129),(1050,134702725243050),(1051,1040449725517127830),(1052,626470506330008331128635998352),(1053,69517957543829729566244926),(1054,1099011914909311159),(1055,133604756594739),(1056,1004408832393666729),(1057,8966176068551893532811),(1058,1094503917571096746),(1059,106115221495953),(1060,126455716831366),(1061,139101174431901),(1062,139101174341777),(1063,1094478076094898333),(1064,15772401871),(1065,999912927065718923),(1066,4722929497701635309630),(1067,9187577559523492823249),(1068,9187564043226314096808),(1069,8966176068551625236614),(1070,4706014259679983407852216439144582),(1071,576525630670757950),(1072,869298093719552153),(1073,1139547611231781052),(1074,1049444827861950624),(1075,8191327234217752035463),(1076,517970585956319287),(1077,69521425955105635693084872),(1078,76171477324290564715634866),(1079,1035929081647349928),(1080,517970587902730319),(1081,16175161566),(1082,869295345343209638),(1083,950360688727310483),(1084,15772475614),(1085,9187550532427432263849),(1086,9187550532427431993513),(1087,1121529913046130869),(1088,73450914556265487358607560),(1089,71939646596776410226475208),(1090,8781690634858375987335),(1091,1121530463808970968),(1092,698125018760708178),(1093,38690127728674708889518135),(1094,1099011914909556950),(1095,75264598406563314047271062),(1096,1080992019110232231),(1097,623997044361407791257462669479),(1098,1121529911972389045),(1099,544999334170386520),(1100,1094503917571096749),(1101,423388947474243613),(1102,74962293209729256948105416),(1103,8781713157805590560972),(1104,1049444828667314345),(1105,1040450275608510671),(1106,1121528814205984976),(1107,131402378166411),(1108,67102983740807103183405190),(1109,623994324130717185555184304282),(1110,101167352135815),(1111,1949903),(1112,1121530462130938039),(1113,16107184193),(1114,4501487490828480430159),(1115,8892402621749313249456),(1116,7896026202252887867535),(1117,1035929081647349937),(1118,128654404575387),(1119,126457998663827),(1120,128657021952147),(1121,562985691509030944),(1122,133605831123122),(1123,16175128798),(1124,316949526759185635189044404286),(1125,9335169527061703000269),(1126,15503966415),(1127,9335151511563212128460),(1128,103366643826845),(1129,75264598447077568751771816),(1130,9187573055923462799573),(1131,12282159242),(1132,106114483200145),(1133,133055739748507),(1134,1121502421430018193),(1135,128654404575375),(1136,76171513983567890065268905),(1137,76171514204269011489185972),(1138,837755303000883335),(1139,101167352135827),(1140,133603012305043),(1141,75264635322574957228515506),(1142,1139540462862344379),(1143,38689980154724318236360763),(1144,8966117537150907105427),(1145,7600707145441737531440),(1146,16175055055),(1147,423388948011114525),(1148,1139544860908806301),(1149,995410430440046736),(1150,999887088273989767),(1151,36876480744838482845556810),(1152,38689980177243965640654907),(1153,9187347846252058771629),(1154,977399328853729337),(1155,8855306451275012636816),(1156,1085473625619144864),(1157,76473745650166570851860680),(1158,8892402629447505019053),(1159,76473708675603182967513248),(1160,1094477526137757862),(1161,517965640368799818),(1162,999917328870269063),(1163,36876480744838482845556815),(1164,118761685926041),(1165,139103053611165),(1166,1949911),(1167,73450582019413521359142986),(1168,8929224049554385174726),(1169,1085473625686147217),(1170,118761685827734),(1171,1085498367919333575),(1172,1085498367919333552),(1173,118211191816345),(1174,824258249557745814),(1175,76171477315286115515269330),(1176,8966180598543021744334),(1177,103366643761309),(1178,8191327264457341984921),(1179,1139544311555596466),(1180,1139544311555612853),(1181,1085473625350676640),(1182,1071983720075436198),(1183,770194158744223792),(1184,1139516821147566234),(1185,833234654902837280),(1186,1053968764628787306),(1187,8523395679932774531207),(1188,73146911988722182323912850),(1189,8929066404872709161106),(1190,76473450479736795956920521),(1191,1139543212648243404),(1192,8965959886421984624774),(1193,1139544311555645621),(1194,5132051340522759500807407088009404),(1195,1058449279075721355),(1196,1080990368768385136),(1197,8633923006042299834539),(1198,623994324130717185556325417147),(1199,8929075414271926919334),(1200,1058452027854921882),(1201,8929264585249633525961),(1202,1004406083547447457),(1203,1040453574210543751),(1204,1121502422705299632),(1205,8781695141208057626792),(1206,1139544862318362829),(1207,8929061901822569136274),(1208,1089998115900416135),(1209,9187519002281500024982),(1210,75264524673627467636146349),(1211,136903762043084),(1212,71939646596776410427867342),(1213,136903761952921),(1214,1121502421899804825),(1215,1121523865061171353),(1216,1139547610493149365),(1217,1139539913106481325),(1218,1139547609687875765),(1219,465519862336850895076083253388),(1220,8929070911221921120426),(1221,1090000867967975594),(1222,1121529912375042229),(1223,1139516820946133137),(1224,1121523865061089449),(1225,1121523315305275561),(1226,15772475607),(1227,1121523865061040297),(1228,9335174030111171870889),(1229,76473745663680117640462504),(1230,977398780709626007),(1231,626472924476808980763803721880),(1232,8966176069101918019757),(1233,128654740119690),(1234,1085495067303846033),(1235,1080992568866226382),(1236,139104597278893),(1237,1094478076094898330),(1238,1121529911972421813),(1239,76473745663678468708729019),(1240,9335137998015013798060),(1241,623996742166850874949370306728),(1242,869297544769175725),(1243,8966153550553824026792),(1244,113809990828177),(1245,76473745663680668939780273),(1246,623997044324505297010300420268),(1247,1044962122311327951),(1248,9335174029561080512725),(1249,1121528814004134022),(1250,1139544861915488429),(1251,8966176071850697089197),(1252,121509726724252),(1253,477901681466657015689481388136),(1254,8965959893569615552647),(1255,1121502422705299616),(1256,121510599155912),(1257,623994928445571095741170696254),(1258,8892402627796627038377),(1259,569519521387309359251695526038),(1260,999910728445075595),(1261,851282596369686674),(1262,106115489988765),(1263,1085497268072095913),(1264,1094477525197996179),(1265,8781695141206782566535),(1266,133055471313042),(1267,128651249983597),(1268,75264524637588223847489704),(1269,1080994218402029740),(1270,63227824889878),(1271,999899733328871571),(1272,623997043402050974995499638963),(1273,1139547609419415733),(1274,9335174031760506552529),(1275,1139544311153000629),(1276,1139544312226742453),(1277,62126769504288),(1278,1121523865061171369),(1279,9335151511563211866289),(1280,58337496888945382551404692),(1281,1135041812513890484),(1282,76171514204269013099806900),(1283,1121523863249158325),(1284,8929061902373466046630),(1285,106115490054301),(1286,999899733328863374),(1287,8375353294700285845542),(1288,999912927468372113),(1289,8596759261230744076336),(1290,74962367014719950362837190),(1291,8191327264457341853834),(1292,999917325112164487),(1293,8191327264457945694343),(1294,1053955574717079606),(1295,16107815023),(1296,1121528813870317752),(1297,102815948316811),(1298,8781618566815152193671),(1299,563012083009585200),(1300,1058448728715903115),(1301,102816485294234),(1302,1071971074416623758),(1303,8966158069548157419667),(1304,12214722614),(1305,133605831155925),(1306,1139513521471725722),(1307,1094503917571219669),(1308,119311374639250),(1309,1139544860908757171),(1310,1925327),(1311,9187523499831867146419),(1312,1094478076094881962),(1313,12550627462),(1314,71939757254711858492162186),(1315,138553297895633),(1316,106114684625049),(1317,1117019163908300858),(1318,623996742166819333808791634089),(1319,117657945710681),(1320,4722915986902753198139),(1321,1094478076094660755),(1322,869295895300276381),(1323,626471110940451551490166153377),(1324,1121529913046163637),(1325,8191327264454791577735),(1326,106115221553297),(1327,869298644482097320),(1328,106115557187752),(1329,103366643761299),(1330,8892402629995650326701),(1331,623995230861970862932915314838),(1332,118209782145162),(1333,102816619585650),(1334,968391031765778567),(1335,41376724596111582761792540675497115783),(1336,59380809351227),(1337,73148498426729117535846543),(1338,752161615071543310),(1339,1103514961828012178),(1340,616564265231199967617458257975),(1341,626472622097820655264481108122),(1342,819734302320672783),(1343,4501501008774590709819),(1344,74961886894903797318549552),(1345,941365585442832528),(1346,1071983720074961031),(1347,574474002033319286908270280718),(1348,73148203409410185166446727),(1349,14429642890),(1350,15704997931),(1351,98416425255046),(1352,8966135548799832473746),(1353,626472622208523650349258907792),(1354,101167352037514),(1355,69521425950599287017750662),(1356,118210050654355),(1357,8781690629910171271334),(1358,15703957547),(1359,14899863658),(1360,1040455773166624934),(1361,1099011915446534322),(1362,76171514199768713148104873),(1363,1139544860371943580),(1364,73148498426729117535846534),(1365,134154512908402),(1366,6715110295418297516074),(1367,626471413319534461378024931483),(1368,9187564047074940698790),(1369,1049465171377447046),(1370,999887088743727243),(1371,122056059527303),(1372,9335174031210683580598),(1373,1071985919098724522),(1374,1085496717980573866),(1375,1121530463204548777),(1376,4722875446807444717585),(1377,1491007),(1378,1117025758159495184),(1379,1135040163179380859),(1380,9335169527061300076717),(1381,562985691509096480),(1382,9335169527061367193780),(1383,9298276039463032791218),(1384,64986847187276621310918807),(1385,12886425663),(1386,9187568552321285021865),(1387,999899733731573907),(1388,4501537042520553046103),(1389,8191331751561274769550),(1390,7933045809333962743950),(1391,102814740267142),(1392,102816283992218),(1393,71939609680763667063554182),(1394,1117025762320244814),(1395,8966189605742276296870),(1396,8486466149785069477952),(1397,8966189605742343676070),(1398,102816753819818),(1399,9187478466036227449016),(1400,76473487157030168680571050),(1401,121510397894802),(1402,1139544861848199306),(1403,999917327125766304),(1404,64986662719836433367130265),(1405,9335137974922652344489),(1406,1523775),(1407,999917325514940563),(1408,601708380518645410685210747014),(1409,5132063721132225743663878490030224),(1410,1572927),(1411,80274080784522),(1412,9799082127),(1413,842274846687953050),(1414,1089998668676251814),(1415,1121530463204679852),(1416,136902151184556),(1417,869297544769216672),(1418,1139543212648317098),(1419,73146948904731627220058258),(1420,67102983853399292890923142),(1421,1121523862846480534),(1422,106115288719532),(1423,9335151511563211866284),(1424,55617118610871343442477204),(1425,1121502421899878560),(1426,8375371309099063795754),(1427,1099011912359174291),(1428,1139540462124204220),(1429,1139525618113028267),(1430,1080992019110371495),(1431,9187577558973266985127),(1432,576522881690370096),(1433,5111783787106347402141972267663531),(1434,1139516821147680944),(1435,1121528814205984944),(1436,4722911481653858263102),(1437,1139547610761617589),(1438,9335174003719671251113),(1439,9335174031210079256727),(1440,1139544862318485692),(1441,4501537041969656291378),(1442,136901614297260),(1443,4243246590093725286470),(1444,4908912643605128467963932409708744),(1445,1121515618388508818),(1446,131957033476281),(1447,1094503917571219657),(1448,1089997567486255182),(1449,1121502422369714342),(1450,8523395679932774998166),(1451,1121523865061171383),(1452,549489737913221194),(1453,136349643120727),(1454,869295344739156113),(1455,40213812376412909845947128881006149782),(1456,134704335896755),(1457,136353804386393),(1458,15973228699),(1459,70428415494743934782554318),(1460,968376736503939206),(1461,43435071717393),(1462,1103488024195801264),(1463,1044952773643403353),(1464,1085473625149415592),(1465,132504104632497),(1466,869293696008683665),(1467,106114953126033),(1468,576525630670880827),(1469,65592121861922765657014416),(1470,119311374590104),(1471,576525630872207419),(1472,103366643605651),(1473,128657693171867),(1474,9298276039463032750258),(1475,102265051635847),(1476,74960522106096258035064984),(1477,1974479),(1478,1139516820879220912),(1479,869298094457921712),(1480,1004408832125173911),(1481,606663767453115159190724329614),(1482,73148498426729669506531496),(1483,569519521424225365398324953222),(1484,101167351849095),(1485,999899733328896147),(1486,1004403884255658145),(1487,1094498966211616915),(1488,999900284628238483),(1489,1089997567486001239),(1490,1099011914909589718),(1491,999899733328871577),(1492,8781713157805590397100),(1493,9003105614086855344295),(1494,73146875104243433854083241),(1495,106115221594269),(1496,1121530463808970936),(1497,113259362263121),(1498,9298280542513239957673),(1499,626471412470831097305934168220),(1500,117655462412310),(1501,133055268978710),(1502,42041866003509752425006521949716119702),(1503,4501501009324950544426),(1504,128103306305670),(1505,9187564022332975931565),(1506,9187564044323611140274),(1507,1053945679448522924),(1508,76171477315281164759933111),(1509,42041866005990771028660504276531085462),(1510,9335169527061702738093),(1511,1139541010403442861),(1512,38690090848697359345778705),(1513,4612194984014454849553),(1514,8966153550553824026801),(1515,842273747646120104),(1516,4612194984015327404061),(1517,55617339886204341138620430),(1518,6899906535768945041562),(1519,74961592138866218084008086),(1520,1094477526137757831),(1521,6899911046515666509959),(1522,76473708765672976156090523),(1523,76473708734137883092770989),(1524,626472622208523650349258932396),(1525,1139547609755197624),(1526,136903225057464),(1527,626472622208523650349258932401),(1528,968375087236792467),(1529,8523238036351483216022),(1530,76473745663680668939780263),(1531,9298280542513306992820),(1532,968374535937212561),(1533,9334894775044209442970),(1534,616567892008974100318041473176),(1535,73450434724720396893134986),(1536,1099011915446182035),(1537,869296445190471852),(1538,1139516820879220896),(1539,1139516821281865896),(1540,76471679376112044857458838),(1541,15705358447),(1542,8006841801074392891543),(1543,58827831902222),(1544,517973337956999227),(1545,139101174472872),(1546,1139544861982597307),(1547,1139547611231748280),(1548,59380809154619),(1549,13825302603),(1550,76473745654669618575777965),(1551,576527830432464958),(1552,128655343706227),(1553,626472924476826999561903341719),(1554,517946396499173398),(1555,1085495069049110694),(1556,106115489988753),(1557,67103352950441142341681286),(1558,4722875425365827223608),(1559,7600707147091004948528),(1560,101716906614956),(1561,770176013581025318),(1562,1135043461982658745),(1563,36574359938862522525212697),(1564,1121523315305357481),(1565,576527830432464955),(1566,1826894),(1567,1826927),(1568,139104664068210),(1569,576529479699906619),(1570,1094498968627724434),(1571,136905640812658),(1572,1121528811319722141),(1573,623997044361412290459647566007),(1574,9335174032310597722319),(1575,770182610516664346),(1576,1121529912375124149),(1577,9335137998015349260457),(1578,119310837670039),(1579,121510196510876),(1580,4722897970854976274491),(1581,75264192533143951865381008),(1582,70376663924795),(1583,1139547611231649980),(1584,563012080190840864),(1585,9187564043223831052456),(1586,563012083009577019),(1587,549472143847866410),(1588,4501523500931586908202),(1589,9335174031210683621558),(1590,9187577554022981533865),(1591,950361788171845811),(1592,1139544311153205436),(1593,1085497268340654256),(1594,1139543212648169648),(1595,851247403742150682),(1596,1071985917487882413),(1597,9335133471322756522128),(1598,132503232192657),(1599,623997044361407791257462661287),(1600,139104060121269),(1601,15705161803),(1602,9335174031207529119901),(1603,626472924366146514227314466984),(1604,9335174029561348661427),(1605,9335147005214604058805),(1606,4722911480553876881456),(1607,1080994214576455824),(1608,103916131229862),(1609,4908803693395658425369827245162510),(1610,355818458644299790),(1611,623994321104969183787613618208),(1612,9187564043225643098295),(1613,75264229273503114548084790),(1614,75264672256576809529155728),(1615,75264524673617020665036969),(1616,1121528813870096557),(1617,131955220668523),(1618,5111783772597318875670584388583580),(1619,8781708637711678005421),(1620,869297544769151130),(1621,1687663),(1622,5111783787408652625982233968566452),(1623,69520835262927376313204798),(1624,15436726383),(1625,9298262516566905512115),(1626,16107184253),(1627,1121530463137374361),(1628,9187577548526832779416),(1629,75264192524147749270519960),(1630,1139547609419391129),(1631,9335174031210079502548),(1632,16242262139),(1633,139100906021032),(1634,71939646596776408078753959),(1635,126457193234599),(1636,1917051),(1637,8781690634856765464745),(1638,16980484207),(1639,569517707998579937309006938246),(1640,1826902),(1641,1058448728246075526),(1642,72846267003352858939023528),(1643,9335174027360647741624),(1644,1053968771004162154),(1645,1053912689468366910),(1646,8965959894120512241802),(1647,5111783787408652634993281514004624),(1648,42041764586509974009436310024257536146),(1649,1040432681274458250),(1650,70729023212776857545719870),(1651,8191322743814277562525),(1652,999899733328797831),(1653,481919248948838414),(1654,1117021358435156071),(1655,134702188298408),(1656,73450803871286449283686566),(1657,1121528812863299737),(1658,8486502173640259534995),(1659,9187564034427402395801),(1660,1035941177416278155),(1661,927820696465055851),(1662,623994626214584615929455706284),(1663,9335147005211651268781),(1664,76171292838831029789089975),(1665,1117005966950203407),(1666,9335174031210683146397),(1667,119304729845782),(1668,4722911475606074622008),(1669,118210453250190),(1670,1040455773703315625),(1671,8523395640344315830379),(1672,8892407134144026869920),(1673,1121529912375025817),(1674,329430221617547430212364291631534302306450),(1675,1135039063197180016),(1676,16913350779),(1677,131957099815024),(1678,5132048859806202699172864824107169),(1679,41875712499084877746781964079815721054),(1680,76171219038350535755800752),(1681,41875712504036637903923485179412217950),(1683,9003105606937009897652),(1684,9187573055923462537397),(1686,8781708649257221292202),(1687,1139547609016713330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d64692ca510c5d 0x348c4398d010ec6 0xa1a68fc7031a3e 0x6a42378c090226) (w 0xa745668b351526 0xeba549c14318f6 0x233421f865105de 0xe142a484450d46)) (q (w 0xa0c56482290836 0x8e412884a102aa 0xa742d78acd1526 0x19cc0a08b5b0cea) (w 0xebe0a1867118f6 0x12bc1d78c590c5d 0x2cd21d7c6730ce2 0x2bec0aa4a9384a2))) (q (q (w 0x2bee14e8bcd0cfe 0x34925adc44509d1 0x19bc3b1856715f6 0x197c38183af10e6) (w 0x23ba1d7c6731a3e 0x2a02477c2c5094e 0x19bc42888791766 0x23be253869711de)) (q (w 0x21cc337856f183d 0x18bc16288ef0ce2 0xebc2d784a714ae 0xebe0a187031a3e) (w 0x2a4a540c1c117a5 0x250425081a309f2 0x177a27cc29d159a 0x19b22f6c5ed0ad6)))) (q (q (q (w 0x8ea549c66f10f2 0x19c466f84850d2e 0x1d8c33b82551896 0xebc0a18d250cde) (w 0x1d8c33986770abe 0x2ecc34b8a128477 0x2144253867119be 0x50c12a85af10e6)) (q (w 0xd6a11dc3af0476 0x23b45c183fd0676 0x338c0d4801b0992 0x3bc0788c09046a) (w 0x83c08981150f86 0x147c2d78271027a 0xa7412a8b3513fe 0x19bc2b38d25067e))) (q (q (w 0x19c463d84af0ce6 0x83e1d7823b067e 0x2ecc509c0510811 0x118c4288a930ca2) (w 0x19c432f85e5041e 0x50c1d7823b067e 0xf6680803c841f 0x1ca443988790b4d)) (q (w 0x18ba11dc62f058a 0x19dc01e84639032 0x1c4a01ec20f0e52 0x942d78515085e) (w 0xebc12a820f007a 0x231c6878670804b 0x19dc43c866f0286 0x14ec339866d085e))))) (q (q (q (q (w 0xebc32f80250a6e 0x1a7443c875e804b 0x83e24287f2807b 0x19c433a8067112d) (w 0x19d433986770a1e 0xebe2a1867080cf 0xeba217cba119c5 0x3c421743af96c6)) (q (w 0xebc0548253024e 0x19c33686730cce 0x199c60f4067804a 0x12bc33986770abe) (w 0x19c31782c50ce2 0xebe02a800880cf 0x150e674812913de 0x2e6c2d3c7490011))) (q (q (w 0x150c3e187910c12 0x92c589454399d2 0x24ec48481550e27 0xb1403c86768f23) (w 0x1e44317866d0972 0x19c46386730cce 0x19cc33b850f0a86 0x1e72033c0250cea)) (q (w 0x12bc0db40798172 0x1e461f986028a87 0x19d4339870f0ced 0xa5c47081548e1f) (w 0x12bc69287f3834a 0x19dc33885370abe 0x954171865f0ce6 0x157e0128067139e)))) (q (q (q (w 0x23860a8817b11c5 0x83410d8bc50aa9 0x112c5ca4afb84aa 0x23842af8afb11c6) (w 0x9544e782e30fe6 0xb8a033c02500ce 0x301416f829d175a 0xabc0aa802500ce)) (q (w 0x940338c0505be 0x12845eb81c48abf 0x238e5668bef0922 0x55429281c91605) (w 0x30142af825105c2 0x9446038067004a 0x940338c050abe 0x24ec3a181548abf))) (q (q (w 0x157c581cc0515f7 0x9ca2afc02500ce 0x9544e782e3053a 0x940338c050abe) (w 0x1adc0cf8b1c80cf 0x1c0c231867684e7 0x18c45e8862a88c7 0x157e31c86350bbe)) (q (w 0xb7c170827308c5 0x9ce3948067004a 0x18ba07bc0f717a9 0x3dc231c66f16f2) (w 0x2eb6033827305a6 0x1e4631d87910af5 0x2b25d5cbab0b5d 0x2f1635f8b5d119a)))))) (q (q (q (q (q (w 0x7c410d8bab1921 0x1afc5e281551757 0x3dc0d28025175a 0x2eb6033827305a6) (w 0x9cc16980f70475 0x2c7207bc067175a 0xa343c8423b8532 0x55415686330c6a)) (q (w 0xb8c11d87fd04a2 0x1e46139802501ee 0x1e443d1c2c50f45 0x9cc07b82e30476) (w 0xab42ba4791804a 0x9443fe879102aa 0x9407b82e30476 0x1a8c2a4457584e6))) (q (q (w 0x8e433a86bf149e 0x9407b82e304a6 0x18d22a4c57510f2 0x1afc2a4868f1032) (w 0xb8c11d857510f2 0x1ca4139802501ee 0x24ec4d9862e81ef 0x8ee03380f7004a)) (q (w 0x21cc3d188c70d7d 0x3dc012893b1366 0x3de394823b00ce 0xb7c14e870308c5) (w 0x8ee07b802504a2 0xa7435b832305c1 0x7244774273980a 0x118e338862f02aa)))) (q (q (q (w 0x18b431c87710be9 0xb844ff850d0472 0x94c033823b04e6 0x94e01280f705be) (w 0x129c12982c519c9 0x9411d82730b5e 0x2b2129c0f700ce 0x1afc0aa88cd0392)) (q (w 0x9cc60282e104a6 0x9403380f70476 0x94602823b180e 0x1a8c61740ad81ee) (w 0x129c5bf423b8ce2 0x6ec2af86bf0b5e 0x941288b5d05c6 0x21e42d788510f62))) (q (q (w 0x94e07b8067015a 0x94602846305c1 0x16bc42887b10d7e 0x3dc03380ad10f2) (w 0x30141298c0704a6 0x552033c02501ee 0x2bec03340ad9276 0x9601280f7180a)) (q (w 0xae2033cba30cbd 0x7d400440f7827a 0x19ec25b865684a7 0x15262d584638d32) (w 0x7dc5e48a4d10dd 0x15d6439855f882e 0x19d433b820f0cdd 0x6ec107c6710cda))))) (q (q (q (q (w 0x18b634b86708beb 0x83e107868f8286 0x300a2a2c5450ced 0x1ff417082e30532) (w 0x552107c5f5041e 0x8c40b781f51a2a 0x50c05e8711046a 0x17d60128af7004a)) (q (w 0x8ee0a1868f0475 0x83c42885f505c6 0x19c42a28674841f 0x83c11c867d0ce6) (w 0x15162978854841f 0x157c4e38b1d0121 0x5bc5ca4091841e 0x151c2d5420f9412))) (q (q (w 0x2bf42a2866c8abf 0x19d433b80910e52 0x23340a18cfa8123 0x1aca2a2c8790cde) (w 0x151404845ab898e 0x20922a2c6710cee 0x2dc28845f584a2 0x299c526867f017e)) (q (w 0x144643c85af03ee 0x1a662a28af70049 0x2b145728bd30d09 0x1a160dd89d30a5a) (w 0x1a16342875305c1 0x1a2434988c90cb9 0x944125868b0d0a 0x1a642a386a1007a)))) (q (q (q (w 0x151443c841b0b56 0x5522a3c0250122 0x92c2a2854700f6 0xf2a03dc69904a2) (w 0x2fe456b808b0872 0x25c405e81270e82 0x1ec01285450122 0x6945d582b880f7)) (q (w 0x239221cc2df05c6 0x30d428445478066 0xd7c0fc83cb086e 0x151c004838d15ae) (w 0x2f4093812b0066 0x1ec28884390a13 0x10e62a28091004a 0x33c411b4511827a))) (q (q (w 0x251c0b28305169a 0x39c0958009122a 0x2f457b8b9b024e 0x151e479866e8a8b) (w 0x94288854500f5 0x1ee33a84390122 0x24657b85450a11 0x275a21cc8f500f5)) (q (w 0x19bc20980bd0f02 0x10e42af866d10e6 0x2b1c60586730a1e 0x9403d88730cfa) (w 0x92c52a44398cee 0x231c21c86748a13 0x14bc5bc443980f6 0x18bc33685118cde))))))) (q (q (q (q (q (q (w 0x157e40b85ce8a8b 0x1ec2ba88730a89 0x1ec46386750872 0x10e6259865280f7) (w 0x7141158be51779 0x53c4da849b0942 0x13e45f48acd17de 0x347227cc29d0cfe)) (q (w 0x151603d802505b2 0x151459a8b8f1805 0xa7401284f90a4a 0x94447144f980f6) (w 0x13e4170871305be 0x295a27cc07b053a 0x66c0a782730d4a 0x1ec4142803910a2))) (q (q (w 0x13e42d781f70d6e 0x335227cc07b053a 0x1ef45e681550496 0x1df452b4545853a) (w 0xe445f80090172 0x9cc20b82850a16 0x21cc2d781f70d6e 0xa7427c87bd0a8a)) (q (w 0x240433944f980f6 0x19f401e8afd0c5e 0x27140aa403d89f2 0x19b428886748a8b) (w 0x214411d45118c5e 0x338211dc4f90a22 0x8ec57b451199ea 0x9442884575804a)))) (q (q (q (w 0x9401e823b0aea 0x19ca01ec07b09f2 0x19d211dc62f0ad6 0x101a288c66d0a5e) (w 0x302c528457581c6 0x21cc337862f0ade 0x19b433a852f007a 0x1a94012403d89f2)) (q (w 0x13e603d803d10f2 0x17942d5c0511929 0x19440a1868f0b9f 0x63416285af098e) (w 0x107427c8a930c5e 0x94413944f9807a 0xa7417082df17de 0x23640aa4685980a))) (q (q (w 0x13e448780248d13 0x9601e88c700f6 0x342201ec1f517e1 0xe8c5ef407b888e) (w 0xd7c0fc80b70a0e 0x9244fd4447871a 0x7dc356880489f3 0x1a4e09d89ee8d17)) (q (w 0x1a660fa80b70ff5 0x3112352c13f0e29 0x1ab60788843082e 0x1ace14382a517f5) (w 0x1ace359819117f5 0x15401a8a350295 0x1f42389c12d024e 0x94c1424753854e))))) (q (q (q (q (w 0x1df60fb8c4484a7 0x141a355c6ab0c55 0xa9c12947818712 0xeae1d5810e84a7) (w 0x2e5a3c8c139174d 0x2a5c1ca82e90736 0x7e445f850a8f47 0x2c540d089b09033)) (q (w 0x18c425b862a904b 0x21de04688769193 0x19e2471c2111475 0x12dc32a44398872) (w 0x2e7a21cc4390962 0x205c1fd48e58112 0x23ce27b8a5091df 0x1ac616686b104e9))) (q (q (w 0x2212480c9a9176d 0x2f82442c165098e 0xe543a7490f9792 0x2a224d9c00514da) (w 0x2d3411949c7800a 0x2a8426385010882 0x1e0628d87808467 0x142a087c099021d)) (q (w 0x16924e9c1f9071a 0x17c19545a583ea 0x2453488f08657 0x6fc26648f18836) (w 0x7dc078871e93af 0x2fe43a0471f96d2 0x28d62098b468e83 0x1e6a47ec0bb11f9)))) (q (q (q (w 0x29c3ce479b816a 0x207c3fa85049477 0x112c4bc47f58aae 0x309c0b78aa4949b) (w 0x3092527c8590896 0xa442bd4a55813e 0x299e14682ca94af 0x187a544c489113d)) (q (w 0x17dc30a4a938a66 0x187c2e486008bef 0x12b43414ac58c4e 0x441e44ac79946) (w 0x16cc3464ae5802a 0x10e40cc45b18b62 0x196c29786528333 0x185429e86428cb7))) (q (q (w 0x2bee02788b48d1b 0x1b3c1e48ae50611 0x2bec3374afd817a 0x2da629e885e95f7) (w 0x19043388a570cdd 0x2e7e06f8406972f 0x1a1a5d1c25f175d 0x196c52846879526)) (q (w 0x2a4e0c68b6a8cb7 0x2eae17382e907f5 0x12fc435838115f5 0x2eac27b83f1123a) (w 0x2bee138840d0ca2 0x4de2fc81370bc9 0x2bec5d6c4bd1239 0x2ede0e88b2295f7)))))) (q (q (q (q (q (w 0x2ef631e84b30c89 0x24c420a834111dd 0x22de19d88b691df 0x2f1631e84b70c85) (w 0x291a5e4c4110abd 0x19ba523c82711aa 0x22725e9c651080e 0x30ea44ec33b0682)) (q (w 0x31e445b4bd78d92 0x2146674be9866e 0x9c44794bef800a 0x300e22b899097f7) (w 0x22c42ab8bef0db1 0x2fbe1ce83a70a0e 0x19523b6c04f0ed9 0x2fea563cca3158e))) (q (q (w 0x2fee0278ac70b62 0xc2618480fb14b5 0x296e57d83f1172d 0x16c4613c0250e4d) (w 0x2bec5fd840d009e 0x118c5284a5b94b6 0x14bc3364a51809e 0x16c413884f714a2)) (q (w 0x296c57d88ef0cea 0x29461c681fc8b63 0x23bc57d8ac71885 0x9c427b82c50a92) (w 0x19c22a4c04f15f6 0x2e5a52dc66f0af6 0x2fee57d83f111de 0x30be329853d0c2d)))) (q (q (q (w 0x30d633c853d0c3d 0x1cc2625c2910d19 0xc241e44c59810a 0xc2620680bd15fa) (w 0x9c427b880f0fed 0x2fec5d585b115f6 0x2fec2a483091896 0x191a2a4cbab07fe)) (q (w 0x2bec2a485b30b6a 0x205c21385528a93 0x109c28245b5874e 0x203e45885530b9a) (w 0x244b3c40d12cd 0xb7c133898701ce 0x203c2868579051a 0xfc42da83fb0686))) (q (q (w 0x16bc3cd827109ee 0xffc5d1813d081a 0x1324191847e8b6b 0xa3416f82e104ca) (w 0x13ec3f383410af2 0x2fbc435850d07f6 0x4f45d185b50fee 0x10342d783ff1756)) (q (w 0x2bec13884f707e2 0x140a2a4c5b10a92 0x29422d8c5530852 0x155c281850504be) (w 0x14f431045b59162 0x1fe4591480f8cf6 0x14f42ee47f984ca 0x2bec65a85488bbb))))) (q (q (q (q (w 0x16c62d883c28a93 0x118a2a4c5490ced 0x23ca458c4a70fbe 0x13c1388ac70dda) (w 0x1c8c52b868691e7 0x4e404888f30bc2 0xffc1f888c704e2 0x2eac1d083e711de)) (q (w 0x279c33840918a92 0x2444138b968bc3 0xfec19d83f111de 0x15e2048c5490742) (w 0x19bc1488325123e 0x1944376804f0c82 0x24413884f7082e 0x222c30d409187e2))) (q (q (w 0x8e457b89048d0f 0x23ce5cd8bf88e47 0x4bc0df872303c9 0xa44439867118c2) (w 0x3ec09541e58c82 0x242391c0bd0d9e 0x49a048c54903ca 0x7961f380ab173e)) (q (w 0x6ec13286890a8d 0x296c14682e105be 0x7945d18c490ce2 0x7963378651027a) (w 0x792344c04f184d 0x31220f2c3a107e2 0x7941ff491f827a 0x79604885491756)))) (q (q (q (w 0x2f5a4f3c25519cd 0x13dc39c80251162 0x1a1a458c04f04e2 0x16cc4f3804f058a) (w 0x32c409e891f0ce2 0x22c413884f70cda 0xcec1a081e511de 0xe841ff8bab07f6)) (q (w 0x140a048c0910a92 0x103404841e58a96 0x2f454840918cee 0x19e22a4c79b078a) (w 0x81c323467999da 0xbf420042078e6a 0x3cc67c83c88803 0x196a323cafd017a))) (q (q (w 0x7ac39f82710e8a 0x22d433c465b809e 0x1cfc02783f1183e 0x15241c0865b8cb6) (w 0xb140f588c7082e 0x182233cc2710e8a 0x306c44d45758aea 0x1cd6027866f0c12)) (q (w 0x1cd244dc7271875 0xbec48d48b187e2 0x307c39380bd0792 0x1d141628ac70e7e) (w 0x244458867904e2 0x1d14162865a93cf 0x15241c08679158e 0x103413889e7082e)))))))) (q (q (q (q (q (q (q (w 0x122425e89288a93 0x21e4658883a8cb7 0x19d439f8549058a 0xff22a4c571009e) (w 0x24c420a83410a26 0x152620685488cf3 0x182241dc2e71391 0x1942498c04f11ee)) (q (w 0x10b41e445758aea 0x2b42216c0bd0b5e 0x10a455383c90426 0x10b436c872b0f02) (w 0x145440f85530e2e 0x1b64282442d8f36 0x1e6c21684170c8e 0x9c441d87170a2a))) (q (q (w 0x1cc2216c0910a92 0x105c5b38505071a 0x10b448d84510b42 0x14542a9871704e2) (w 0x3202216c0910a92 0x2ae413585af08da 0x1d9c15a4731817a 0x1fdc3f38213097a)) (q (w 0x1454138883b154e 0xad61ce871710f2 0xb4632082d10ce1 0x1cc23f3c1370c81) (w 0x14f430d47319256 0xc4c39885a09393 0x2d9c15a83f91236 0x207c38b842d10f2)))) (q (q (q (w 0x2442a485150aa6 0xf0462c86e0856b 0xad620682b48783 0x2a9c155864703f9) (w 0x140c1c685050a26 0xad413888c7082e 0x226a0fec83b0122 0x9c439487450e76)) (q (w 0x13c216c73b004a 0x1f920fec2b503fa 0x34442d74549831a 0x161c323c2b1027a) (w 0x7f404882b50562 0xac44ff89dc8e53 0x24415a872903fa 0x117c45084e883fb))) (q (q (w 0x20ec594872996e6 0x7f428e87ff0afe 0x1b52398c2b50122 0x10b236ac7bd017a) (w 0x10b602782b50e62 0x49c18a80ff01ad 0x4f440080ab1256 0x1ffc15a891b07f2)) (q (w 0x7f4048842d0a3a 0x3fe0e584e881af 0x35c01286d50e75 0x24415a81fd0ffe) (w 0x5c0b340d7809e 0x105417d893d0792 0x1cec62e41678986 0x21cc50f86790d92))))) (q (q (q (q (w 0xbb20fec09101ae 0x122425e8955129a 0x13c50f8b7e862b 0x59c36483150e76) (w 0xfe41fb82b105da 0x35c04882b503fa 0x94439873a82cf 0x13c15a80d702ce)) (q (w 0xf041e340d7881a 0x10a4176839d0786 0x218c20b834108a2 0x97c0aa8c13138a) (w 0x1c5c2a9881f0b6a 0x9c415a80d70a2a 0x19e444e40d78122 0xff445881679076))) (q (q (w 0x7f604880d70742 0x19bc32882c510bd 0x14bc463866c856b 0x253c39f8675056a) (w 0x35c04881fd07f2 0x225c41f827483fb 0x19b4071828f0702 0x190430486711262)) (q (w 0x22c433c85710cea 0x2440fe83cd07e2 0x13464a427581ae 0x6fc0c686510e46) (w 0xb1433782b50e4e 0x2d3c03d866c862b 0x1aa42fc8249062a 0x19d432086711236)))) (q (q (q (w 0x7f410380d7079a 0x1034048827507f2 0x7f634482b480f7 0x212c3238c811001) (w 0x3fa103c2b1027a 0x24e40aa40ff892e 0x231c10384170f7a 0xc7407f840d0562)) (q (w 0xfe435482ed0d36 0x1ec06b83a11162 0x10340fe40ff8122 0x3fe03d80ff0e76) (w 0x7f64a783f902cd 0x140c1048411083d 0x14bc44b850d0732 0x19b435183310702))) (q (q (w 0xfc433c83fd1262 0xe841e6857309d6 0x19c4256873b0cea 0x35c07f865103fa) (w 0x120c4e542078122 0x1b5c28682390b0e 0x19b4351852f112e 0x81c158891b169e)) (q (w 0x7f439d8671095a 0xf3407f86750ca2 0x1ee048807b01ae 0xf64048891b1161) (w 0x11f207fc0d700f6 0x15c414684bd189e 0x112418641fd81c6 0x3142e8836705e6)))))) (q (q (q (q (q (w 0x22cc37382cd0386 0x24c04a81fd0ce2 0x1904071813301ea 0x19442fc86090cda) (w 0xa341ee83cd058a 0x19400f80408127 0x1a3c2f28bb300a2 0x1944171812f0286)) (q (w 0x26ec30480e30ce2 0x17e40aa816d04ca 0x7e28a89c5067e 0x7a020c1cf1645) (w 0xa341ee80930556 0x2a9c1988341066e 0xe841f8867907fa 0x35c03d80910a2a))) (q (q (w 0x1ec1ec891b01fe 0x66200fc09101ae 0x1932032c04f0e42 0x1ee39786950b72) (w 0x21b2048cad310bd 0x196032883d03ee 0x24e40287db0d15 0x13a204ac2c1059d)) (q (w 0x157a062c45f10ca 0x307a06bc3c30866 0x22d461a40f59a32 0x2d5c22b89e881ff) (w 0x70e38f80088333 0xf9a0fec40d118d 0x81e5d583a1104e 0x826337872710bd)))) (q (q (q (w 0x2012124c6cd0f19 0x2213ac165017e 0x26ac01c80eb81d6 0xcec10342b58d6e) (w 0x291c1d083dd07f6 0x18cc5258090840f 0x10343bd40918c56 0xbce3908c1e859f)) (q (w 0x346403d841700c9 0x205c00f807b0122 0x18ba032c1fd082e 0x2da430d4091803e) (w 0x3d2186c66f0cda 0x1bb421c8d1901fe 0x1a7c2f240f5809e 0x31f418ac90501ff))) (q (q (w 0x21ac281854b09d2 0x105c52c80f50702 0x1c8432886410dda 0xd0419d8bab07e2) (w 0x7f420b881707f6 0x3d620680650122 0xc240fb80bd111d 0x2a3c3a487e68613)) (q (w 0xa8c05d88df0516 0x4bc09485a9024e 0x3a4167830901ea 0x1940488bab081a) (w 0x1961ff81fd082e 0x223a07ac04f07d1 0x3a416743098772 0x2f1c0f98154859f))))) (q (q (q (q (w 0x3ec4d5876e86cf 0xd9c0e58071136a 0x12fc3bb88c7001e 0x16b43f743678536) (w 0xfec19d83410fbe 0xd9c20b88171756 0xd9e1ff80650122 0x18ba1ccc9c90cd9)) (q (w 0x1941ff801f0fde 0x16b45b988b68783 0x18bc52c83fb0782 0xd9c1038417102e) (w 0x20b2032c065003e 0x18d43b683811792 0xfc431586330c76 0x20f43ff82b4840f))) (q (q (w 0x237c094436784ea 0x40415181030516 0x16bc06b850111a2 0x7c1ff8065040e) (w 0xe8416783e681af 0x1941038bab01ae 0x35e206801f07fe 0x1c8403d82090ca1)) (q (w 0x7c10380d706ce 0x19c203dc06507fe 0x35e33b866f105a 0x81e320890505a1) (w 0x35a168c23913f5 0x35e03286510822 0xd9e02783f11111 0x8ba1e0c5e10ced)))) (q (q (q (w 0xfa60fb8b4502c2 0xad2075c0ed01d5 0x6142e7441f84ea 0x16a409d82870316) (w 0x18bc216c65101d2 0x107e317841f0e42 0x107c1468a5b0ced 0x288c0aa441f87e2)) (q (w 0x3ae07582488893 0xe0427f83670f19 0x110c3fa8017078e 0x3ac317830504ea) (w 0x16b4007864b0892 0x3ae3178a59083e 0xad615a87210859 0xa1c0c5893f0259))) (q (q (w 0x261c563813b0176 0x1413a872101d2 0xf7452c8343056a 0xeec0f2843a856b) (w 0x2a1a0f2c5ad076a 0x1d240aa818b08a6 0x49c124804d077e 0x79452c8ac70252)) (q (w 0xc2441143678e42 0x58c21f430983ee 0xd9c182815508a6 0x40415181030612) (w 0x296407581e5056a 0x35c40b83fb0c5e 0x34641ff801f00f6 0x10343f7407b80ca))))))) (q (q (q (q (q (q (w 0x7c03d862f01af 0x3a450c407b87fe 0x1ec264891c81d7 0x3ec170406580ca) (w 0xe741d0886a80f7 0x7960278cae82c7 0x2e1215acae501d5 0xa14145829f08ea)) (q (w 0x11fc15a885a86cf 0xf9c43583670a02 0xcdc07482cf0b5e 0xffc0b183fb0682) (w 0x1944778bab0122 0xe9c2df4367881a 0xb0c44543b5873a 0x13dc46486310c26))) (q (q (w 0x1bb403288ef003e 0xad400442c3809e 0xe3427d847f032a 0x2e0215ac86b0fee) (w 0x4a409680090206 0x1882075c0e901d6 0xc521ddc67b02ba 0x2ec0048749026e)) (q (w 0xa1c4f08103024e 0x1eb4075410381d2 0x6fc0818185032a 0x1c84179880f0d1a) (w 0x32c437682b507ba 0x21ac27d87f68207 0xbce619847e856b 0x40c18ac5630ced)))) (q (q (q (w 0xd041b383ff10e6 0x58c1fd82c3066e 0x40e0328bab11de 0x242161ccb50ced) (w 0x40e1ff810301ae 0xefe02786870cd9 0xe9c4d6881f17f9 0x103408143c7873a)) (q (w 0x107e25e8be88207 0x22dc20f8b4517a9 0x334c23f441f897a 0x24c15a835f017e) (w 0x1adc0808808856b 0x16bc15a830908ea 0xcdc1a08bab07fe 0x40c1da83fb083e))) (q (q (w 0x406032836711de 0x2d145f0803d19a5 0x4042d6847d194e 0xed41fd8341066e) (w 0x40c03283670122 0x1c9c39f8cda807b 0x1cfc18640658ca2 0x1c8403241018ca2)) (q (w 0x40e33c803c80cb 0x8fe338823f0ce9 0xff40b382b58c36 0x194081803d02c6) (w 0x49a032c40d1076 0x17940558ab70f86 0x182409981350bf2 0x7c032840d025e))))) (q (q (q (q (w 0x231c11f401f8c82 0x3aa032c1010c36 0x16bc42d8a7b122a 0x3a4143828512ae) (w 0x7c0488065054e 0x4bc3e84065807a 0x7c04882a700ca 0x1c842068641007a)) (q (w 0x231c39d8208803f 0xd0439440658ca2 0x13244a983fd0676 0xa742d7841702c6) (w 0x7c03280eb807a 0x3052032c83b0122 0x11d423681c509fa 0x1a3c5e885e48203))) (q (q (w 0x19d40a1866d0ce2 0xa7440086510e76 0x504430416790e6 0x64c14e81670413) (w 0xff41a0833708fe 0x40c08089530a26 0x7c04885af00ca 0x24400f80d7007a)) (q (w 0x26ea00fcac3081a 0x1640a5406582ee 0x4b438981270012 0x140c55787f50772) (w 0x145425f87d502c6 0x7c04885af1076 0xe841e340d7807a 0x5f4584806e8203)))) (q (q (q (w 0x109c0aa8c1703b2 0x4b43898b0682cf 0x59c2818aaf0772 0xa94150814b0f26) (w 0x1a7a0ecc515154e 0x19042f288b3026e 0x109c0b38c170472 0xee409341678992)) (q (w 0x59c2818aaf0fea 0x300406b84c903b2 0x2a9c15282a10b5e 0xff41a1833b0a2a) (w 0xf400f80910202 0x40606d8aa681af 0x7c28a809102c6 0x4020b3c83b007a))) (q (q (w 0x9840b385b1073a 0x35c1ee8717103e 0xf400f85150122 0x4dc10340d7881a) (w 0x2542080c18b0c82 0x208402a811500b2 0x604080816780ea 0x4020ecc3430676)) (q (w 0x305c0be81670e42 0x16bc032847503b2 0xd0c19d872110e6 0x55440f83dd07fa) (w 0x58c55382a1054a 0x2ae404881031076 0x7c01e851501ae 0x12f422b84e081af)))))) (q (q (q (q (q (w 0x35e20680d68203 0x1fdc1ce840d0b61 0xd044bb883b154e 0x35c19f829d182a) (w 0xf400f85150122 0x24076810681af 0x168420080c90196 0x1cac3fa81fb001e)) (q (w 0x321458f8417035e 0x25dc2a9845108aa 0x552064c515054e 0x2ae4248847315da) (w 0xfe4642881d0192 0x326153891b0a2a 0x12844ff807b1281 0x1154064825f0a8a))) (q (q (w 0x25dc642881d0aa6 0xfdc15389af1236 0x7c28a80d707f2 0x22d200fc03d0122) (w 0x1f2a03dc04f0ada 0x240cd8be115f2 0x1ffc4d586b70072 0x16bc3ea89d3107a)) (q (w 0x26ac01c86b68193 0x24413a81c28197 0x3242d784c9003e 0x2a5a064c01f0122) (w 0x28c4e988f10866 0x140038447071a 0x103400f85af0192 0x4c56d83e68147)))) (q (q (q (w 0x201434580930462 0x20ec33c81f7017a 0x244051803d076a 0xa9c4274093803e) (w 0xf400f80910126 0x20ec0754093881a 0x244012873b118e 0x28e0278093003e)) (q (w 0x1ef405180fb04e5 0x7dc14280250e76 0x24c048829d003e 0x28e206804f007a) (w 0x16bc43988790f61 0x24c04880a3081a 0x552049c01f007a 0x32c15082a507d2))) (q (q (w 0x16fc1c682750012 0xee411840a38a2a 0x105c67f8b450e2e 0x10c0fb85bf0146) (w 0x7c04980910a2a 0x58c5a4401f807a 0x1a4201ec01f10d6 0x1892021c5330a72)) (q (w 0x10e02186230a5a 0xeca048c04f07d9 0x13c1d84093809e 0x326027834a8147) (w 0xd2206bc04f0699 0x13c1a740eb809e 0x40e02787e081db 0x13c20b1c04f1225))))) (q (q (q (q (w 0x13c47b4167809e 0x70e0278854835f 0xfaa0ecc04f16f1 0x13c4144207809e) (w 0x37602780dc847f 0x1aaa012c04f0049 0x115c4fe404f809e 0x9ce12f852284c3)) (q (w 0x115c1328a0504c1 0x28a13ac33f02a2 0x27c05143098b22 0x76015801c861b) (w 0x24a015c1f102a9 0x72c4ba4349813e 0x1d8428c81548697 0xd3e0718276869b))) (q (q (w 0x3ae2c9832101d5 0x2e52184c09f0611 0xd7e4f4886f041a 0xd9e2cb85930369) (w 0x2cd414e825f1311 0xece00889c68763 0x9aa1dac0330011 0xe7c1ca43b9842e)) (q (w 0x264c40a843e878f 0x106c22143e788a6 0x131c0b2830310f2 0xfa60f78bf08607) (w 0xf121c5c0b70715 0x2fc50d43eb881a 0x2f411843ed8816 0x107e2d0845c8803)))) (q (q (q (w 0x2992216c4bf105d 0x147c443443f892e 0x22940d4842c888f 0x1445f8a9689e3) (w 0x148e20788cc8a03 0x307a299c40b16a9 0x12b460f45458976 0x16860788a288abf)) (q (w 0x42602280e70211 0x49a11fc2c1047d 0x103c43c45b18282 0x8fe257823e8b6b) (w 0x1d5a2dcc76b0ff5 0x7d404145bf97c2 0xfce1f982068107 0x8c2287c50f0ee1))) (q (q (w 0x5841f345cf84b2 0xd6c2628b828ba3 0x16fc11a436186c2 0x16fe05d80ef081a) (w 0x9aa311c569183d 0x1a6c2ab4625801e 0x18ce10d82130f6e 0x191e1c083851555)) (q (w 0x8341f8865f035e 0x18bc0aa840d0c12 0x1614661843f1236 0x115c2e186ed0b0e) (w 0x16ec33885ad09c2 0x197a0d7c73f0c82 0x19bc209840d15b2 0x1064339819f1576))))))))) (q (q (q (q (q (q (q (q (w 0x147c28a815505da 0x115c0d7850d0a42 0x229427085c30cda 0x16b42c8858f09ca) (w 0x16ec33886ed0e7e 0x3ac23e41af8c82 0x16b432882f50e6a 0x103c336865f06ca)) (q (w 0x55466186db0c5e 0x111c28f8633103e 0x1cfc41d83fd1652 0xcec2dd86710dda) (w 0x3ae0d786410d36 0x19bc4c5832102c5 0x19cc0cf838500f6 0x5dc640851502aa))) (q (q (w 0xc645f6865113ea 0x1ee2d6836f1252 0xdac337870d0ca1 0x161420c851f162a) (w 0x2cac33680eb1026 0x2ca41b28ca10566 0x16ec338865f00f6 0x6bc32086ed0e7e)) (q (w 0x147c0078cba81d7 0x115c27189f502ee 0x2ca431980eb02aa 0x1bb439f85ad00f6) (w 0x197c0d785bb0ce2 0x2fb41f2407b8c82 0x138c0bb800f0ab6 0x19ba075c5ad08ae)))) (q (q (q (w 0x20e422282f5146a 0x32840d084e30cda 0x19440758155034a 0x19cc28f837506d6) (w 0x204c2c587b70b0a 0x16b42c9807b07e2 0x16ec33886ed0e7e 0x1034320865f035e)) (q (w 0xbd4220866c80f7 0x164404985ad05de 0x186c04f8171079a 0x1624109815504b2) (w 0x13742aa84970d36 0x25ec2fc89770cbe 0x16ec338849510ae 0x1cfc03d86ed0c82))) (q (q (w 0x1c3432f40eb987a 0x10ec336840d02c7 0xbb420d8651061e 0x3ac28f851506d6) (w 0x1cfc2d6836509ba 0x19c4244866f092a 0x1bb403d86410b76 0x2dbc438866c81d7)) (q (w 0x139c0b78177087a 0x554339841b08ae 0x197c2d685210a2a 0x2afc27341af881a) (w 0x3d218cc5ad08ae 0x162432380f587e2 0xdae2c782130416 0x162443884990ce5))))) (q (q (q (q (w 0x32e41e6866d082e 0x5541b585571762 0x19c406181af0632 0x306c206865f0b76) (w 0x552061c66f068e 0x6be4bd8cf3197a 0x17e407584890185 0x19c424b8495035e)) (q (w 0x1bb403d86410b76 0x162203dcc3d0e7e 0x14842ab80c38426 0x6be19b832c81d7) (w 0x13041b5c07b0b5d 0x19c42dd864086df 0x186a1b7c36f0933 0x1376336867310d2))) (q (q (w 0x1bb459d80db0b0d 0x19cc2e9860881b7 0x191e22b80da8c67 0x552325caed1311) (w 0x1bb421f86798426 0x1edc21f81548d0f 0xc2221fc6ed0b16 0x1ec4634309870a)) (q (w 0x1a365a284dc8d13 0x1cd2347c6890931 0xdbc376897707f2 0x1942348c3f10e7e) (w 0x145444646a386de 0x1bb443886a98ce6 0x197c351873f079a 0x55412c86d88d57)))) (q (q (q (w 0x1cac281820b011a 0x1a3436ac73f0dda 0x12fc39f85550472 0x1a3631784990faa) (w 0x36e39f8abf01b5 0x25b2346c1a50d19 0x1bb435589770d22 0x12fc33687d50e7e)) (q (w 0x1b5e3178499097a 0x1b5c28a8c110ce5 0x19b439f86ed0c5e 0xdac25e866f097e) (w 0x163c23246d78932 0x1a8c232c4130b26 0x12fc33684bd0cde 0x1bb428a86730932))) (q (q (w 0x36a386c36b0e7e 0x36e24c84d909ae 0x126439f864709d1 0x12544bb86aa8c8f) (w 0x1b5c38680db0c8e 0x19b43ea873f0dda 0x1aae24c836b097e 0x1a4432f8cbf0c65)) (q (w 0xbb41f883f90c5e 0x152c18e85850c8e 0x12f43ea873f09d2 0x1aac24188110932) (w 0x161a319c6ed06d6 0x136437680db0d1a 0x163c3c140db8932 0x83c30d44d98b22)))))) (q (q (q (q (q (w 0x19cc209862f09b2 0x1442f2420f8cda 0x16442c7878489b3 0x191c45d8aac8c8f) (w 0x14340dd85970b26 0x145433984130a9e 0x1aac241863301b6 0x12fc336873f0dda)) (q (w 0x12641b584bd0cde 0x25dc204865e8c8f 0x63c198833300a6 0x13d403b81e3090e) (w 0x15cc2c8858f09e6 0x19cc20986a30996 0x5b430d81890cda 0x191c0c28af102aa))) (q (q (w 0x143428a854f041e 0x126425f84bd0cde 0x120c31980db0a42 0x1bb439f836b0d56) (w 0x1de26c86a280a7 0x104c02987851175 0x143428a854f0ce6 0x1aac241863301b6)) (q (w 0x12fc25e866d0cde 0x1bb42c8858f06d6 0x19ba029c4990e7e 0x136c1b540db81ba) (w 0x19b20b6c0530932 0x164c06e4189949a 0x253c33783650d46 0x14c24c86ed06e6)))) (q (q (q (w 0x152c35e80da81bb 0x3741bc833d0b0a 0xdbc376859302da 0xd9435184990e7e) (w 0x36e02983170d36 0xf3426a88710311 0xdbc1ea865f0d46 0xe6c1d185030ce6)) (q (w 0x1cfc24c805306ea 0x1bb402983751022 0x1a2420b40dd8932 0x1dc1b9894f01ba) (w 0x14c24c86ed01b6 0x1de0f387a480a7 0x105a06dc5f30bed 0x14406440dd884e))) (q (q (w 0x186c3ca866c82db 0x6262cb85910bf2 0x24641e2809d017a 0x1ec2d784bf00a6) (w 0xe141c0865f0932 0x231c3dc864283c7 0xbbc2c985910c8a 0x83e029807b0786)) (q (w 0x221c510852104d5 0x83c4a6899910d6 0xf1405e86150e7e 0x1ec0f1863f1232) (w 0x1264029836f0dda 0x154a0f1c3850702 0x2292199c88716ce 0xccc2c1886b1652))))) (q (q (q (q (w 0x258c0c4820e86d7 0x1bb41b58189929a 0xdbc30d809d09d6 0x1ec1e280bd1232) (w 0x624376420f80a6 0x186c1e2809d09d6 0x1dfa0c4c05300f6 0x288459b8ca106ea)) (q (w 0x162c0c4886b114a 0xdbc199851f1232 0x1ec1e280bd0dda 0x16ba0c4c20f00a6) (w 0x19cc28a85030faa 0x1cfc107c6ed00f6 0x78e1c0849903c6 0xe4c36780bd0b71))) (q (q (w 0x156c11c84dd117e 0x1cfc0298733097e 0x249c59443338dda 0x1e34317436b89c2) (w 0x160c1b584bd0666 0x1c04685531242 0xe7446d838f072a 0x1cfc029873300f6)) (q (w 0xccc317436b8dda 0xe54046808b1182 0x1ccc25e85850a3e 0xdac376873f00a6) (w 0x6941ba8c5a8667 0x14c2c2858b0a3e 0xccc27084e30dda 0xcce39f849906d6)))) (q (q (q (w 0x147c1b5cb49071d 0x1bb403d88130b0a 0x112c22a805306de 0xdce39f84990666) (w 0x218c65f87d50d0d 0xcec1b58717003e 0x112c1b9839d05da 0x1ec199845508ae)) (q (w 0x1264029836f0dda 0x1b5438b407b8e7e 0xcce39f80530dda 0x261419988ff0ce5) (w 0x19b420b851f073a 0x115c22582ed02aa 0x1bb42c9858f08aa 0x19bc192873f0932))) (q (q (w 0x1ccc23286728667 0xdae376873f00a6 0x10ec17682fb071d 0xdac3368447097e) (w 0x19bc19987330836 0x120c24b84950912 0x126402986ed00f6 0x40421f407b8e7e)) (q (w 0x11e45448335066e 0x1cfc1b786ed097a 0x6945ad8b468203 0x1edc32f815505ea) (w 0x1bb42c981890b16 0x1064080866f0826 0x83c347866d09d6 0xcce24c873f00f6))))))) (q (q (q (q (q (q (w 0xd940b1c18902c5 0x404337866d0666 0x83c275868f0832 0x62624c873f00f6) (w 0x40433781630cd9 0x83c275868f0832 0x58e24c873f00f6 0x58c1b2899709d1)) (q (w 0x1cfc029818908ae 0x19bc19280f50932 0x10640f1858f0202 0x1ec10784eb0d1e) (w 0x19ba029c4990e7e 0x14c2418489122e 0x1ec107868f0cda 0x1bb42c9858f0e7e))) (q (q (w 0x112c44140538932 0x21ec4cc841a80f7 0x3d622b8733097e 0x18c3fd80890259) (w 0x4060598007000a 0x1aca029c0530d45 0x14ec60f416381e2 0x78e2448b288313)) (q (w 0x83e00280b912dd 0x13a199cb8b0ca1 0x158c340404f858a 0x220c187843a86d7) (w 0xdbe50f8c1e861f 0x156a1b9c53b1885 0x1a7a1c7c235133a 0xa1a164c2c900a6)))) (q (q (q (w 0x12fc27343938536 0x84c5034413889e 0x10a621485528427 0xf920b9c25f02e5) (w 0xee42ad443b801e 0x97c16e43b98aa6 0x1c5c4bd8cb8887f 0x22c1c844478a2a)) (q (w 0x121e046820088cb 0x67c0d488630c95 0x132e0a985d48933 0x135615088350b0d) (w 0x162c566869b01e9 0x113c36e81510912 0x2882227c41b0832 0x28b226dcbb11406))) (q (q (w 0x122445e44dd80ba 0x139e6408aed0f12 0x1f242838b2715e5 0x12cc2b68bbe8b07) (w 0x142c47283908967 0xe74232450b850a 0x15b6507878e88cb 0xc8a1b8c4b906e1)) (q (w 0x16e617082df02ee 0x14a25bc4b7183d 0x1c4416e45d5901a 0x16840ca89488be7) (w 0x1ce439e873a8bef 0x14e461d463380a6 0x55414b8b8e8c8f 0xb14561862f02c2))))) (q (q (q (q (w 0x1a1e2378af48d03 0x9544e787f305c5 0xd261e983488d13 0x16e21e9c5350ce5) (w 0xa1c09e884b0f12 0x24ca346c0e9054e 0x196c0f1468f854e 0xa9c46841e398ea)) (q (w 0x1a460ca86d08cb7 0xf222b4c5690ce5 0xf4c60f469b801e 0xba418e89f08d3f) (w 0x7b40fb8bf708ba 0x1a8e56a89e885d3 0x193a355c69d183d 0x196432a8653038e))) (q (q (w 0x19b20e3c6610ad2 0x14dc339464f8e9a 0x1ace11f86408cb3 0x1382368c659183d) (w 0x2ac2270c4c1189a 0xeac29446d5897e 0x2745dd43ab9966 0xf34294c1f7017a)) (q (w 0x12dc3a380a28daf 0xa342bc86768dbb 0x14c0788765050e 0x64455e86a10d46) (w 0x2fdc22b815511ae 0x7dc0f684db0832 0x8ac36b85570a1a 0xa8c02483aa89b7)))) (q (q (q (w 0x15e65828c1e8757 0x1b5c2ab83ab09b5 0x7dc5fb845702aa 0x235c078822b03da) (w 0x71c36e865e8757 0x19840298569160a 0x31545868419162a 0x274143858109c2)) (q (w 0x71e1e6833f017a 0x19842b48c0b0af1 0x9ec0ca844f0806 0x300c0298555038e) (w 0xeac0b1833f08ae 0x7dc0f080bd01e2 0x71e46b822d0456 0x15a41d5c0530af1))) (q (q (w 0x5160a281628807 0x19dc1e0869707dd 0x50c5ab81450ce2 0x17c20781290456) (w 0x71c36088d701e2 0x19c41e089d6828b 0x2cc21f7c0530c82 0xd6c1b2836d0316)) (q (w 0x270422d82ed0652 0xf3402f83ef02c6 0x2acc22286c100a6 0xf342ad86710006) (w 0x71c46b822b028a 0x51629483cd017a 0x181a227c6590755 0x198c31f866b17b2)))))) (q (q (q (q (q (w 0x1d942b4844f0e6e 0x7763af81dd0e92 0x1d9433984050cbd 0x12740d881dd027a) (w 0x4a419080310652 0x644078805f081e 0x11c481814a8063 0x1ba023c1a70092)) (q (w 0x2f04094814b03ba 0xc2024c0f10006 0x11c01f81630546 0x17c078840f0252) (w 0xa64018406f8322 0xfc1a8806f0092 0x58c0aa8191008e 0x131c221843d10fa))) (q (q (w 0x17c0948145083a 0x71c11681ed081e 0x235c07880a9017a 0x552018c1f70836) (w 0x3c411581ed1952 0x71c4d3403f91ae 0x235c001803f0ba2 0x11e05e81f70836)) (q (w 0x12637c829d1081 0x100a01fc03f008e 0x16b45718661158e 0x11e20d80bd0006) (w 0x2fdc2228ac707dd 0x16bc26483e702c6 0x11c20d80bd0006 0x235c0e38031007e)))) (q (q (q (w 0x7dc0f6822b045a 0xfe2b488068063 0x15a411f86590cbd 0x11c32486b2808f) (w 0x16d450f40478ad2 0x19641d5806f8d3a 0x11e2b480470cca 0x19c42f286971581)) (q (w 0x111442882c30ca2 0x5545fb8a5d0092 0x11c4b089410fe6 0x7dc01881950d22) (w 0x2f40e3822b03da 0x19c2018c8d701e2 0x115c5fb40479766 0x2fcc63f404984b2))) (q (q (w 0x55412c8049046a 0x12601881ed03ee 0x197c25d86590c45 0x32a20a2c6510ce6) (w 0x45c16f41b1822e 0x197a0e3c2991952 0x19cc33b85f90a1e 0x95420687390cea)) (q (w 0x3c0fb81c70472 0x1c0408b8684838f 0x273a0eec73d1592 0x71c0ee82550362) (w 0x5520d8c1f70532 0x7b414e81c79082 0x7b40e341dd8362 0x1ef40aa422b8362))))) (q (q (q (q (w 0x7740fb870e86a3 0x124115829b051a 0x220d8c1b103ba 0x8c438e81dd9702) (w 0x2e42115c1b1115a 0x8ac14b815502de 0x6c4118822f0e32 0xa0c08b85b88457)) (q (w 0x9443aa8b1d0532 0x6c60d8822b0496 0x8ae2d685d7003d 0x24b214dc11b0461) (w 0x10e460f43e783e2 0x15c431743ef8eb2 0x110e0c4865e8807 0xb7214dc2110535))) (q (q (w 0x3de12a81b101ee 0x55407b82d71081 0x7660ec866e81ef 0x19b4252853b08f6) (w 0x18bc32f8ccb05ce 0x145c1de84fd07ca 0xb0c43a82350aaa 0x24ec0b7817b11c2)) (q (w 0x3dc3fc8b23139e 0x55400781b10b5a 0x19450440f784aa 0x113e36583bd82de) (w 0xcfc2278b9d05c5 0x3dc12a81b102aa 0x136e12a8b90893b 0x19cc270c64f09e9)))) (q (q (q (w 0x173c0f081b108ee 0x6c4365866109b6 0x1604126847b081a 0x12745978bf50a1a) (w 0xcfc365844f05ba 0x9540d8815501ee 0x9360e48a5c81ef 0x1a5c08d805117b5)) (q (w 0x194412689070bca 0xb140a78255081e 0x6c433884af0c5e 0x33ac337444f81ee) (w 0x8d4028876702ae 0x46c3288a830bca 0xb142d6840f049a 0x24a427281b10c5e))) (q (q (w 0x72c17182dd035a 0x3dc12a85ad089e 0x194425d8c4281ef 0x1ce431786770e06) (w 0x22dc1bc424d8362 0x125c49484e50b16 0x10342078c29049a 0x932227c1cb0b5a)) (q (w 0x103c206844f055e 0xae409e80ac889f 0x7660ec862e815b 0x1794337805119d5) (w 0x165c32882b98c5e 0x58435e86bf03b2 0x46c11a815702ea 0x5540e8893b108e)))))))) (q (q (q (q (q (q (w 0x103420781b1015a 0x71c07b844f163a 0x3172056c0f7089e 0x287c39d862f0e06) (w 0x6c4206840f015a 0x1cd431740ad81ee 0x92c5d781c78eca 0x7660d8840f015a)) (q (w 0x20ec26f888300cd 0x7c447185870836 0x10341188b630422 0x2e3419f811b027a) (w 0x103c0ec8c050556 0x2b4125800f0b5a 0xaac14d8b4080cf 0x766056824b180a))) (q (q (w 0x2e3a14dc15111a5 0x10641af8ba909be 0x16b414d8bb10aaa 0xa6e125815302a2) (w 0x86c118811b139d 0x103c126829b0422 0x6c403381d9081a 0x6d2033c0ad0496)) (q (w 0x2fac1fe41d9951a 0x161c2c4898f091e 0xaac29084cb18f6 0x2b4125873b0586) (w 0x173c1a6424d80ce 0x231404388770da6 0x7dc41e8823188a 0xd360b88b0a8537)))) (q (q (q (w 0xf921afc24f1a51 0x2ec451083a30eb6 0x2d0c32f444f897e 0xc0c4d986730c9e) (w 0x18bc3e1885103ee 0xb1411881e10ca2 0x9412a85a30b3a 0x2e43e144778b2e)) (q (w 0x1a2223bc2c508ee 0x2fda24ec9cf053a 0x55420b81750536 0xa7414c82970d02) (w 0x214424e825505ae 0x19441428597004a 0x2f43178031045e 0x165c0128255058a))) (q (q (w 0x7d437a429b88ee 0x4b41188b990c5e 0x9412a84770536 0x2c1461e8597058a) (w 0x14341ae429b9586 0x11de14d8c1e86bb 0x110a26dc53b0cbd 0x18bc337856f017a)) (q (w 0x129c26284c70cda 0xb8c0d281548887 0x110c2d744df96ba 0x273c015895e8887) (w 0x29740a181cf0392 0x27fa272cb5304aa 0x12bc3e044f58a2a 0x8d434b8a9f0ce2))))) (q (q (q (q (w 0x18bc01282550886 0x50c508450f8ce2 0x1944221850f0a53 0x137c4e744438536) (w 0xb0c0a18255180a 0x7244b444df8886 0x137c39d450f855e 0x13467544df8886)) (q (w 0x55c5c9862f0cde 0x13143284571846a 0x2cbc5fa85af0ae2 0x94414d823502c2) (w 0xf3405e8bba8ae3 0x5840ba8bf51322 0x15e62b8809d04a2 0x194460b84531845))) (q (q (w 0x5442b885791412 0x1cec22182c304a2 0x1cec22142518886 0x131c4cd8b948ae3) (w 0x194412a8c7b0b5e 0x9462b8825109be 0x2d4a26fc52102f1 0x7c46288173165a)) (q (w 0x110c12882c28ae3 0x1ce4012425191ea 0x94612886508887 0xaa428481470be5) (w 0x30f412842a98496 0x19fc43c88ba84a3 0x2e340f6824b0362 0x14342b384e08a13)))) (q (q (q (w 0x27fc1e9867303c2 0x2f5445d866d0cde 0x25a432888cd098a 0x16bc14e802504aa) (w 0xd821e9c2510362 0x32a45cc88ed19ae 0x5bc66381690352 0x22ec01882351812)) (q (w 0x9540d88651119a 0x1cec128829d12d2 0x2384174436187a6 0x9544b487d917aa) (w 0x8bc1ae8b2e85d3 0xba414682990092 0x19c42218255119a 0x6c4428866f0ac2))) (q (q (w 0x9441b086510cee 0xc6018823486bb 0x9421b0c25516a6 0x23d432842518362) (w 0x9461ae825107a7 0x125c2c5801f0a15 0xd760fb88c5054a 0x6600d80191009)) (q (w 0x2e02270c0131399 0xd32285c0830342 0x208a1a6c8090342 0x20c043850b0bb2) (w 0xd344d54083800e 0xd360fb8231046e 0xd3447284350d15 0x7dc0028083046e)))))) (q (q (q (q (q (w 0x1adc0df8a668107 0x214423a86570c7a 0x9440298435082e 0x8c411c85af07a6) (w 0x3112285c1f7046e 0xa94487854f0792 0x85c0aa80190106 0x8dc11881710a0a)) (q (w 0x2be413743c983ee 0x13243be83ed0a9e 0x5541e486b71342 0xd342d7808302ca) (w 0x141410b823702e2 0x94456f81f70462 0xd342d7808307a6 0x7dc35643c98a16))) (q (q (w 0xf4c263865087a7 0x2e405e80830012 0x11da041c5af0792 0x54c57843c980a6) (w 0xc6018822e87a7 0x88223bc15f04b2 0x32c0ee42218472 0x177c2b785e88197)) (q (w 0x936126805283bb 0x140a285c40d0f35 0x130c57545618a2a 0x8ae1158ba48acf) (w 0x2bda2bcc4bf0eed 0x1434c459d881a 0xcae262832a8b47 0x2522dac0e50d25)))) (q (q (q (w 0x103c42940958b76 0x42609d81088b77 0xdc22e3c1390b8d 0x2c0c0294371858e) (w 0x175e1628cea8ba3 0x16922ecc0030e3d 0x99464f45a5800e 0x181e20687408be7)) (q (w 0x22720cccc990331 0x14dc311463f85ce 0x12de29d84b68c47 0x1262273c15309cd) (w 0x10343ab4499834a 0x198e2db8c8c8c93 0x325a2fbc0070bed 0x8cc41b42c18582))) (q (q (w 0x19962d68bca8467 0xcaa335c2c50d61 0x53c2f9432b881e 0x1a0625e8a888be7) (w 0x321a2cec5bf0b39 0x3bc32445bf849e 0x1a1625f8a4e8c93 0x8ca05bc0b70a01)) (q (w 0x112c4de423385fe 0x1a2622984168a03 0x16222c1c29d0b05 0x1ad450b46939986) (w 0x2a8454282ff0006 0x1440dc46998b36 0x125c2c083508d43 0x1ab607186088d47))))) (q (q (q (q (w 0x161431784831831 0xd3c30445858f92 0xa34158862f151a 0x1614351858b11da) (w 0x1f5433789391836 0x9441a385af10e6 0x19c22180250b1e 0x18bc54e87e48b0b)) (q (w 0x1a8e3378251053a 0x306c35187bb0b15 0x19cc340864f0cde 0xd1c2c284191196) (w 0x942c9858f04a2 0x161603388c70886 0x81a000c0010b11 0x38c149870f03e2))) (q (q (w 0x1d9430486770c5e 0x19c0d880ad0552 0x2103c7390886 0x601280ad0556) (w 0x81c00085850e75 0x2f9c20b835c8003 0xa741288347179a 0x31ec0a18c04840f)) (q (w 0x1cec01280ad06bb 0x9405682a907fe 0x762056c0010e76 0x6ec2c9827110e6) (w 0x2e340ea85e500a2 0x942cb82510886 0x1a020ecc0ad00ce 0x19fc4db863f0832)))) (q (w 0x54412581d90c5e 0x110c0008251068e 0x7660568067118e 0x110c14e820706a1) (w 0x7640568067118e 0x40f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354207375543),(7,1826969),(12,1094484123408851079),(14,4056972195766900522854823616430215),(15,133605495595214),(17,954875282531164297),(18,1117014766332076160),(19,7379494858986439647366),(20,435805674616520401644369838214),(21,1094475326778867880),(24,1121499123901980838),(30,69521425977624183921295560),(31,8928755620210845343794),(32,1121502421430042769),(33,136355683680375),(35,131955220938833),(36,9298280512273448853676),(39,62266542475474453322645563),(41,1572993),(45,7933036814230610911367),(50,76473745663680668939722921),(51,132506118004919),(55,16108052591),(56,1085473624679514269),(59,4501523500931586908189),(60,113811735707783),(61,616566986126441793166385987784),(65,1094496767792570446),(72,67076383916058),(73,531473140380385302),(74,62126769537056),(80,999901931882307726),(81,531473140380483606),(82,999917329071677587),(86,136355549552823),(91,8486502191234995904659),(96,963870386017198219),(97,1139544860908789941),(98,614091105973980459235259318432),(100,495439944778072078),(101,8965964399369407094918),(103,138548129783824),(107,495439944778039310),(109,1116998272919207993),(110,131407344902371),(117,1139547609688113333),(118,495439394686681102),(122,9335174030110903435433),(123,1121518915715260596),(124,797197611345199142),(127,648588719448064032),(128,8486502186285649780880),(129,4722915982503162921015),(132,990878239617589387),(135,4462655056206179551408873255616652),(136,66498926925102680015872140),(140,106115422855313),(155,83572547919905),(162,1089988771393306686),(166,222104838832168),(172,522480784532529207),(173,36272091640008663909163026),(177,1139513522344231051),(179,576529479498162205),(182,495439944778072081),(185,1121529913448865973),(188,9335151511563211907253),(195,1058470721364090935),(196,4722915982504236867646),(197,131954281414705),(199,3947837442596651810822),(204,9187564034977762336951),(215,121509860958346),(216,122608500039863),(225,576529479699906622),(226,1139516821147631786),(227,1135035762783764636),(233,9335174010866026815599),(235,106115490054297),(236,136352395354293),(238,1053944577050763280),(239,517972787999858743),(241,1139543212648005808),(242,8486430085806564491326),(245,15705161839),(254,16175128791),(257,40213650077513233851589110203312898182),(259,136352395387063),(260,106115489955993),(263,1089973376687325319),(265,136904768463029),(272,6825826766117115674662),(277,1099011914909606109),(281,4929219814729685833611690047226006),(285,16241868923),(287,67078129066049),(292,8966171564950319874182),(294,14966775937),(296,12953509966),(297,76471457997153916479946886),(304,1121528812863496361),(313,1121515068766822581),(314,1121529364297031849),(315,549472143847800858),(316,549471593488007194),(333,639039),(346,1117024661197561888),(347,41875144472763757057525538908229812372),(348,8633913975196900376614),(349,76169411027718040785748122),(350,563012083009732667),(351,508942495712018457),(352,76171181775508933567774752),(353,16913399937),(356,35737886261265),(357,576496490458316848),(359,118210050629785),(360,101712409403424),(365,869295894427836561),(370,222656742391880),(372,623997044287575758625654137015),(376,26297235985448174767718406),(377,584378731273439958135147462694),(385,8929264585249029283975),(387,1094498966950027442),(388,4759777933358562467865),(389,1035947225669755014),(390,4353827965996921970713),(391,71939646596776410226499790),(394,2064507),(396,9187577559522553233577),(397,999887088743792779),(401,98967926169768),(403,1071983718934585510),(405,129206576603275),(409,1974350),(415,139104932995265),(420,4464643538427195088921),(421,75264524673627467636285613),(422,1094477526070411414),(423,549472143847800861),(429,936862535504150670),(430,1139542660073578677),(431,9187573055923462529205),(432,1121502422638190758),(433,1071970524056518795),(435,70921721561102),(436,101167352037529),(437,138553901146214),(438,116562259992721),(439,8855364967280755523646),(440,56628540211242),(441,4722929493303118979131),(442,132505379938449),(445,131955422773392),(446,117112015798416),(447,131955691233424),(453,8191327264458348617875),(455,616564265157791339876579729574),(457,869297543829495962),(460,15436529783),(469,105561304514670),(471,80274080784518),(472,626472924439766858985140256938),(473,1089993170043920519),(474,85221950218374),(476,75264192533143952200892568),(477,1080990366620844071),(478,42041886280970012701146392644845707433),(479,8486321999415507533886),(480,138554573144173),(483,134706416476306),(484,864758206584176718),(489,9335142475223409205418),(496,126456051982451),(499,1094475326912929942),(500,968375087236817043),(501,118761685926038),(502,972895730905047175),(503,623992510446709232048683270206),(505,73448811159008438770704410),(511,16913244316),(512,118209849516210),(513,1523835),(514,63228093325386),(515,58830046748698),(516,463918595744325646),(521,1085494517749383337),(527,72544146395566073649102998),(528,8596714223584733315110),(530,1053955574985613390),(532,9187577554025263595719),(534,1121528813870252208),(535,8523395662338441085066),(540,128658297176175),(541,1004422028278268104),(543,1121502422705283248),(545,1135043460438958263),(547,76473745663670222505738424),(548,842272097640358027),(550,9298244509318174679241),(551,75264524642103368145567896),(559,74962293209714411527602344),(560,614090803816416128958354342056),(561,131956832059503),(562,121510397894811),(568,1139516821281800360),(571,1121499123834757255),(573,8707921672963121193146),(579,1089987120515678387),(585,8781708637711677890730),(588,76473745411448850015985837),(590,1121502422638190752),(592,130304208887976),(601,59380809195562),(603,4722915978654872363070),(613,9335174029561348718773),(615,4722875449006535335984),(616,4612194985665400274992),(618,1139540460647653546),(620,9664323599),(621,14362271847),(622,1071971074416623761),(623,9335174029561348759733),(624,1094477526070321287),(626,9187347845702302875793),(627,1139543209426755765),(630,138554706968699),(632,1121528813870252205),(634,76473745663680669208248497),(635,16912957563),(636,544997681681137689),(640,623997044324505296460544606380),(644,1139516821147672757),(645,133605160050835),(647,9335174003719402791057),(648,16644882551),(649,1139544311555875029),(657,1892559),(658,9335169527061300125869),(659,74962440810696296556298390),(660,999912929682964625),(665,1040450275608486038),(673,508940845974863886),(674,576527830432211006),(675,8634004047192535212080),(676,58830449401915),(687,4722915986902954401854),(688,1139547611231699154),(691,1094503917638443174),(692,1982587),(694,41377170878458687751457939011954073638),(696,75264598469620856327168181),(698,927827292326690875),(700,9298244509318174482601),(701,563012083009683516),(705,76473561196225635710099634),(714,1085473625619234989),(717,8523413693780991590534),(718,7932942225992777425031),(720,129205167079563),(721,1035946124346056851),(722,9335106446426457194643),(723,999885438738112646),(724,999902483919929498),(725,355818458644299793),(728,999905230484349078),(730,999899733127487633),(732,869298094256513184),(733,113809789468811),(734,1139543209829400749),(735,76473745650164369345388712),(736,100066833784975),(737,9187564047075276095689),(738,136355885244595),(739,122056328028307),(740,563008781253058586),(741,76473745668169972097417368),(742,7121280982050149761170),(743,1121496924475957398),(744,1139543209158115457),(745,517964540521439261),(746,101166680899713),(747,58827831820302),(748,1094492919501873291),(749,6789163015433541066887),(750,819734305005428752),(752,131957099831405),(753,1117010364996706320),(758,1089973374069727248),(759,131407546204387),(761,1121528814339891369),(762,8929264569304701395113),(763,8929282580404407320715),(766,1085496717980688557),(770,7084252354570109820987),(771,8523364136589750059142),(773,8486340029205837258813),(776,1134992872366907451),(780,126458199982199),(785,576523981604708414),(786,8228112649719956013224),(790,16107307057),(793,136355683606657),(795,102266796204086),(803,4722915985253485469751),(804,73147945028910507017642139),(805,8929070911222122463402),(807,128658296430691),(812,16241320023),(813,139100771729565),(816,133056343752823),(817,544997684231667760),(818,5132063721434420291580685586727062),(819,136355683942519),(820,8634098644228005576842),(821,3712052378170168827653900531400730),(828,103916265373864),(830,136355684073591),(834,76171514199766513923932342),(835,9335151511013657239690),(836,1121524965713928361),(837,8966153550553756647558),(838,139101174456477),(839,139100771664029),(840,129205234262155),(841,1139544860908806312),(843,9664602161),(844,589329282504851994332544753846),(845,972895730300821654),(846,16108011631),(847,8928800659505318518846),(848,4058639514674342969361),(850,999901931882307729),(851,1094503917638443206),(852,9335174021863626686578),(853,8855473053671812415550),(854,10469466139),(855,100617260703894),(857,105561304514673),(858,8523373161384681005198),(859,1094478076094898346),(860,508942496181977120),(861,8523395679932774555783),(863,136354878636151),(865,15436529703),(866,136351656632407),(867,136353804632183),(868,136354878374007),(870,1094477525801844870),(871,118209782169742),(872,8928800659505318387774),(874,1121528813870399654),(876,837771247731761298),(877,139104596893867),(879,1121523864993988761),(880,1139547611231568050),(881,869296444452176025),(882,118208238657678),(883,4722659249834732945440),(884,1085473625417785504),(885,9335137998015349399721),(887,76169447916704787734986908),(888,1139531664957218976),(889,106115288629401),(891,6825826766117115576342),(893,35667554709024130031992854),(894,963875885588340800),(895,9187573042176412975271),(897,16644751479),(898,1121496924475826326),(899,999912927468429451),(900,999912929280393355),(901,999902483919929483),(904,131953543487632),(906,999901932352118931),(907,1139547611231617208),(909,1139516821147631770),(912,12886392895),(914,16643973175),(915,16644489335),(917,1139547611231699122),(918,1094504467595583658),(921,1139547611231748312),(922,1053955572972093499),(924,16913465473),(925,16644964481),(926,1139543762806513837),(929,1139543209829310624),(930,15704998011),(932,122056327962763),(933,121508115734677),(935,968389382498336903),(936,58827899101234),(937,1139532764066087069),(940,138554170097787),(941,1085498366644265136),(942,594283158134581366046397169806),(943,16108044399),(945,1917039),(946,16912711773),(947,1071985917487980717),(948,4464503913093844484121),(951,1116994424628682904),(953,517946946456313882),(954,1139547609419407541),(956,623994626362167563072124059817),(960,1139544310817661106),(963,4058639514674745622545),(964,102816753819802),(965,4058765615465050193934),(966,1053945129088532618),(967,9187577560622870315190),(968,999899733127544985),(971,6604465837232668205078),(972,4827785482278861670435830085640214),(974,113810192121991),(975,1071985919098314891),(976,136350246838327),(977,599232500440074650135412490374),(978,549472143847866397),(979,1080992565912535083),(980,4353895506245692350514),(981,517946396499173414),(983,5313171260463544352782),(985,56628540211214),(986,5571448169104933314598),(990,1085473625686335657),(991,999899732926120074),(993,10402971706),(994,35666521691354353029759001),(995,83568722632727),(996,1139544860908855483),(998,106115489964177),(999,9187564047073665196177),(1001,69521425950599287017750671),(1002,16175194339),(1003,8191349782456284315798),(1006,999917328870744214),(1009,119311240364231),(1010,58830449401898),(1011,105563317993505),(1012,9298280542513911234761),(1013,124258908258418),(1014,8597205120342633013303),(1016,67103352950441144355512523),(1020,1121515067424448672),(1021,1035928531555762310),(1022,106115020226720),(1024,74960522106096258303393944),(1025,999887088542425227),(1026,1094477526070509718),(1028,1094477526070542490),(1029,869297544030929050),(1030,106115221528736),(1032,139104060383445),(1033,1139547611231781084),(1034,977398780709625990),(1035,133605831188693),(1036,1094501168456327315),(1037,4538191809097368862745),(1039,136905573990569),(1041,1094498968359362743),(1042,9335137998015013822650),(1045,8892402629997260972201),(1046,563012083009732687),(1048,869298094524833945),(1049,1139516820744831129),(1050,134702725243050),(1053,14832705692),(1054,1099011914909311159),(1057,8966176068551893532811),(1058,1094503917571096746),(1059,106115221495953),(1060,126455716831366),(1061,139101174431901),(1062,139101174341777),(1064,15772401871),(1068,9187564043226314096808),(1070,4706014259679983407852216439144582),(1071,576525630670757950),(1073,1139547611231781052),(1075,8191327234217752035463),(1076,517970585956319287),(1077,69521425955105635693084872),(1079,1035929081647349928),(1081,16175161566),(1083,116010826260627),(1084,15772475614),(1085,9187550532427432263849),(1087,1121529913046130869),(1088,73450914556265487358607560),(1090,1040455772629557383),(1096,1080992019110232231),(1097,623997044361407791257462669479),(1098,1121529911972389045),(1100,1094503917571096749),(1103,8781713157805590560972),(1105,1040450275608510671),(1107,131402378166411),(1108,67102983740807103183405190),(1109,623994324130717185555184304282),(1111,1949903),(1116,7896026202252887867535),(1117,1035929081647349937),(1120,128657021952147),(1121,562985691509030944),(1122,133605831123122),(1123,16175128798),(1126,15503966415),(1127,9335151511563212128460),(1130,9187573055923462799573),(1131,12282159242),(1132,106114483200145),(1133,133055739748507),(1134,1121502421430018193),(1138,133605830647955),(1139,101167352135827),(1140,133603012305043),(1141,75264635322574957228515506),(1142,1139540462862344379),(1145,8191322743262978220177),(1146,16175055055),(1148,1139544860908806301),(1149,995410430440046736),(1150,999917325514842247),(1152,76473561092630749182853276),(1153,9187347846252058771629),(1156,1085473625619144864),(1157,76473745650166570851860680),(1158,8892402629447505019053),(1160,1094477526137757862),(1162,999917328870269063),(1164,118761685926041),(1165,139103053611165),(1166,1949911),(1167,136905372475549),(1169,1085473625686147217),(1170,118761685827734),(1171,1085498367919333575),(1172,1085498367919333552),(1175,76171477315286115515269330),(1178,8191327264457341984921),(1179,1139544311555596466),(1182,1071983720075436198),(1184,1139516821147566234),(1185,833234654902837280),(1186,1053968764628787306),(1187,8523395679932774531207),(1189,8929066404872709161106),(1191,1139543212648243404),(1196,1080990368768385136),(1197,8633923006042299834539),(1198,623994324130717185556325417147),(1199,8929075414271926919334),(1200,1058452027854921882),(1202,1004406083547447457),(1203,127008090284167),(1204,1121502422705299632),(1205,8781695141208057626792),(1206,1139544862318362829),(1207,8929061901822569136274),(1208,1089998115900416135),(1209,9187519002281500024982),(1211,136903762043084),(1212,71939646596776410427867342),(1213,136903761952921),(1214,1121502421899804825),(1215,1121523865061171353),(1216,1139547610493149365),(1217,1139539913106481325),(1218,1139547609687875765),(1219,465519862336850895076083253388),(1220,8929070911221921120426),(1221,1090000867967975594),(1222,1121529912375042229),(1224,1121523865061089449),(1225,1121523315305275561),(1226,15772475607),(1231,626472924476808980763803721880),(1233,128654740119690),(1234,1085495067303846033),(1236,139104597278893),(1238,1121529911972421813),(1240,9335137998015013798060),(1241,1089989321216409735),(1243,8966153550553824026792),(1244,113809990828177),(1245,76473745663680668939780273),(1246,623997044324505297010300420268),(1247,1044962122311327951),(1248,9335174029561080512725),(1249,1121528814004134022),(1250,1139544861915488429),(1255,1121502422705299616),(1256,121510599155912),(1258,8892402627796627038377),(1260,999910728445075595),(1261,851282596369686674),(1262,106115489988765),(1263,1085497268072095913),(1265,8781695141206782566535),(1266,133055471313042),(1269,1080994218402029740),(1270,63227824889878),(1271,999899733328871571),(1273,1139547609419415733),(1275,1139544311153000629),(1276,1139544312226742453),(1277,62126769504288),(1279,9335151511563211866289),(1280,58337496888945382551404692),(1284,8929061902373466046630),(1285,106115490054301),(1286,999899733328863374),(1287,8375353294700285845542),(1288,999912927468372113),(1289,463918595744325649),(1290,74962367014719950362837190),(1291,8191327264457341853834),(1294,1053955574717079606),(1295,16107815023),(1296,1121528813870317752),(1298,8781618566815152193671),(1299,563012083009585200),(1301,102816485294234),(1303,8966158069548157419667),(1304,12214722614),(1305,133605831155925),(1307,1094503917571219669),(1308,119311374639250),(1309,113810192146567),(1310,1925327),(1311,9187523499831867146419),(1312,1094478076094881962),(1313,12550627462),(1314,71939757254711858492162186),(1316,106114684625049),(1318,616566986126441793166587379918),(1321,1094478076094660755),(1322,4243142982560129671193),(1323,4612194984015327404091),(1324,1121529913046163637),(1326,106115221553297),(1327,869298644482097320),(1328,106115557187752),(1329,103366643761299),(1332,118209782145162),(1333,102816619585650),(1334,968391031765778567),(1335,41376724596111582761792540675497115783),(1336,59380809351227),(1337,73148498426729117535846543),(1338,752161615071543310),(1339,1103514961828012178),(1340,616564265231199967617458257975),(1342,819734302320672783),(1343,4501501008774590709819),(1344,563012083009576977),(1349,14429642890),(1350,15704997931),(1351,98416425255046),(1352,8966135548799832473746),(1353,481928595200499729),(1354,101167352037514),(1355,69521425950599287017750662),(1356,118210050654355),(1357,8781690629910171271334),(1360,1040455773166624934),(1361,1099011915446534322),(1362,76171514199768713148104873),(1363,1139544860371943580),(1364,73148498426729117535846534),(1365,134154512908402),(1370,999887088743727243),(1371,122056059527303),(1372,9335174031210683580598),(1374,1085496717980573866),(1377,1491007),(1378,76170960531689032124907546),(1379,131957100494959),(1381,562985691509096480),(1382,9335169527061367193780),(1383,9298276039463032791218),(1387,999899733731573907),(1390,7933045809333962743950),(1392,102816283992218),(1394,999917878961627271),(1395,8966189605742276296870),(1396,8486466149785069477952),(1398,102816753819818),(1399,9187478466036227449016),(1401,121510397894802),(1407,999917325514940563),(1408,601708380518645410685210747014),(1410,1572927),(1412,9799082127),(1414,1089998668676251814),(1415,1121530463204679852),(1416,136902151184556),(1417,869297544769216672),(1418,1139543212648317098),(1419,73146948904731627220058258),(1420,67102983853399292890923142),(1421,1121523862846480534),(1423,9335151511563211866284),(1424,55617118610871343442477204),(1425,1121502421899878560),(1426,8375371309099063795754),(1428,1139540462124204220),(1431,9187577558973266985127),(1433,5111783787106347402141972267663531),(1434,1139516821147680944),(1435,1121528814205984944),(1436,4722911481653858263102),(1438,9335174003719671251113),(1439,9335174031210079256727),(1440,1139544862318485692),(1442,136901614297260),(1445,1121515618388508818),(1446,131957033476281),(1447,1094503917571219657),(1448,1089997567486255182),(1449,1121502422369714342),(1452,549489737913221194),(1455,40213812376412909845947128881006149782),(1456,134704335896755),(1457,136353804386393),(1458,15973228699),(1459,70428415494743934782554318),(1461,43435071717393),(1462,1103488024195801264),(1463,1044952773643403353),(1464,1085473625149415592),(1465,132504104632497),(1466,869293696008683665),(1467,106114953126033),(1469,65592121861922765657014416),(1470,119311374590104),(1472,103366643605651),(1475,102265051635847),(1476,74960522106096258035064984),(1477,1974479),(1478,1139516820879220912),(1482,73148498426729669506531496),(1485,999899733328896147),(1488,999900284628238483),(1489,136902151151773),(1491,999899733328871577),(1493,16913244361),(1494,16175161559),(1496,1121530463808970936),(1497,113259362263121),(1498,9298280542513239957673),(1499,1121528811319795872),(1500,117655462412310),(1501,133055268978710),(1502,1053955575388168256),(1505,9187564022332975931565),(1506,1035941176878686272),(1507,1053945679448522924),(1511,1139541010403442861),(1513,128656685629466),(1518,6899906535768945041562),(1519,74961592138866218084008086),(1520,1094477526137757831),(1521,6899911046515666509959),(1522,76473708765672976156090523),(1526,136903225057464),(1530,76473745663680668939780263),(1531,9298280542513306992820),(1532,968374535937212561),(1535,73450434724720396893134986),(1536,1099011915446182035),(1537,1121528812863414441),(1538,1139516820879220896),(1539,1139516821281865896),(1542,8006841801074392891543),(1543,58827831902222),(1545,139101174472872),(1546,1139544861982597307),(1547,1139547611231748280),(1549,13825302603),(1550,76473745654669618575777965),(1551,576527830432464958),(1552,128655343706227),(1554,517946396499173398),(1556,106115489988753),(1557,67103352950441142341681286),(1558,4722875425365827223608),(1559,1035941176207663182),(1560,101716906614956),(1563,36574359938862522525212697),(1564,1121523315305357481),(1565,576527830432464955),(1566,1826894),(1567,1826927),(1568,139104664068210),(1569,576529479699906619),(1570,1094498968627724434),(1571,136905640812658),(1576,1121529912375124149),(1577,9335137998015349260457),(1579,121510196510876),(1580,102266997989527),(1582,70376663924795),(1583,1139547611231649980),(1584,563012080190840864),(1585,9187564043223831052456),(1586,563012083009577019),(1587,549472143847866410),(1588,4501523500931586908202),(1589,9335174031210683621558),(1590,9187577554022981533865),(1591,950361788171845811),(1592,1139544311153205436),(1593,1085497268340654256),(1595,851247403742150682),(1597,9335133471322756522128),(1599,623997044361407791257462661287),(1600,139104060121269),(1601,15705161803),(1604,9335174029561348661427),(1605,9335147005214604058805),(1607,1080994214576455824),(1608,103916131229862),(1609,4908803693395658425369827245162510),(1613,75264229273503114548084790),(1614,75264672256576809529155728),(1616,1121528813870096557),(1618,5111783772597318875670584388583580),(1620,869297544769151130),(1621,1687663),(1622,5111783787408652625982233968566452),(1624,15436726383),(1627,1121530463137374361),(1628,9187577548526832779416),(1629,75264192524147749270519960),(1631,9335174031210079502548),(1632,16242262139),(1633,139100906021032),(1634,71939646596776408078753959),(1635,126457193234599),(1636,1917051),(1638,16980484207),(1640,1826902),(1644,1053968771004162154),(1646,8965959894120512241802),(1649,1040432681274458250),(1652,999899733328797831),(1655,134702188298408),(1659,9187564034427402395801),(1662,623994626214584615929455706284),(1663,9335147005211651268781),(1665,1117005966950203407),(1666,9335174031210683146397),(1667,119304729845782),(1669,118210453250190),(1670,1040455773703315625),(1673,1121529912375025817),(1675,1135039063197180016),(1676,16913350779),(1677,131957099815024),(1680,76171219038350535755800752),(1683,9003105606937009897652),(1686,8781708649257221292202),(1687,1139547609016713330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff441d833b08bd 0x72c24b8817027a 0x174400081550c66 0x94439841703b2) (w 0x2b403388c70886 0x1ef41588574804b 0x21cc317866f004a 0x2b40338443040e)) (q (w 0x9441a3800107e2 0x9615589f68003 0x1832056c02d130d 0x18e20ecc60f0b6e) (w 0xc2103c6350b6e 0x26ec0db8b9502ae 0x95415782dd0376 0x54c2cb85930002))) (q (q (w 0x16cc33b424b829e 0x92e20e824b0553 0x54400082550779 0x2cd40b781da86a3) (w 0xef600082550062 0x9441a38bb30811 0xd440aa44438286 0x110c24e82e3180a)) (q (w 0xaa420e800104aa 0x305c2fa424b8496 0x19b41de844388a6 0x117e000825502aa) (w 0x110e00082550885 0x117c0e7866d166a 0x117e000825502aa 0xf9443c89eb0b19)))) (q (q (q (w 0x9540a4824d1972 0x16fc2288c7b0002 0x14844c089f30556 0x412a845f02a2) (w 0x110c1a84149875a 0xeb6602815506a3 0x52424e845f85c6 0x92c00082550552)) (q (w 0x95453a80308293 0x324c2cb85930002 0xb7464781bb10c6 0x165c2c9850f055e) (w 0x9540a4814f02a6 0x5262d986770002 0x6a465488630c91 0x197c59a829d077a))) (q (q (w 0x95401881430586 0x25c4101424b8002 0x54c0d4886316be 0x2f41188251068e) (w 0x5bc0ed800104aa 0x2f411a814305ae 0x2aa2101c00104aa 0x110c0af8bf50202)) (q (w 0x25a45c682af02aa 0x50c05e82350406 0x412a8251068e 0x92c12682c30cbe) (w 0xeb433b41018292 0x12740a4c2e30baa 0x16cc00082550202 0x94428784d88203))))) (q (q (q (q (w 0x50c26c42038002 0x117a126c2510497 0x522154c00104aa 0x16cc0008255049a) (w 0x5bc28481548293 0xc433b8b350406 0x9542d981010292 0x1442f541018002)) (q (w 0x204c00f8cb88293 0x16bc2648b3f08da 0xd1c11a8a090a2a 0x110c000825504a2) (w 0x4060808670849b 0x282416e8c8f10c5 0x54c0a782af0a1e 0xeb6000836104aa))) (q (q (w 0x55438b80cd0499 0xaa412a82351412 0x9360008361075a 0x44818a5f12d1) (w 0x179434b87868553 0x8ec162869e875b 0x9345fa862f0cda 0x110c23180f70202)) (q (w 0x2e344b482af02aa 0xd1c0008255166a 0x80c2a143bd84a2 0x3dc0aa824d02ae) (w 0x19c431782c506ba 0xef40dd800106a2 0xc40b781628407 0x80c00083bd04aa)))) (q (q (q (w 0xc8c53181650012 0x954018816f0a12 0x80c14e83bd0002 0x262c34881ae82c7) (w 0x6a447681630992 0x142419181550d6e 0xa740d8816f0b5e 0xd1c1de82030062)) (q (w 0x58e000825504a2 0xf2c31783730cbd 0x331c4db84ff045a 0x53c44980f710de) (w 0x19dc12884bb02a6 0x2cbc08081630cda 0x31fa101c00104aa 0x412a886f0056))) (q (q (w 0x23a4004422d82c6 0x8b40a8815f1126 0x58c00082550406 0x20340a183ac82bf) (w 0x57c54a4203858a 0x2a520afc00104aa 0x552116c00104aa 0x7d40f7862f0406)) (q (w 0x55c33882510976 0x24473800104aa 0x57c116816102ca 0x18220afc00104aa) (w 0x19dc317867302ce 0x32b45d181630202 0x59e0b1800104aa 0x2a5c0f7cb61165d)))))) (q (q (q (q (q (w 0xd1c05e8231046a 0xc000825504a2 0x136c336420382be 0x15c407b8203045b) (w 0x310c31742038002 0x59c101824d8cee 0xd1c23181630202 0x210c264416784a2)) (q (w 0x3c464e88930b5e 0x59c01881b1165e 0x412a8251068e 0xfca0b3c15f02c6) (w 0x16bc264884301be 0x19dc30488930092 0xba40a8814f051a 0x404128834702d2))) (q (q (w 0xc40af800302c6 0x12740a381b104aa 0x20a3c1670002 0x2374652420389ca) (w 0x5a44248151029e 0x40b381470406 0x51e0af800302c6 0x59e00083610405)) (q (w 0x151c07bc0f710f1 0x9441a381bb0e22 0x59c3388001028e 0x3da0b4c1630cee) (w 0x1a5c2a389691922 0x19c433b816702d2 0x51c0b18251068e 0x55c1d641698002)))) (q (q (q (w 0xb1433882510976 0x2101c1690c5e 0x273a07bc14701ee 0x155407b821b0286) (w 0x51207bc00104aa 0xb141a3887f17f2 0x80c0af80070286 0x412881010c5e)) (q (w 0x3dc21581430dde 0x9540b0820305b6 0x58c0a381690002 0xfd4277815a81ef) (w 0xaf42bd857701c2 0xa4c2b285c90ea2 0x182407b85e10cde 0x87c317820305b6))) (q (q (w 0x58400082550a82 0x51c0b486770ce2 0x133a070c1630202 0x9441a381431766) (w 0x19dc2f0849d0ce2 0x4040b181b110f2 0x5a40b082a90376 0x3860708001028e)) (q (w 0x113425188bb09d1 0xcfc12a82e717da 0x303207bc00101c2 0x3342aa80f70746) (w 0x12411881991386 0x2f0c24e8be310e6 0x419f82550062 0x1402024c0e100ce))))) (q (q (q (q (w 0x21cc07040cd9942 0x9440a182b881ef 0xb14000825505c6 0x3dc02481570c5e) (w 0x1e1a07bc0e100ce 0x12431785e5058a 0x6ec0ab82510976 0x3de07b80e103aa)) (q (w 0x3840e581d10055 0x25a414687508057 0x18bc5a981e10056 0xae07b80010092) (w 0x257c16e81bb181d 0x12431782550056 0x40b385e500a2 0x19ba000c25101ee))) (q (q (w 0x384033800110e6 0xae25f80cc8003 0x227a024cc590a0d 0x158c3134067894a) (w 0x38615b810a819b 0x12ca07bc5dd0bcd 0x406328866f0782 0x317c40981ad02a9)) (q (w 0x13e027862a8217 0x204a0a3c3a30a55 0x3220adcc5f035a 0x230c33b415f9766) (w 0x180c14a863a82c7 0x57406641678c22 0x4ec67440cd86d6 0x11e4250848082d3)))) (q (q (q (w 0x6c625a8c3a8333 0x31aa101c97b12fd 0x544109845d1916 0x190409a85e484a3) (w 0x3409541358c12 0x1e3a006c12f014e 0x942053c51910fe 0x84c664831d0912)) (q (w 0x3ae62f881301d6 0x94604580890dc1 0x1a2a12ac2390801 0x4400429597c2) (w 0xade28a881e8553 0x200215cc1d10825 0x55215ec0010562 0x85c06142db856e))) (q (q (w 0xba600787908187 0xd46002840d1601 0x16e21aec4eb0fd1 0xd86142828703e6) (w 0x10b21b9c25f1625 0x19e21d6cb37067a 0xef662f8717056e 0xf121e0c41511c9)) (q (w 0xf5e206838907ae 0xbec5a78a171279 0xbee2618415081a 0x10344628a331855) (w 0xfdc63843f38712 0x10062bc8b7087eb 0x346406f8c830121 0x110c14381c68887))))))) (q (q (q (q (q (q (w 0x12840aa81ad0eca 0x15f2221c26504be 0xb742aa828d0a1a 0x120c3b28d190886) (w 0xeac26484d309ae 0x1822221c4a71a32 0x315c28141338266 0x2ba4076444d8b12)) (q (w 0x117e2618ae681db 0x3b21dec15b0779 0xd1c5e28645064a 0x2cdc0b7885881db) (w 0xa5c520446d8daa 0x5540328b3c88f3 0x2d3c176448188f2 0x864086449d946e))) (q (q (w 0x11600380450132 0x1902086c4c713c5 0x4bc03c44b38002 0x41a383c889a7) (w 0xd1c20780828793 0x20c181866089b7 0x20c18144e5868e 0xa6c3554303868e)) (q (w 0x13942b4800100a6 0x23d41a380830606 0x13e42fc4303881e 0x13be1b684dc89cb) (w 0x18bc3388c610ced 0xc0c20183c889f3 0x1406225810c8793 0x29a44a382331365)))) (q (q (q (w 0x8ce0b280030816 0xc2808b4d19c5 0x19c2086c10d000a 0x13f42ab45038a02) (w 0x4344428165045e 0x140c26984b305a2 0x14041198303041e 0x102c041410d82ca)) (q (w 0x28fa107c3470606 0xc54a82311122 0x2a8a117cb8b021a 0x1d742a78229098a) (w 0x434030822f14de 0xc04205820f1716 0xfb41ec80bf0e9e 0x8be2058850841f))) (q (q (w 0x1d3c11a81ef0461 0x7be5c5810d017e 0x7bc31789430ced 0xce44f280831026) (w 0x141b6805b13a2 0x2fc536874f0816 0xd1c1f6897707b2 0x1410789e480b7)) (q (w 0x16c05f874f07da 0x197c29d83c880b7 0x2e2c34e866d00b6 0x16e26984b3021a) (w 0x311404580870699 0x17fa086c1f71046 0x136c2b441ef8ac6 0x331c34d41f78806))))) (q (q (q (q (w 0x8ce05a8008841f 0x17c5458a2f0011 0x7f432f42d180c2 0x2ac2d843018a7e) (w 0x170400b8a248673 0x155a1e4caa10b36 0xe2428b83c50092 0x27542ad4049881a)) (q (w 0xc04336438988ae 0x14f433643018a7a 0x14141c689da87db 0x1ad2205c5150ac2) (w 0x102c62f42d185a2 0x134e26386988817 0x7c2058c650ced 0xf5420684d30ca2))) (q (q (w 0xfb433783010ce2 0x1c9429c867304e2 0x102e10f853f0cbe 0x10441688c1b14fd) (w 0x16642cf866f0816 0xf541f685390ce6 0x2654392853f0cbe 0x102e1f6853f0cbe)) (q (w 0xf0a269c13d1569 0x456143c38852 0x3ca26dcb050853 0xf0620a83c10f3e) (w 0x2e1a280c40d15fd 0x2ec095812d027a 0x4f42804503881a 0x17e43b486748a0f)))) (q (q (q (w 0x85408345098c36 0x1860308502820f 0x85624b8c1d09d1 0xc3e278844b061d) (w 0x4a2287c44b1665 0x5742eb40ad815a 0x117e22f86728a57 0x11229ec0450211)) (q (w 0x1160738109074a 0x4264bb804905d9 0xdb417682f909b9 0x137655c8672874b) (w 0x150623284ff0f91 0x19cc38d81e1007d 0x1b6c286865f0cb2 0x51201fc00107a6))) (q (q (w 0x1a5c2d545479586 0x15962f286710ca2 0x1cf408c85470b2e 0x151e00083d3030a) (w 0x186c327838514f1 0x45c2d784c70002 0x197c339803f0a8e 0x15342dc81931982)) (q (w 0x68c56686db0a9e 0xf4c0cf82dd02a6 0x2e2201fc29d0002 0x436d819f0a2a) (w 0x126440041a3853a 0xa7400082df05c2 0x323c5c443d382a6 0xa7400088ed18be)))))) (q (q (q (q (q (w 0x219c3664547829e 0x161c41d851b07c6 0x99c0d4874b0506 0xb8438583610b72) (w 0x50434686f105be 0x3c01f8153053a 0x186c664810286c3 0x129c19b847f1586)) (q (w 0x1cec08b85af07fa 0x218c07d851b09fa 0x7240d485470b0e 0x432f8b350b7a) (w 0x68c141880b07a6 0xf8e14e803f06c2 0x2421984350039 0x45408985af1076))) (q (q (w 0x53c08c811701e2 0x105c40580fb14c6 0x317c28a8561138a 0xa0c2a083e304da) (w 0xd840d183d31016 0x40a9814f007e 0x11cc240401d853a 0x218c58f8c6b1572)) (q (w 0x7414e80010a2a 0x1f404b403f867e 0x97c10e40978752 0x5ec1d0855c822b) (w 0x5545538b3d02ee 0xa1404b81150347 0x68a04bc29d0d1a 0x323a08ac29d0d1a)))) (q (q (q (w 0x82c59a82df0286 0x305404b811502a2 0x32ea04bc33f053a 0x5dc0bd83a71076) (w 0x25c2908155167a 0x16e204bc01d0d1a 0x2f1c237828516ca 0x26144c488ed003a)) (q (w 0xa7401f8001012e 0x17945098650822b 0x103c0d1c0470cda 0x6d2136c65f043b) (w 0x2c6402683470536 0x10f4136869d025a 0x2e040cd846f08e6 0x29dc13f8005000e))) (q (q (w 0x6140dd81cf022a 0x262459e817b02de 0x1f24476898502aa 0x419f803f012e) (w 0x160a04bc01d053a 0x142208ac51d03e6 0x27c31041b58d86 0x6d432f426d8bf6)) (q (w 0x456180970002 0xea6207852886c3 0x2f1a1e9c0010c35 0x2eea1f1cc530f2e) (w 0x10ce08a809716c6 0xa6c1a3832706f1 0xcf411c817107c6 0x74415c89df05ba))))) (q (q (q (q (w 0x7414e843302aa 0x50c1e980010d8e 0x1f1c04b8361097e 0x40a15cc3d30cbe) (w 0x15a43388ac3095e 0x1cec1e980010cbe 0x159a19ec2b9012e 0x343459a816f02f6)) (q (w 0x40a1f1c879082a 0xf8c3af8cc91586 0x197c19e811502aa 0xf4c1b08001003a) (w 0x45615c80970e76 0x5dc346883b08c1 0x268c23987c909ce 0x1e2401c868705c2))) (q (q (w 0x20046408aed042e 0xd8414e82df0002 0x135204bc115012e 0x135c0aa8bc704fe) (w 0x45614e81d1097a 0xa7400e8209012d 0x2edc1b98154803b 0x30c204bc0531212)) (q (w 0xa7416f82e115da 0x14c48480970e72 0xb8427a89888413 0xb0c39d829d0996) (w 0x14c0008a8d0412 0x3743994209830a 0xd0407d8977089a 0x247428a886318be)))) (q (q (q (w 0x744a084cb1312 0x4161873b053a 0x8240c280fb80a6 0x20d40aa427f951a) (w 0x57433685791762 0x9fc2ca8739030a 0x13ec4d642b980a6 0x2ec434281550836)) (q (w 0x165439c80010af2 0xf4c029433d80a6 0xf8e3d4866c86c3 0x9fc0e581150b5d) (w 0x1ce44a0801d081a 0x4560298a8d030a 0x144c3e485c517bd 0x247426087d5003e))) (q (q (w 0x44c08a8b350c96 0x740e28941081a 0x439c8141053a 0x2a3413f8209030a) (w 0x88416e411580a6 0x14c2cb859104fa 0x1f4c096422183c2 0x5ac42e4433881a)) (q (w 0xf6427f84330176 0xb5422b82610aaa 0x4405828702aa 0x11e446381430282) (w 0x5ae029840d11ea 0x231c336815d0442 0x824546818506c2 0x88608a827f081a)))))))) (q (q (q (q (q (q (q (w 0x413e864b05b9 0x202c0aa444d80a6 0x1134230c0531456 0x2a340c2822104ea) (w 0x886029827f022a 0xf94173831719f9 0x115c13085550746 0xa1c405846105aa)) (q (w 0xf8a226c053067e 0x45c16e88c70472 0x784110844d04fa 0x6141b085970b22) (w 0x4541048141151a 0x13a2110c05304fe 0x32433b83650886 0xac09e85930b22))) (q (q (w 0x115c64185af05aa 0x11e4141829902aa 0x45c47a865100a2 0x2a340c282210516) (w 0xcfc10481430bca 0xae029827f022a 0xa0c064ca6100a5 0x884015805304ea)) (q (w 0x614546827f022a 0xb7436186f68443 0x2a9420d80c90d0a 0x42cb85910056) (w 0x5042fc809f151a 0xd840298115067e 0x1f0a015c20904fe 0x7a4140818f0016)))) (q (q (q (w 0x894113824103c2 0x105c1028a590ce6 0x72c15c833d02aa 0xac16c82d703a2) (w 0x2a342cb85910982 0xcfc0a085f9013e 0x9fc1b08053022a 0x614337818d0412)) (q (w 0x296420286728017 0x55420b87651906 0xb640e881cb067a 0x4f4546800b0442) (w 0x82413f8115067e 0xae40db400b80a6 0x88402881bb05b2 0xd842cb85930ca2))) (q (q (w 0x8240a185e5151a 0x14c13f8115067e 0x197c13f840d11ea 0x75c2fc400b8016) (w 0xae1b08053013e 0x2ec4336837106c1 0x1ce40aa825f0422 0x14c0e581d10376)) (q (w 0x165c2c981b2822b 0x7f4336418f8376 0x2c30d818f02ba 0x197a0c7c0530002) (w 0x554105818f0056 0x63e02981d10396 0x164416f87a10445 0x430d81e10b2e))))) (q (q (q (q (w 0x45419f81550416 0x14c0e881cb0016 0x6ec1b34115831e 0x6ce08a82c2831f) (w 0x262453b80071345 0x14c00089ff0996 0x132c0ff41d789ea 0x439d84f503ae)) (q (w 0x4560d9811500a6 0x165c2c884bf07c5 0x6ce02980010c36 0x16440a087c50bf1) (w 0x197c11c861b0b2e 0x6cc48e80530002 0xb7411c82e103c2 0x15820d9c11500a6))) (q (q (w 0x3ec36c808d164a 0x163c43184830942 0x4337820b0b26 0x3ee029873b04ca) (w 0x2e0436d854f07d5 0x121c00e83b102aa 0x99407d81ff0402 0x2c00081b30e76)) (q (w 0x14c16e820b05c2 0x14419940fb822a 0x50c2f282c30367 0x3ec029811505c2) (w 0x165c2c981b883af 0xc9c457837883d3 0x19b425f84f1075a 0x75c0f4815702ba)))) (q (q (q (w 0xd8413281550286 0xb7410582c30e72 0x454005805305c2 0x31b40aa40fb81f6) (w 0x14542b08115882e 0xabc4ed81ff011a 0x439d82c3053a 0x18ba0ebc20d00a6)) (q (w 0x163c14e81e998ce 0x7f6029828d03c2 0x1ce4029857918c5 0x7842c781e883ff) (w 0x5ac22641e9851a 0x25c0e88a4904ea 0x7a413d827d0192 0x3ec0eb81fd0e72))) (q (q (w 0x179204bc00b00a6 0x297432880fb8d42 0x74455282650982 0x1ce400585970b26) (w 0x5ae1b0815d00a6 0x75e20688f5038d 0xd8433781b30a55 0x14c0a185e50c5e)) (q (w 0x19ca0d9c16b0192 0x163c63441e998d2 0x349c2a68d2083fb 0x81602980010b5a) (w 0x37c10287b5024d 0x1ff4171823904ee 0x1ce42cb85910b1e 0x19cc20e841702ba)))))) (q (q (q (q (q (w 0x32431781b303fa 0xd84029828d02d6 0xc1c0aa41b38016 0x7f433981b3034a) (w 0xa341b080970016 0x324317841d082e 0x84c0ff40c982d6 0x1ce4064866d0896)) (q (w 0x1a140b9841a8193 0x19b20d9c0010896 0x6ec0d981ff86e2 0x32439c825f05ba) (w 0x6ce1b0800b00a6 0x19ca102c0970a09 0xb742a6820503be 0x105c33681550396))) (q (q (w 0x19bc222844b08ae 0x32402983610e72 0x130427141df8366 0x11ac2338c830906) (w 0x81633785930b1e 0x1944641836502d9 0x45c25088f509d2 0x25c2c982850506)) (q (w 0x17940e582e103be 0x6cc0b581550f9a 0x197a08bc0530192 0x8941b0809f03ae) (w 0x50411c85f9022e 0x72c4ee82e105ba 0x16440ae816b02aa 0x32402983610b2e)))) (q (q (q (w 0x104410240c98366 0x32433686850802 0x14c39c800b0002 0xdc2064c1df0366) (w 0x2b3c33941178376 0x5b61c0830c82d7 0x1b8a0d9c29d178d 0x14c0a082df0e86)) (q (w 0x17e45b1830883af 0x14c000865f0c36 0x75c3a1847083bf 0x14a0ebc0530282) (w 0x247400e42059826 0x3ea105c0530413 0x5fc27480fb86ea 0x162c2c383a705ba))) (q (q (w 0x5740e885970b26 0x430d89df0cda 0x164c07d420d80a6 0x430d815d0b2e) (w 0x92c0dc40fb80a6 0x3ec2748459018a 0x25c2cb8593118a 0x19b40ae841703a2)) (q (w 0xccc000861b13be 0x14c064833f0016 0x40fe861a818b 0x31433940fb80a6) (w 0xa74317828d01f6 0x3240058333041a 0x30a42f240c580a6 0x11a207dc05300a2))))) (q (q (q (q (w 0x2c19285930b1e 0x120c0dcc66f0666 0x7542f240c5818a 0x3ee029805101f6) (w 0x3ec0c7c00b031d 0x32419980c5040a 0x161c5b6815481f7 0x13ac02982050e7a)) (q (w 0x16f40eb876e83fb 0x7f433989f902aa 0x8140dc848301f6 0x32419f8001018a) (w 0x164c3d740c580a6 0x14c614800b0b2e 0x32406286708193 0x3ee4ad81c48193))) (q (q (w 0x19ca064c18f0191 0x314161418f89ea 0x1cac06e8c168373 0x99463381e70ce6) (w 0x163c30d862f02aa 0xa3404b800b0002 0x6e415582af053a 0x76206ec0530192)) (q (w 0xac406e8207069e 0x32414681b9053a 0x31400580530b1e 0x376062873a8193) (w 0x5520dccb7700a5 0x50c42681b91646 0xb820dcc2c300a6 0xb0c0298b23180e)))) (q (q (q (w 0x290c08989b283b3 0x21a431a801d0e36 0x105c33d872b0ce6 0x17ac0288657098e) (w 0x194426381fe83fb 0x2c34b85e500a2 0x6e4000861b0192 0x37402982c309be)) (q (w 0x8e40fe41ff818a 0x186c064809705ba 0x7640ff81b90002 0x37402982c309be) (w 0x31a431741fd818a 0x163c0fe828d053a 0x19cc000861b0016 0x131c04b84170e56))) (q (q (w 0x6e42f580510cae 0x37402982c309be 0x3e40ff80c50192 0x14432b84c70776) (w 0x137c0dc81ff0bd6 0x164c06480dd0586 0x2c02980010b2e 0x331421e40c9818a)) (q (w 0x14c2a68a0a81f3 0x18bc071860913fe 0x314029809701f6 0xdc433680f904f2) (w 0x42c7862f03ce 0x19cc0dd80c90016 0x3ec06284f50836 0x24720dcc053012e))))))) (q (q (q (q (q (q (w 0xe7455341fd8192 0x19cc28a86e118be 0x197c029813d14aa 0x17e4105862f03fa) (w 0xb8416e823904ce 0x32404b80530372 0x32602980010c36 0x7a439585150229)) (q (w 0x25c005858f0c5e 0xa7415582af051a 0x3741b080530192 0xbb2005c0c50586) (w 0xcfc62882730fd2 0x28843f18b0c812f 0xd840ab815d0cda 0x18bc5b28284818b))) (q (q (w 0x165c2c8822703ce 0x19cc1b0800b097a 0x97c10d82df0a32 0x1fc443540c980a6) (w 0x10640d0847b08fa 0x145c1cf82dd0b2a 0x31cc27182ed0a9a 0x72c2468929166e)) (q (w 0x25dc130809702aa 0x376029800b097a 0x106416e847b10e5 0x145c0e5848d0b2a) (w 0x115c04b82ed02aa 0x2c22a844b0a9a 0x72c486409780a6 0x14a08ac4bd00a6)))) (q (q (q (w 0x4542ad81b99622 0x32204bc00b012e 0x5546778519018a 0x26f42fc81d1013e) (w 0xe8c2a5897b022a 0x37432f80970a9e 0xcfc1b0800b097a 0x10ec439409780a6)) (q (w 0x2c04b82eb05ce 0x164437d862e818b 0x3261b0815d0b2e 0x2c064896510e5) (w 0xac16f8a210cda 0x31402981b90cbe 0xae10d85190ce6 0x33bc0158bad0015))) (q (q (w 0x1d9c16e402b82aa 0x4541a5854d066a 0xbac02984bd0396 0xac22b882a818b) (w 0x12f404b848b018a 0x1552015c0530016 0x15b204bc02b0372 0x2c00085930b22)) (q (w 0x6e45d8866d02ba 0x111402983610056 0x341c33940c5812e 0x2eb432f40c5818a) (w 0x10ea062c00b018a 0x11541758873081a 0x197a04bc00b012e 0x25c4bb897b0f8e))))) (q (q (q (q (w 0x6e42ab8361018a 0x68455e40978056 0x25c0e5800b05ba 0x164c2c88a0f00a6) (w 0x19b40ae8115088a 0x25c24681cb166e 0x31602983610016 0x3262c98591141d)) (q (w 0x1e3c31787ab0ce5 0x31411c80c90bfa 0x2cdc222866d02ba 0x25c0e5848d022a) (w 0x14c00083610056 0x4f441d402b8016 0xb742c5854f007a 0x54c15789c503b2))) (q (q (w 0x2c161887910a2 0x182201ec0530056 0xa3415881e70f4a 0x6e459a82dd0c5e) (w 0x186c161858f007a 0xf602980010056 0x19ca04bc01f1025 0xb0c4288097007a)) (q (w 0x155a01ec00b0056 0x6e44bb82dd0b02 0x14c01e8491091e 0xf601582c30016) (w 0x27cc2ad817b02a9 0x123c0dc8977018b 0xac161800b0922 0x6e406282c28193)))) (q (q (q (w 0x182403b862e818b 0x163c14682b1053a 0x4015861b0586 0x2744179407780a6) (w 0x3141ec80770b16 0x2c16185970b26 0x4015861b02ba 0x1de06481bb00a6)) (q (w 0x2bbc10180991401 0xff417683c716ce 0xcdc003803b12ee 0x162c28f898b035e) (w 0x54c15789c5033e 0x25c339841900ee 0x21e4336803d0192 0x2c161805310a2))) (q (q (w 0x19ca01ec40d0056 0x2714286851502b2 0x432f800b0c36 0xb0c01e801d0c5e) (w 0x27b203bc02b00a6 0x27c60b867316de 0x5040ed85f902f6 0x432f861b0286)) (q (w 0x6e402982c3007a 0x26ea04bc02b00ee 0x38c63b409998d6 0x212c04b860905be) (w 0x26433981e70b1e 0x18bc00580770372 0x186c161803d003a 0x25e02980010056)))))) (q (q (q (q (q (w 0xa3400087730c35 0xb74158860901c6 0x18bc03b81b9012e 0x14c161803d003a) (w 0x1fb4336403d8056 0x19cc6358ab9182e 0x186c2c98591007a 0x14c16180010016)) (q (w 0xae01580770372 0x75c439840d03bd 0x72c0aa89f90ce6 0x1bac102848903c6) (w 0x1ce4029800b0e76 0x45c0f1403d8056 0x19b402980010c36 0x1cec58a8185007a))) (q (q (w 0x1de005802b0e72 0x14c03b829d1049 0xac39c873b0016 0x304c210882a80ef) (w 0x122425e85930b22 0x57439d800b0e72 0x4015861b0cda 0xf403b841100a6)) (q (w 0x78c4fc8b72812f 0xf403b8419012e 0xac39d87390912 0x29f2005c0530016) (w 0xae000861716ee 0x1a5201ec00b183d 0xd4433940538ac6 0x25e00581c280ef)))) (q (q (q (w 0x25e204cc00b0a89 0x8ac1de810b08a6 0x31620685ad0a2a 0x161c24d8625088d) (w 0xfc0aa8cc30d26 0x2c081403f881a 0x3760058c2c8193 0x157a081c00b0311)) (q (w 0x2c32341158016 0x72402885de822f 0x3ec0bb81550c56 0x73c2ef40fb85be) (w 0xabc315815500a2 0x2394548413d853a 0x13f427f8129003a 0x200407d800f1a16))) (q (q (w 0x3ee09e804d0002 0x5544c4801f1305 0x56600e80010646 0x5760a184d90ca1) (w 0x62616f817702b1 0x1442ef87cd16e9 0x27fa0d7c13d0c56 0x554484849901f6)) (q (w 0xb7c2dc81770c96 0x4f40ae81af0312 0x72c1b740fb8002 0x195a09ec00b058e) (w 0x11c51341498292 0x3ec0c4c5f102bb 0x72c0a481bb04e2 0x6be0e485e902a6))))) (q (q (q (q (w 0x1440d781dd183d 0xb1c0e481cb143e 0x6be00581530056 0xb1c50f8425183d) (w 0x57432e41b98016 0x6e413880fb02bb 0x5240dd81af0caa 0x54c01581c90396)) (q (w 0x6ec0ae865481f7 0x14e433984f50292 0x54c01580fb0e4a 0x5760e581a50392) (w 0x57402881890bd1 0x1c9429c867309ea 0xac0d281bb01f6 0x7240e5814902a6))) (q (q (w 0x576396867281f7 0xaa07bc53901ee 0x33c09ec153027a 0x54c01580f70ae6) (w 0x6a407d819f0002 0x340a07bc1c900a2 0x3dc2f888630cc6 0x72c0a481a50376)) (q (w 0x3ec0cf872d0bce 0x11c0e480510352 0x45a07bc1c90396 0x19cc4c485df0bda) (w 0x67c000805101ee 0xac0e58a1f034a 0x197207bc1c902a6 0x53c0a981590ac6)))) (q (q (q (w 0x45e07b80fb034a 0x4f2027c00b009d 0x72c50f804f022e 0x574617404f81ee) (w 0x3ec07b804f0a72 0x54c0d4819f0056 0x1054053402b8002 0x29e00581e4809f)) (q (w 0x19ca07bc1f10ce5 0x105433940fb83e6 0x4f63668672822f 0x8020a4c4eb0835) (w 0x13ac1ca415989d6 0x6be28a86728313 0xe5a0dcc51b0ce5 0xe3433941c389d6))) (q (q (w 0x74627f86728397 0x19ca0ebc00b0999 0x7ec33941d98a2e 0x77e0fc867283bb) (w 0x1b9a0f2c00b0599 0x1bfc33941e78016 0x7c6275841883d3 0x19ca0f9c8130ce5)) (q (w 0x225433941f9900a 0x7f6497867283f7 0x19ca0ffc8d50ce5 0x2c42f42018d4e) (w 0x81647486728407 0x19ca103c00b1875 0x13ac4b8420b902e 0x84e4c68672841b))))))))) (q (q (q (q (q (q (q (q (w 0x19ca10dca150ce5 0x13ac55442219466 0x906275896e844f 0x19ca125c78f0ce5) (w 0x13ac539425f94b2 0x9ce27588da84c3 0x2c5a13aca530ce5 0x1cac339427789d6)) (q (w 0x9ee00582ca84f3 0x19ca13fc8810ce5 0x20f4339428197c2 0xa2e35b8672850b) (w 0x19ca14cc9110ce5 0x24dc33942b990c6 0xb2e2758be48587 0x19ca166c4eb1769))) (q (q (w 0x26b433942d5982e 0xb66600867285af 0x262a16ec00b1671 0x317c33942f389d6) (w 0xc2638b8672860f 0x19ca186c87f0ce5 0x2c62e432398d6 0xc9e4228672864b)) (q (w 0x199a199ccdd0ce5 0x13ac330433589d6 0xd2e44c8672867b 0x149a1a7c4eb0cf9) (w 0x13ac5a8435189d6 0xd96275852486c3 0x13b21b3cbff0ce5 0x267c339436f89d6)))) (q (q (q (w 0xde6332867286e3 0x19ca11dc4eb0475 0x1e04339438d9032 0xe5e005866a872b) (w 0x26ca1cec4eb0765 0x13ac3d143a789d6 0xec62ec8672875b 0x19ca021c4eb0085)) (q (w 0x3414339401f803e 0xf1e67f86728767 0x310a1f1c50b0ce5 0x92433943eb8016) (w 0x19603286728493 0x2c32200c00b0c45 0x2024339440589d6 0x106665f8672882b))) (q (q (w 0x19ca20dc5610ce5 0x3144339441d8e66 0x10962758a768843 0x12da221c5670ce5) (w 0x2c267444d8016 0x5ce0b9867288ab 0x1b4222cc4eb0bed 0x19ca230c4eb0016)) (q (w 0xd7c33940838106 0x8ae115867286bf 0x2fda233c4eb0ad1 0xd34339446989d6) (w 0x32e0658672869b 0x2792235c4eb1295 0x2c0a2447189d6 0x13ac660414589d6))))) (q (q (q (q (w 0x936005824c88f3 0xb021f7c00b07dd 0x138433942c18016 0x6600c867288f7) (w 0x19ca0adc15b0ce5 0xb6c339425184a2 0x96012867285b7 0x19ca075c0eb0ce5)) (q (w 0x2c0d8410b8216 0xade15b86728363 0x19ca1dfc00b077d 0xfd43394295852a) (w 0xbee17d867287eb 0x19ca223c4470ce5 0xf04339447f893a 0xb4616886728783))) (q (q (w 0x19ca005c00b01fd 0x12433940ff877a 0xef61f986728093 0x19ca1ebc3d70ce5) (w 0x424339410d821a 0xfce68986728213 0x19ca1f3c3e70ce5 0xfc33940c5818a)) (q (w 0x13e0278672807f 0x108a240c4f90c81 0x194432f82f50a76 0x19ba211c40f081a) (w 0x12b412642038406 0x53c3bc424d8ce2 0x122629c803c890f 0xf2245c4db0079)))) (q (q (q (w 0x112c21c448d87c2 0x10c01e4499958e 0xd7c20b830c8937 0x127647e85a686bf) (w 0x1d225bc6f10de5 0x1152069c2e301a6 0x12bc01e4455890a 0xd1c14d803c890b)) (q (w 0x133e201803c899b 0x79a26ac4b90079 0x214400f44d7851a 0xc4454d44d9881a) (w 0x2d043b184008623 0x212c4008217058e 0x186c158812f067e 0x19c210bc65f0002))) (q (q (w 0x10a401e42c7895e 0x14dc2338217058e 0x31c4f642178cbe 0x10a632f87c7184a) (w 0x74e25384ef03a5 0x10442078199158d 0x15fc27985af124e 0x154c4c883210a1a)) (q (w 0x129c0e9831316b2 0xbb41c28137007a 0xf345b186410eea 0x186c162853708ce) (w 0xfe432f85f90852 0x2ee410b83f107ee 0x74e2078a108333 0x4dc0e982c50289)))))) (q (q (q (q (q (w 0x18bc0cc809d0c82 0x2620ccc217025e 0x16402a82531586 0x80a129c13701d2) (w 0x80e5478b050d22 0x109465c8b631771 0x21410180b904ee 0x19441298123013a)) (q (w 0x119c09781371372 0xa9c074865b0a6e 0x190432f8199042e 0x27641974085842e) (w 0xdb41d2835b098a 0xbb420682f900ba 0x48e206849c813b 0x220ccc5030011))) (q (q (w 0x10343468199122a 0x2141fb85070312 0xb408380ac8407 0x212c10180e7156a) (w 0x214097840d0a0e 0x14e404c42038562 0x186a10bc2c508ce 0x18bc328821711e6)) (q (w 0x103409b8753013a 0xfe404282030c82 0x1902042c12f07ee 0x21404ec5f90266) (w 0x1b40be8a5c8267 0x194408a867080db 0x742e9862e822b 0x4cc09bc3f10cbe)))) (q (q (q (w 0x2a5a0bec0850c12 0x22c5e9820390f2 0x241d4812701be 0x85e20688fd1516) (w 0x19bc1798ccd0079 0x430d85390362 0xe43e18253858a 0x85c02a89d90252)) (q (w 0x5f420688fd08ce 0x4ce09983f1025e 0x17942fc81310c11 0x1822042c0850266) (w 0x24543e14133826e 0x103405585b11a16 0xd940d8866e826f 0x98c133825d02aa))) (q (q (w 0x2c820bec56b0a72 0xabc15581550e96 0x4dc0be82df05c6 0x103405585b104e6) (w 0x186c042812f0266 0x1942042c1350002 0x114c0aa4133849a 0x4de65c85551352)) (q (w 0x136c206840f0289 0x8601080d4828b 0x186c2f2823d0591 0x5f63f386410bf2) (w 0xf210bc1cd089d 0x29341ae424d8952 0x1814326407b80f6 0x2fc1d3427782ce))))) (q (q (q (q (w 0xb2612d86de817f 0x70e1a381c30105 0x15e02b836d06b5 0x59e13b81670c51) (w 0xf213bc8c30c5d 0x103c38442f38d3a 0xc4e05e865e85f3 0x233c3a4809d0901)) (q (w 0x2bcc175839f06fe 0x70c45784c50722 0x2a4000840f010e 0x19b2043c8d7017a) (w 0x1d7c45784c70206 0xa6c18981f70656 0x2e2c46b8087068e 0x40e29f861a810f))) (q (q (w 0x21c1cc8cc90999 0x22bc26284c7094e 0x70e02f84d2810f 0x7a14dc4670919) (w 0x98c37441898312 0xc4e3b1803c85d7 0x186c18082c50e8a 0x81a190c62f0002)) (q (w 0x93433843018602 0x3324189432b8cde 0x14fc00e87210646 0x29c2197c61b0cbe) (w 0x25dc1d084190822 0x120c33781af0aa6 0xd6e18382b90682 0x190404e828f0129)))) (q (q (q (w 0x1824317800104b6 0xdb6064861a86cb 0x246c32f844706ca 0x112c22886710212) (w 0x18bc1628cc906b6 0x1d8c18382b90682 0x186c29f83128213 0xb16337856f058a)) (q (w 0x54c1278be30061 0xca61948b4a8627 0x14ca185c3b70615 0x5521adc8a3010e) (w 0x75c241815d0326 0x45c12f844508a6 0x75e14781e682bb 0x6bc07f896d12ed))) (q (q (w 0xa3e207870683cf 0x79a1b2c1690b4d 0x16d41b241e7803e 0xdfe23b815486cb) (w 0x18ba1c2c0590259 0x119c24d4391864a 0x4ec2808bf8873f 0xf141d08bde874b)) (q (w 0x25e41a98412874f 0x45c100816f10f6 0x115c20685ad0886 0x103c18881a2876f) (w 0x76432f85ad0876 0x73c0b7817b0aaa 0x9945db87f905c6 0x5b21fbc40d025e))))))) (q (q (q (q (q (q (w 0x257430d808f030e 0x384124834d027a 0x103432f812f0b5a 0x19ba047c40f065a) (w 0x60c23e81570f16 0x9d42a7862f032e 0x20403f81051556 0x54425283fb011e)) (q (w 0xf342fc809d029e 0x4840268075063a 0x154004832d023e 0x2df4011807300b2) (w 0x2c143f38317025e 0x103421d875b143e 0x1fe1fb840f0b5a 0x32420182a704e9))) (q (q (w 0x1fc16a82590c36 0x27432f8b05143e 0x16b43ad831d081e 0x16402a8009023e) (w 0x4bc5be802300e6 0x1f9c206843b062e 0x9641b6402387ee 0x2a54361842280ff)) (q (w 0x20622981750cda 0x100c03f82d5088a 0x12ec206865f11f2 0x202047c40f0ca2) (w 0x194425d84450aa2 0x1fc2aa4081881e 0x23c33b85630102 0x103432f86510976)))) (q (q (q (w 0xe841d18045081e 0x1f9c04e812f0046 0x186a011c3f7160a 0x14ec29f866d1326) (w 0x1fe206865f0756 0x7ac50f83b71961 0xb6c18a807e8103 0x2040a781510046)) (q (w 0xeaa011c3f7081e 0xc4454a8619062a 0x7641fd843b008a 0x156c2aa82d516fa) (w 0x8c0b7817702f6 0x2743f3840f0102 0xfdc206812f0b5a 0x118c2674023801e))) (q (q (w 0x5841c7844080ff 0x20622985ad04b2 0x872047c5ad0be5 0x99432f80e1908e) (w 0x3c0478b7d08fe 0x30e40704105881a 0x23c32f8265020a 0xdb432f40e1881a)) (q (w 0x1034047875f1992 0x23e00084db01c2 0x3861b8868905a9 0x2054002832f0db1) (w 0x242c697831906a6 0xc441f283a10736 0xadc5be85ad0882 0x5c40bf8259035e))))) (q (q (q (q (w 0x416206800f01c2 0x105a08fc40d0d51 0x41615b811f020a 0x96439081e50c81) (w 0xa3404780230472 0x47e15b83a1060e 0x2542fd881b1935 0x29ac320814f02a2)) (q (w 0xa3404780230806 0xb5469783a1060e 0x3c5be894f023e 0xadc1cd8105081a) (w 0x11342078656823f 0x190432f80950cf6 0xc1c1468b05023e 0x11fc04780230742))) (q (q (w 0x3c5be8105129e 0x89204ac2b7081a 0x1ae41dd862104da 0x190420686190cbe) (w 0xb5411c8259160a 0x11fc04a83e5063a 0xadc5be8105129e 0x23c0078023081a)) (q (w 0x40e081865e812b 0x16b466484870655 0x254081817709b6 0x12e41df4105881a) (w 0x136c33b85630cda 0x2df4082847f012a 0x19b2082c40d001e 0x47e29f84db09aa)))) (q (q (q (w 0x170c09ec6b90ce1 0x128c0ec83e5062e 0x47c229847f0aaa 0x158c2fc8641047a) (w 0x186c5be814f0b5a 0x25404784db020a 0x103432f8023001e 0x19da082c0950cee)) (q (w 0x168420b411f812a 0x5b60868a6b0666 0x206206840f0101 0x5b6102840d02d9) (w 0x41404082590902 0x5be011808f012a 0x26f40dd82770c81 0x47c01185ad02de))) (q (q (w 0x41412c808102da 0x5be0a7808f012a 0x62c02384d112b1 0x48408d807300fe) (w 0x5d41bb8463046a 0x116c22b818102f6 0x103c0b6816f088a 0x96408f84db0102)) (q (w 0x3c2068b7d020a 0xa642404073811e 0x53c12c8c0303d2 0x1cc04a808f0046) (w 0xe241ba817c80ff 0x190411e813d0b5a 0x1fc26d85f90c36 0x23c039881f03b2)))))) (q (q (q (q (q (w 0x22a2011c023001e 0x39400380050b6a 0x64c69640738166 0x25ac0aa81d908a2) (w 0x45c2d680230496 0x206463821a80ff 0x594040854b0495 0xc1417d820108be)) (q (w 0x45c2068003128e 0x72c1de81fc8103 0x4ca047c117000e 0x274424940958e4e) (w 0x1b6c2238417063a 0x56c11582d50612 0x30a072c5ad035e 0x3dc1188aab08ca))) (q (q (w 0x96c1b441059882 0x47e189837e8237 0x122a090c4db0899 0x136c064413d9992) (w 0x5be26d82dc8193 0x8f429f86c30449 0x186c2fc809f0c82 0x5de26d840d0cbe)) (q (w 0x19c4201815d1991 0x19c40df803d0896 0x51401183b90896 0x186c320853f02ee) (w 0x2d8c32f84bb079a 0x194426d840d001e 0xcc4176403d881e 0x25e26d809682bb)))) (q (q (q (w 0x88a0bbc4db0535 0xc1422f417b89b6 0x118a00bc081002e 0xec455408190f2) (w 0x6542618327022e 0x5f625c848a8077 0x4520bfc4db08c1 0x119c245411589b6)) (q (w 0x4fc02e81248307 0x14e41ee83e2824b 0x4bc28041878e4a 0x9e4161826e8317) (w 0x65e26d8c36832b 0x10020f4c0c90c41 0x136c17941fd89b6 0x6de26d81b68403))) (q (q (w 0x1e620f2c4db03c9 0x136c2a1421b89b6 0x88e26d83ee843b 0x262112c4db0ac9) (w 0x136c0da409989b6 0x37626d80dc836b 0x29a125c4db0909 0x136c12640a789b6)) (q (w 0x99626d8488849b 0x122a136c4db073d 0xa340f242779a36 0x16bc253848a83cb) (w 0x9d60778274851b 0x2bca14dc40d11f9 0x14c41a441898312 0xb0e00085cc854f))))) (q (q (q (q (w 0x143a16ec4c30781 0x14e40d842f3897e 0x65e29781968363 0xc3a0afc34702bd) (w 0x1c05642fb897e 0x5fe0bf865e815b 0x122a187c33d0915 0x11e424543118ebe)) (q (w 0xc5e1f0848a8627 0x7ec12788771471 0x32c11843198426 0x59a140ca6b0502) (w 0xeaa0b3c0f101ce 0xadc20f431d9962 0x21e40f5432b883a 0x694143432d9962))) (q (q (w 0x10c245432f833e 0x30c0c48aaa8087 0xaf416183f51882 0x1404425868d0562) (w 0x1261ea80488187 0x48a15ec5390305 0x1e7400441238a02 0x140420681c31516)) (q (w 0xb408380ac8387 0x103409381291516 0x30a056c2b11096 0x21e41ce8321031e) (w 0xb840dd87b30cda 0x1340e1840d0562 0xc8454086708187 0xe7400b41078cde)))) (q (q (q (w 0xe642454017881a 0x19dc08380170377 0x240cc84bb0186 0x186c07480e70806) (w 0x48c2f285010002 0x5e09781c30ca2 0xc9a061c0010375 0x13dc08380c3057a)) (q (w 0x48c2f280010c36 0xdc01a80ad0cee 0x49c54584bb0252 0x70c328840d002e) (w 0x2a2c01a8393025e 0x103400b81270252 0x200c0044017825e 0x10341388a990f86))) (q (q (w 0xe6404b40ad8536 0x1dcc2e4866f05ba 0x18bc35686090526 0x31045534107895e) (w 0x41c33b8253072a 0x18bc20180010c36 0x179409789230ce2 0xb0c2fc86090262)) (q (w 0x30c416f4199825e 0x41c33b884d1852 0x186c49186710332 0x276400380ad0002) (w 0x103402a81290072 0x182409885e5025e 0x19da01cc5f9002e 0x19c40aa81070556)))))))) (q (q (q (q (q (q (w 0x40ea81cf0392 0x41c0368028820f 0x154094802f0072 0xa6c000861b081a) (w 0x182409885e5015a 0xa609785f9002e 0x71c48e825106f1 0xbe0458077132a)) (q (w 0xbc0d882030cdd 0x2409383a90116 0x18bc20180291516 0x4c42f2829b015a) (w 0x4bc20680170c12 0x5e2fc80010c36 0x29a014c7250915 0x840aa402f88ce))) (q (q (w 0x19c2010c0af0de6 0x1d1424540398496 0x240e583ca80db 0x1b942068a3b06b2) (w 0x1b9401980af8156 0x5c206891d0672 0x26a083c01f025e 0x1401086f31096)) (q (w 0x4c405780628263 0x247408386f1004a 0x1b9401980ab07ae 0x5c2068339025e) (w 0x29241318b20815f 0x2203ec07d02aa 0xce437280331476 0x212c2ed4107881a)))) (q (q (q (w 0x41c03186f302aa 0x1b9401980ab00fa 0x41e378840d0672 0x9cc04283f90fad) (w 0x2ac2068339020e 0x2bc09780171066 0x1f603e8008810b 0x20cc042829b109a)) (q (w 0x4bc37280330156 0x21600b840d0672 0xce403ec03300f9 0x103405586e50536) (w 0x1dc04781c6815f 0x46446c800912fa 0xce401980af0392 0x1034372805d0536))) (q (q (w 0x2424079408f8156 0x33410e407180e2 0x332433881c110f2 0x4038848b019e) (w 0xcc0478005009a 0x2ac3ce832d0672 0x1b9457283dd0e4a 0x3f44184071881a)) (q (w 0x1c401086f30136 0xf5c2068339000a 0x1f437240218156 0xf740a38aaa80e3) (w 0x240e5808907c6 0xcc000861b0042 0x21419c812f0dca 0x9a010c40d002e))))) (q (q (q (q (w 0x36406a83db001a 0x10343fe82df0432 0x544055812f0dca 0x84006c01704ba) (w 0xb8c0d280708043 0x103419c80ab05be 0xd5c1aa8344804f 0x34c1ba809480e3)) (q (w 0x6ac038800100c6 0x1b9401982d3035a 0x98c0aa8a9904ce 0xf2c1e2800d004e) (w 0x2ac3ee80a505da 0x171c19c808b07fe 0x4bc0428017081a 0x69c038806280fb))) (q (q (w 0x1f417087cd0352 0x1f741e582ed07fe 0x171c0aa808b014a 0x98c19c86e50066) (w 0x4bc042800d004e 0x2420680170156 0xce409786e50066 0xe72006c40d002e)) (q (w 0x343728027881a 0x3609780170042 0x19b425e852f0071 0x303c33788790b5e) (w 0x18bc2f28641037a 0x13457283dd0cea 0x4d41678403081a 0x194200bc00d00b2)))) (q (q (q (w 0xf7457240218132 0x11c41e54039881a 0x122a02cc40d124a 0x2654664407187da) (w 0x103400b812a80fb 0x4aa00bc0bb025e 0xa6a042c12f081a 0x3400b87e7025e)) (q (w 0x2b5c21b87ea802f 0x2160558084811f 0xf2c0478727040d 0x22c044840d00ee) (w 0x1dc296820680ef 0x246425d83dd0cea 0x22c042805d0ca2 0x4d4317812f01e6))) (q (q (w 0x1de006809d0156 0x5c0048187040d 0x3404e86510976 0x1dc5d381250c36) (w 0x103409a862f025e 0x1de006809d0156 0x4d403b80550255 0x1034006809d0156)) (q (w 0x39c29e4077825e 0x1dc0978122810b 0x5c0c580088113 0x2ac097840d0636) (w 0x1dc044800d0fce 0x1de1ee80fe802f 0x24d2044c40d0795 0x1b24245408b881a)))))) (q (q (q (q (q (w 0x2560d6849e811f 0x4d200bc403002d 0x5c006812f015a 0xb3c09187e68133) (w 0x4bc00680170132 0x5e09d8122801b 0x1c5204cc48f03e5 0x3c55b409b801e)) (q (w 0x2be23c8264814b 0x33612784a10515 0xfc3c4846505ad 0x10346618587019a) (w 0x33e18481af007f 0x19b408b85490cdd 0x8ac208865f0a76 0x10345b1815b035e))) (q (q (w 0x100c24580d3828a 0x55420786510c5e 0x51401183cd0426 0xb9206ac40d16c6) (w 0x53422881d902ba 0x91c122855b0aae 0x14ec3368acb0472 0x67431783cf07a2)) (q (w 0x8c1e6821302aa 0x51432f80010c82 0x19dc2068b630bf2 0x356201848b01aa) (w 0x3660d789c50589 0x36606c83eb0ced 0x35430d853f0649 0x356206865f0c5e)))) (q (q (q (w 0x3ce6618bcf0571 0x1f0c08e816503f1 0x197c29d866d01fb 0x84c0aa8ae104e2) (w 0x8c06a8a6b079a 0x25c2068b63028a 0x29ac0aa80f30cee 0x51401183cd0426)) (q (w 0x3ce06a840d16c6 0x19da067c0cf01fd 0x14fc0678097812e 0x8c06a80f30c36) (w 0x197c0a28b63079a 0x7fc3e740d5881a 0xa4413d81bf0ce2 0x14ec069866d0cee))) (q (q (w 0x17e4063865f0b5a 0x5543f386410c5e 0x5141e682130046 0x103c328840d16c6) (w 0x100c24580d50002 0x108406c8154818f 0x31c30d853f007a 0x8c32f83cd0c5e)) (q (w 0xf62068b63028a 0x2740aa80e915c1 0x31e000821314d6 0x31c069c0c90c35) (w 0xf406786770ac6 0x5145b183cd0046 0x32ac06a840d0cbe 0x414137403d881e))))) (w 0x235c0b6834d0d5e 0x29ac00085a1022e 0x63c40d021a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(5,79169199734816),(6,1761313),(7,1826969),(11,14429692049),(12,896319142465953906),(14,139102583791803),(15,121510464962674),(16,13825425526),(17,136904164319346),(18,1139531664957284466),(19,118207097659507),(20,136347630026807),(21,927847637990088719),(23,126457662586995),(24,1121499123901980838),(28,1121514514984067207),(29,76171182131349937166835826),(30,14966521945),(31,5132066197616139976383142858915954),(32,1121502421430042769),(33,1116992771334234222),(34,66498926686394856798036107),(35,131955220938833),(36,1121514519010951282),(39,1121525515335147634),(41,138555109105784),(43,7822351843439678726283),(44,968382781603332211),(45,136903090692231),(48,968387732291666055),(50,76473745650164368942637170),(51,623994324130717185556459651244),(54,128655343665262),(55,16108052591),(56,126452025376823),(57,999912379256119443),(59,9335174018564957085810),(60,113811735707783),(61,5111783787106347388627873710063731),(62,15503908987),(63,616565172479421903951046803570),(64,1080993118085038191),(65,999901933895303246),(66,66498742218954119702519947),(67,14161666199),(68,118211594469526),(69,972895730301067417),(71,1117019163639890030),(72,67076383916058),(73,531473140380385302),(74,1135039063399415997),(75,16912400494),(76,9335174026811630264434),(77,102815075868819),(78,105563586494497),(80,999901931882307726),(81,531473140380483606),(82,10268844167),(83,126457662619766),(86,118210050654353),(87,128650578870327),(91,8486502191234995904659),(95,968387731620159603),(96,963870386017198219),(97,126456790204526),(98,626472924034087127944053293170),(99,626472621950192646284800884850),(100,67077591982135),(101,6936818045460558168178),(102,616565775355749590240582762610),(105,100063746310231),(107,495439944778039310),(109,1116998272919207993),(110,62126769537080),(112,626472924144713527747822157938),(114,626472923997180124048473301106),(117,9335174018562675138674),(118,70730646913605591789731854),(122,9335174030110903435433),(123,100617462112370),(124,8781695141208057626801),(125,102816485367922),(126,69823694172875455334334522),(127,1139547609688113266),(128,1135039063197859882),(129,14362787959),(132,76473745623143321672564850),(133,9335174018562608398450),(134,1017931176080760946),(135,4462655056206179551408873255616652),(136,66498926925102680015872140),(138,131955220758646),(139,129208120270962),(140,106115422855313),(141,136901479940249),(143,1121499123834781831),(144,67077122220111),(153,1135039061318647926),(154,105563586428961),(155,626472924513724986909359767704),(158,15704440942),(162,1826931),(164,15705333875),(172,819754100241612915),(173,1139547609687761010),(175,5313171260464685465614),(177,1134942844185083936),(179,1135012669616644157),(180,999899733127471239),(181,9298276030114432434290),(183,66528171901007),(185,1121523863517569138),(187,126456051949678),(188,9335151511563211907253),(189,531455546046693398),(190,8188248167),(191,117655932395630),(193,7919788142),(196,995412080043081874),(199,76473745650166568704155762),(202,626465971271593633750669525106),(203,544992185599582233),(209,1080990368231718999),(215,139104933027954),(217,9335106449725260710060),(218,1117019163640135767),(219,60476361064462),(220,139104664330354),(221,126456052007022),(226,1139516821147631786),(227,1135035762783764636),(232,134704335839346),(233,113810192122001),(235,292766414593589277),(236,136905641074802),(238,102816350888050),(239,100617327632498),(241,1139543212648005808),(242,103908211359776),(243,9335174030109829611634),(244,8855256877590492594263),(245,15705161839),(247,138548666654744),(248,15436898419),(249,1139547610761887858),(251,13893034107),(252,842273746773524594),(253,1121511768218574962),(254,7718420567),(255,9187564043225643262066),(256,131956831371382),(258,101167351881842),(260,139104194404539),(261,124259646742642),(262,1040433780785995891),(263,69521204589647310141726870),(265,1121515066753458290),(266,626472924402940925382088851629),(267,616566985868110791848290877585),(269,589329282504743856253971128342),(272,124259378307186),(273,9298212981920081854582),(274,131955220938794),(275,69520097640877802478682227),(278,15436791927),(279,15772344527),(281,118207634555014),(285,12483256435),(287,67078129066049),(288,6863013045421294633075),(292,8633918484298045898866),(294,67078129066091),(298,118209782366265),(303,1121520564580032626),(304,69520097640877802478755955),(310,136351656599662),(314,103366643572850),(315,1080992561349132398),(316,1139547610090455154),(319,71032952232058840738758770),(320,846779546632380530),(322,1099002566443196530),(326,14899167350),(327,113810192179339),(330,8486344548204063932530),(332,842274297670320242),(339,544983388365709337),(340,9150454358654194024600),(346,1117024661197561888),(347,1139547609419292786),(348,1139547610761625714),(349,76169411027718040785748122),(351,508942495712018457),(352,9298239962826452434976),(353,869296994677686418),(355,1966191),(356,1121523864993980569),(357,76473708626048742719709299),(358,9298280536463375671411),(360,8523373161384681005170),(362,1139547610493157490),(363,1121511768487010418),(364,1099006964489412722),(365,9335174016363585175666),(372,100615851294873),(373,1085473624411078809),(376,26297235985448174767718406),(377,76171514199766513923522731),(380,113812004143243),(381,75264524642109967228846253),(384,1085434587788042295),(385,963884132261617799),(387,1139547609687883890),(388,1139547609419415666),(389,1035947225468428422),(390,1121520564311597170),(391,1035945570227609710),(392,131957099806838),(393,128650780237934),(394,2064507),(395,1035927978041565294),(396,1121513967241830514),(398,1035941176878776438),(401,9335174026812368273522),(403,1058472919582457970),(404,75263639108311990523805835),(405,5132066196407472415705090177024114),(407,102816216883354),(410,136353804116083),(412,999917327729508505),(414,126458199466099),(415,139104932995265),(421,1058472919582482546),(422,842273745968218226),(423,136354877857907),(424,74962440720620453369135219),(429,127008090284239),(430,9298280541962477576307),(431,9187564044872695849074),(432,1035941171979771982),(433,1071970524056518795),(434,122058072891537),(435,67102172214677747587432562),(437,138553901146214),(439,138550948356211),(441,1121502422638174368),(445,131955422773392),(446,117112015798416),(450,999883789739106439),(453,8191327264458348617875),(454,1035952171391279218),(456,12483215470),(459,453131393597983050157349142554),(460,15436529783),(466,118209782194321),(467,74961592165889465115672726),(469,105561304514670),(470,569519521387291314064309928051),(471,80274080784518),(472,968376736503914610),(473,9335174026808475754610),(474,85221950218374),(481,616567892562534070508934848722),(483,9335110950026084720754),(484,71939609680764216886608040),(489,1581110),(491,968391028141899890),(496,126456051982451),(497,118761685409906),(499,824258247879999602),(500,968375087236817043),(501,68727396483131),(502,15436013623),(505,1121515066619011186),(511,16913244316),(513,1523835),(514,1044962120431878259),(515,58830046748698),(516,463918595744325646),(517,119304998051895),(522,842273747041992818),(524,9335174021863425343602),(525,1139547610090717298),(526,1139547610493419634),(534,1121528813870252208),(535,8523395662338441085066),(537,8486470663288825004182),(540,128658297176175),(543,1121502422705283248),(548,842272097640358027),(551,75264524642103368145567896),(554,4612194984014522212400),(556,8670811987839701573747),(559,1058472919313989746),(561,131956832059503),(562,121510397894811),(563,1007731),(564,9298280537012527595635),(565,6899902032168378056819),(566,9187564045975429071030),(572,15704481907),(573,842273745229897842),(576,1135039060379123744),(581,8188248174),(588,1121524965713756271),(601,1499200),(603,9335043399330343157913),(613,9335174029561348718773),(619,851216067660742688),(620,129207449084018),(622,9335174026812032729202),(626,684613671397629984),(632,1121528813870252205),(640,118208238690451),(648,16644882551),(657,1892559),(718,7932942225992777425031),(720,129205167079563),(721,1035946124346056851),(722,9335106446426457194643),(724,999902483919929498),(730,999899733127487633),(733,113809789468811),(739,122056328028307),(741,76473745668169972097417368),(743,1121496924475957398),(753,1117010364996706320),(759,131407546204387),(771,8523364136589750059142),(773,8486340029205837258813),(780,126458199982199),(790,16107307057),(795,102266796204086),(820,8634098644228005576842),(834,76171514199766513923932342),(839,139100771664029),(840,129205234262155),(846,16108011631),(850,999901931882307729),(857,105561304514673),(861,8523395679932774555783),(863,136354878636151),(866,136351656632407),(867,136353804632183),(868,136354878374007),(871,118209782169742),(874,1121528813870399654),(889,106115288629401),(894,963875885588340800),(897,16644751479),(898,1121496924475826326),(909,1139516821147631770),(914,16643973175),(915,16644489335),(922,1053955572972093499),(930,15704998011),(932,122056327962763),(940,138554170097787),(943,16108044399),(945,1917039),(946,16912711773),(966,1053945129088532618),(979,1080992565912535083),(991,999899732926120074),(996,1139544860908855483),(999,9187564047073665196177),(1002,16175194339),(1010,58830449401898),(1011,105563317993505),(1021,1035928531555762310),(1029,869297544030929050),(1032,139104060383445),(1042,9335137998015013822650),(1046,563012083009732687),(1064,15772401871),(1068,9187564043226314096808),(1081,16175161566),(1083,116010826260627),(1084,15772475614),(1107,131402378166411),(1116,7896026202252887867535),(1120,128657021952147),(1123,16175128798),(1126,15503966415),(1131,12282159242),(1132,106114483200145),(1141,75264635322574957228515506),(1149,995410430440046736),(1152,76473561092630749182853276),(1156,1085473625619144864),(1166,1949911),(1167,136905372475549),(1170,118761685827734),(1184,1139516821147566234),(1186,1053968764628787306),(1200,1058452027854921882),(1203,127008090284167),(1209,9187519002281500024982),(1211,136903762043084),(1213,136903761952921),(1226,15772475607),(1234,1085495067303846033),(1240,9335137998015013798060),(1247,1044962122311327951),(1248,9335174029561080512725),(1262,106115489988765),(1271,999899733328871571),(1277,62126769504288),(1286,999899733328863374),(1291,8191327264457341853834),(1294,1053955574717079606),(1295,16107815023),(1296,1121528813870317752),(1304,12214722614),(1308,119311374639250),(1309,113810192146567),(1310,1925327),(1313,12550627462),(1314,71939757254711858492162186),(1323,4612194984015327404091),(1333,102816619585650),(1351,98416425255046),(1353,481928595200499729),(1356,118210050654355),(1360,1040455773166624934),(1363,1139544860371943580),(1365,134154512908402),(1378,76170960531689032124907546),(1379,131957100494959),(1381,562985691509096480),(1387,999899733731573907),(1390,7933045809333962743950),(1392,102816283992218),(1401,121510397894802),(1412,9799082127),(1415,1121530463204679852),(1418,1139543212648317098),(1421,1121523862846480534),(1423,9335151511563211866284),(1425,1121502421899878560),(1428,1139540462124204220),(1435,1121528814205984944),(1442,136901614297260),(1445,1121515618388508818),(1446,131957033476281),(1461,43435071717393),(1469,65592121861922765657014416),(1470,119311374590104),(1477,1974479),(1485,999899733328896147),(1488,999900284628238483),(1491,999899733328871577),(1493,16913244361),(1494,16175161559),(1502,1053955575388168256),(1518,6899906535768945041562),(1526,136903225057464),(1545,139101174472872),(1552,128655343706227),(1566,1826894),(1567,1826927),(1571,136905640812658),(1584,563012080190840864),(1591,950361788171845811),(1604,9335174029561348661427),(1608,103916131229862),(1616,1121528813870096557),(1624,15436726383),(1627,1121530463137374361),(1628,9187577548526832779416),(1633,139100906021032),(1636,1917051),(1640,1826902),(1644,1053968771004162154),(1649,1040432681274458250),(1652,999899733328797831),(1659,9187564034427402395801),(1669,118210453250190),(1675,1135039063197180016),(1676,16913350779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x33e20687030721 0x51406780c7012d 0x1c0c09e840d0e06 0x103c65840c7881a) (w 0x31e61f80c6819f 0x3562d681170435 0x35433682f51879 0x332406ac2a705de)) (q (w 0x35206cc09f0486 0x90c206865f013e 0x103c0f540d58c36 0x186c06c848b01aa) (w 0x51433a840d0cbe 0x1034063865f0d8a 0x3562b18120818f 0x2d2a063c0c70bf1))) (q (q (w 0x7ec1278b7d10ee 0x366063840d0426 0x311c18680f711d5 0x2dea079cb4502aa) (w 0x13c410b8a2117da 0xc6207bc0c7081a 0x8f40bd4105881a 0xe0455581e11462)) (q (w 0x311c2cf803d0146 0x33240694107818e 0x334406380d9009e 0xacc39a40d9828a) (w 0xfc08b862f0212 0x56c06283f11972 0x31c011840d035e 0x18bc6308670818b)))) (q (q (q (w 0x103408b810d05f6 0x67c59b411d8cee 0x18bc53580cd0506 0x3dc65082391596) (w 0x318431740cd818e 0x29ac07e8ae08247 0x334338812304e2 0x3640aa80c50cee)) (q (w 0x190406381450046 0x10340d7813681fb 0x3f430d4125818e 0x43207eccd10a7e) (w 0x19c4091882d0822 0x19dc08e866f019a 0x10342598651018a 0x336063802302aa))) (q (q (w 0x3341358125012d 0x51401180d901fa 0xbec50f40cd818e 0x36601180f3081a) (w 0x36407ec11703d5 0x27c08340d9818e 0x33440278bbd143a 0x51406680d9018e)) (q (w 0x9ac07b8a1e820f 0x8c06c810702aa 0x3360a280c7019a 0x56c072803f0721) (w 0x14ec0638023035e 0x366206865f0cda 0x19da072c1210ca1 0x194433680d901aa))))) (q (q (q (q (w 0x4140aa865f01ab 0x31c206802301b3 0x32e207bc0cd028a 0x103420180eb007e) (w 0x19dc01fc0c7188e 0x103430c848b0ac6 0x3dc06381450046 0x3540aa40eb819a)) (q (w 0x514063802301d6 0x32c4206865f019a 0x442066c40f019a 0x1f3c65081ff0742) (w 0xcdc176404b8096 0x21206acbab0416 0x8142ab8ce303b2 0x1146714085818e))) (q (q (w 0x372022c205010a 0x354022c0450472 0xd2c086862f0522 0x19dc259840d022e) (w 0x12c3388105018a 0x274011840f01e6 0x16b4063812f0fce 0x12cc52b862e810b)) (q (w 0x11243c640d58cee 0x11206eca6b01d2 0x18bc06a829107e2 0x19c4042866f01ba) (w 0x3cc06286770096 0x4bc2d684b3020a 0x1f9c20780c70046 0x4f2022c0cd013a)))) (q (q (q (w 0x186c29f80c7009e 0x103432f8145008a 0x6bc15985ca8097 0x25c042c0c7081a) (w 0x14fc025815504d6 0x8c04e80450c36 0x33432f80c7028a 0x362022cc3f081a)) (q (w 0x8c2078045081a 0x322025c0c7028a 0x5140118097007e 0x186c0228619018e) (w 0xfe206865f0096 0x158c062c0e50cd9 0x55413580850cee 0x514011804b007e))) (q (q (w 0x197c063809d081e 0x33c02280cd081a 0x7f432f403f808a 0x10340008102808b) (w 0x100c027807e8097 0x42203fc1451992 0x400e83231826 0xb5c2258132810b)) (q (w 0xac0af40cd82e6 0xab446c867113ba 0xae2078651123e 0x25840c282f30201) (w 0x18bc06f880b065e 0xac3b283eb0122 0x21433b80cd02aa 0xe041c1838705e2)))))) (q (q (q (q (q (w 0x27c04980a305ee 0x12c03f861b0ca2 0x31c01e81450046 0x103401f80010cbe) (w 0x31432f402b881e 0xae015840f081a 0xf6201801d0629 0xae206803f0056)) (q (w 0x12e0b9804f0931 0x103c20680fd05f5 0x12c0aa8a1f028a 0x31c20781450046) (w 0xaa011c02b007e 0xb82011c023019e 0x17e2015c2af031e 0x12c430f40238046))) (q (q (w 0x12e23c830e807f 0x13e31084ab0c39 0x1882007c00f0045 0x197a011c61f049a) (w 0x3c463407f8192 0x2460078872810b 0x16ba049c00f10f1 0xcd4189409f801e)) (q (w 0xfe01f861c8147 0xbb2062c23b0915 0x7c03b40c78a3e 0x32612783e880ef) (w 0x33604c897701fd 0x78a067c403062d 0x209458a89b1033e 0x3665b585e681ab)))) (q (q (q (w 0xf0a06ec3d906b9 0xfc24540e5801e 0x3ae25c81ba807f 0xb0a027c04f0915) (w 0x23613c841b011a 0xe6c1b182330795 0xd6c17f806105a2 0x1d12079c00f098e)) (q (w 0x197a07bc00f10a2 0xfb429f853901e6 0x3ce00780f7051a 0x21e40008637009d) (w 0x431b8023001e 0x18040718ac48047 0xa3c2808008809f 0x214420b808d009e))) (q (q (w 0x18641f086c900c2 0x233400780010c26 0xfa011c00f0046 0xfe0008637147a) (w 0x401f891d0c31 0x231c07980230982 0x8e00780f30046 0x8c23185390189)) (q (w 0x1aea01fc0930122 0x12d4057404f801e 0x1c201fc03f0cde 0x19459140618806) (w 0x2342f782b91826 0x3c43c8060815f 0x184011808080c3 0x1860078873001e))))) (q (q (q (q (w 0x2063a28ac70051 0x2bc213802b161d 0x3c2d7808d035e 0xac01180808057) (w 0x402015c03f00c2 0x8c015862f031a 0x1b2015c0610cde 0x231c21c833f0e4a)) (q (w 0xfb4111403f801e 0x184015803f118e 0x430d800f0046 0xae3b1848a8047) (w 0xfe007887907d9 0xfe01f806f0721 0x18613c8c6f0835 0x63403885230449))) (q (q (w 0x8c0a1862f0cde 0x8e01f87450ec6 0x1b201fc00f10e6 0xfb401f866f096a) (w 0x1be007812a807f 0x49a038c00f0259 0x3c0944081801e 0x2be00789ee811b)) (q (w 0x285a071c00f0f7d 0x3c2d440f3801e 0x28600780a081ef 0x2e8207ec00f15ad) (w 0x3c5cd4101801e 0x41600783508207 0xd9a083c00f085d 0x3c3a44111801e)))) (q (q (q (w 0x4860078ce8823b 0x2e9a091c00f0759 0x3c2da4125801e 0x4a600786a4824f) (w 0xe2a05bc00f016d 0x3c2e3412b801e 0x20e0078082825b 0x2832098c00f02d1)) (q (w 0x3c4b94133801e 0x4ee0078364826f 0x1ca09ec00f074d 0x3c1c24073801e) (w 0x51e0078338828b 0xfa007c00f0655 0x27a011c023010a 0x134046403f894e))) (q (q (w 0x546006865e829b 0x31e22880c70aad 0x4bc04088b90119 0x8c30d415d801a) (w 0x57e32080238002 0x5a6336840302f9 0xfcc16d416d87da 0x7c06641738766)) (q (w 0x25ec1fc8098819b 0x24c0b6417382e6 0x5ee09f80c082db 0x156a0beca45064d) (w 0xc42063c97b018e 0x61e0b685391842 0x18613c8c8900c1 0x62e0c3816d043e))))))) (q (q (q (q (q (q (w 0xc420c7c2d106b5 0x1d120ccc72502da 0x105a0ccc19902da 0x5b40cc818b0a46) (w 0xf8c0c480e4833b 0x1bf4205804901fe 0x6bc201862f0916 0x1d7c0c58417043e)) (q (w 0x61c0cc819d02da 0x7c07f40498046 0x39629f840b0cbe 0x1a0c3d387e50cad) (w 0x67402480e5047e 0x10440c384030c5e 0x1260b681990316 0x5b402487590621))) (q (q (w 0x124011848081cb 0x54429f80e48093 0x25dc22740498092 0x125407a8171018e) (w 0x10f4236885901f2 0x18ba063c44b097e 0xfc20180490602 0x396043800e8093)) (q (w 0x3744bb812b05d9 0x1b2431b83aa81bb 0x3d634e80230092 0x19d4336852f0401) (w 0x2cc0ef87fa81f3 0x3d40fb80f88257 0x3e6272867081eb 0x3d62918b8b01e9)))) (q (q (q (w 0x4d404e80a903a5 0x1a741c8416d825e 0x62611089c0830f 0x3c185832900ad) (w 0x16c20d8189010e 0x28e457980fe80af 0x6260c48418810f 0x62e0c385350cd9)) (q (w 0x188463080610c4d 0x12401186150c26 0x28f420b818b01ea 0xf74073814a80c3) (w 0x3c2dd88a700ae 0x27c1c680bd0012 0x3d402d80230312 0x37c0b38396801f))) (q (q (w 0x57c20180bd0d9e 0x3c317800900be 0x16c51e818b082e 0x8b401180f500c2) (w 0x18402d812b030e 0x2e2c29180f50316 0x40c1478008801f 0x186c097807902da)) (q (w 0x3e00780230092 0x35a02bc0df072d 0x287c02385e500a2 0x75c30440518ca2) (w 0x164177805080b7 0x2f402d8073074a 0x12430d800f0c5e 0x19c40118641037e))))) (q (q (q (q (w 0x3c50f823b02fe 0x334264809e80a3 0x19d4297818680bf 0x17c0b140618cda) (w 0x6fc028800f0c5e 0x18401186410ce2 0x19c401186b280bf 0x17c32f40798806)) (q (w 0x17e33680790a76 0x63411283a500b5 0x19c40df89950cde 0x24c3a2831080b7) (w 0x190402f805b0e06 0x12430d862f0046 0x135c084405b801e 0x19dc31780230c82))) (q (q (w 0x18bc028809318c2 0x190433881bf00be 0x902028c05b0046 0x2dc02c81230036) (w 0x16e19e800f017a 0x55c0db81bf0c81 0x134019800901fa 0x4bc01181250266)) (q (w 0x3c50f80490c36 0x474004403380a2 0x27203cc12700bf 0x48403c80230066) (w 0x124028861b025e 0x5422f806c8067 0x14c4004820d02ca 0x40c17480e70266)))) (q (q (q (w 0x4d43f38675095a 0x4bc00780230ca2 0x124028861b02a2 0xce338803300c2) (w 0x49409981010769 0x4ec04e406184b6 0x1b6097812100c2 0x4cc088810704c1)) (q (w 0xba4073825b0152 0x1b409a87e70206 0x12430d812f0046 0x214019c0510066) (w 0x33dc107823480a3 0xc72036c25b07ba 0xeaa03cc023001e 0xcc01180d506de))) (q (q (w 0x3c658834f03e2 0x35461083aa81ab 0x3c658834f0046 0x17a06ac033010a) (w 0x35e09787e70242 0x182062ccb10189 0x12ec06740618272 0x33e024800f0c2e)) (q (w 0x43a024c0490c35 0x13c4650837d11f6 0x1c458d802d02aa 0x39c225813702c2) (w 0x2f400482270482 0x3c0398033002e 0x197c29b816881cf 0xcc030808501ce)))))) (q (q (q (q (q (w 0x122a030c04901aa 0x1841068cb100b6 0x16e201800f0092 0x1b3a030c00f0189) (w 0x18c4305826100ae 0x14d405e80b70c86 0x3c0118061067a 0x15e067805b0806)) (q (w 0x32c402b800d061d 0x1460288403001e 0x214201851100f1 0x2a4c33740578066) (w 0x17a02dc6510bca 0x106a02fc0d90262 0x82c20c4061810e 0x6bc04f89010faa))) (q (q (w 0xd7c007802303ce 0xcc02b80510122 0x3c01040238092 0x5c02d40218806) (w 0x18bc0af80330122 0x17c3294017801e 0x197c66c853b031a 0x57c0198091002e)) (q (w 0x3c039862f0042 0x5e01980850092 0x5c011800f038d 0x824007c0330122) (w 0x860f6800e802f 0x3a011c0fb001d 0xa840074033852e 0x14614f800e8093)))) (q (q (q (w 0x3a02bc193001d 0x9f4007405b81e2 0x1ce074800e80bf 0x3a03cc0ef001d) (w 0xa240074087850e 0x316535800e816f 0x3a067c29d001d 0x7d400740d583ba)) (q (w 0x39e0c8800e81b3 0x3a074c2a5001d 0x26c00740ef8546 0x3c60fc800e8137) (w 0x3a07ac909001d 0x258400740fb9182 0x406521800e81fb 0x3a081c25f001d))) (q (q (w 0x3dc00741079282 0x286050800e81ef 0x3a084c80b001d 0x2f74007410f9532) (w 0x476142800e8223 0x3a090c299001d 0x714007412785ae 0x4c616c800e8257)) (q (w 0x3a08cc119001d 0x4a400741578b46 0x57e15d800e8253 0x3a0b1c78d001d) (w 0x105400741678492 0x5b62d0800e82d3 0x3a0c3c7c9001d 0x169400741898b3a))))) (q (q (q (q (w 0x636347800e8317 0x3a0c8c459001d 0x20c00741938d22 0x666661800e8107) (w 0x3a018c031001d 0x32c007419d869a 0x67e235800e8197 0x3a0d2c47b001d)) (q (w 0xa5400740198032 0x6a638d800e834f 0x3a086c10d001d 0x7400741ab8606) (w 0x6b61d8800e803b 0x3a0d8c373001d 0x6cc00741b7878e 0x6f617c800e8367))) (q (q (w 0x3a08fc11f001d 0xa04007403b8076 0x70613a800e837f 0x272007c0ad001d) (w 0x3b431e40ad81ae 0x3b60c0845c81af 0x146077805102a9 0x5e2017c3e1005d)) (q (w 0x3be0a981b30422 0xf220bcc033087d 0x131c55089bf02ea 0x9640b0803082eb) (w 0x3e607c86748303 0xb2405884311249 0x12426540b187ba 0x6ce0f583128093)))) (q (q (q (w 0x5420e1c229016d 0xcc16f41c583fa 0x7261d7808c838f 0x119c24585390c35) (w 0x73e18280588397 0x1c2053c3e1014d 0x2409f80550182 0x2a3c03840c18392)) (q (w 0x5ec04641c980c6 0x66a0bdc05500e2 0x58c0cf815902a6 0x2405a807082a7) (w 0x58a0cdc19100c6 0x2c408d419f8392 0x2c4088814a8163 0x181c0048055006a))) (q (q (w 0x14dc32f81810d9e 0x8e44fd84b280ab 0x36433880b30462 0x259c32f405580aa) (w 0x38c00a8405169a 0xc002816519c6 0x60c29b81cb00aa 0x1560c185350cda)) (q (w 0x235c00481cf0cbd 0x122c29a866d0a6e 0x15402d807908ce 0xb1c0e282c70396) (w 0x4a403180a080ab 0x14b433a40a1800e 0xb1c23380550916 0x2bc09280ac80ab)))))))) (q (q (q (q (q (q (q (w 0x31c34240ad825e 0x6440a48317015f 0x31e23380550012 0x10b4219809101f5) (w 0x1c4031806900d6 0x11400380b5021e 0x22022c055018e 0x11413640698322)) (q (w 0x1ae0488054808b 0x114002800302a6 0x31e05e8122808b 0x62c06380850095) (w 0x164187404b810a 0x12c05c8071002a 0x12e23c818b010a 0x2c6c02881c308d1))) (q (q (w 0x1b5422580350296 0x2458481810162 0x2f404086cf0246 0x112c4d2815480a3) (w 0x32406e80630b9e 0x14400380d902ae 0x14636780bd00aa 0x144328816f0ce9)) (q (w 0x114035804b0292 0x12fc03d405180aa 0x11e40a4830f00f7 0x154022806b0096) (w 0x1ac02880a300a2 0x35c11c800a80a3 0x28c0a4807b0062 0x13400a801300b2)))) (q (q (q (w 0x1405c814500e2 0x114035804b00a2 0x2eb402a400b80aa 0x2c5c580548027) (w 0x5603c81ce8017 0x4e233801302fd 0x10a00ac0bb0029 0x1542338031815e)) (q (w 0x119c18b80130292 0x11604280548027 0x47c24b8b290429 0x162456e813c8097) (w 0x62401381050596 0x6c11b802100be 0x1e402d800900b2 0x7340a54021817a))) (q (q (w 0x8408f806d0096 0xbf40c4807300aa 0x8dc02f802700de 0x16c00480590036) (w 0x251200dc0bd00f2 0x1d942458361080e 0x119c03980df0036 0x11403580130016)) (q (w 0x6e2338045061e 0xc5a010c1010015 0x2c2338021002a 0x8405f80088043) (w 0x6c005807900b6 0x4c0d580088043 0x16c03c801b0042 0xaa005c03f0016))))) (q (q (q (q (w 0x14dc035801388f2 0x22005c00b02a2 0x17409a87e7025a 0x6f4040808d0022) (w 0x50c0874011825e 0x6e00080690336 0xcc0aa80410369 0x68c000814301ee)) (q (w 0x24c048800b0cbe 0x1a407e80a10036 0x6a200dc00b0002 0x8600080ef02b2) (w 0x9e0ed817902a9 0x2c240464033859a 0x39c019403f8286 0xcc08480268067))) (q (q (w 0xfc0cf8043059a 0x7ac23c80010042 0x4018800b0036 0x6c0f584790292) (w 0x11e400083170016 0x86005801b03d6 0x43c038814300c5 0x2c0108007016a)) (q (w 0x6c23c81eb02fe 0x54c049802e800f 0x14001800b0002 0x1e0808003800e) (w 0x2c0008015014d 0xe003800308ce 0x3d40aa86f3038d 0x32c40fe400785d6)))) (q (q (q (w 0x5404981b2802b 0xe001865f0a6e 0x5d40bb4015845e 0x5433784b50292) (w 0x2e001800b0002 0x14dc0098a3d0005 0x28ea001c00b0cbe 0x8e4160400b8282)) (q (w 0x46402081548027 0x119405b40158362 0x161c011812708e6 0xadc07f819904d6) (w 0x6e26e81af0612 0x42a010c9fb0ce1 0x8e0d780e11972 0x9e04f87d50219))) (q (q (w 0x5ec0ae800502cd 0xc04e87e700e6 0x2d1446b81a6800b 0x3140b681b70126) (w 0x287c04b402f8006 0x265406683990063 0x6341fe40338006 0x11d45be881103e6)) (q (w 0x27c26e801b0bde 0xafc30d401b8646 0x114c13f403f8bf2 0x15c033815505ce) (w 0x5f408b81030986 0xee26181170076 0x6c01d86190061 0x8200dc0030066)))))) (q (q (q (q (q (w 0xc606d8641001a 0x24c0da40338036 0x6e019865f0036 0x1904338800d007d) (w 0x53c0f28b1e8067 0x124011823904d6 0x140018641035e 0x8fa011c01b0066)) (q (w 0xee30d8d190a7e 0xec50f8d1703d1 0x197c320801b0046 0xc601880238066) (w 0x1b1c00289fb04ed 0x6c01180db0062 0x6ea002c641143e 0x24400dc1eb1992))) (q (q (w 0x82002c005010a 0x8e00180c504aa 0x14320802f01f1 0x19a40b88194805f) (w 0x58c078823100f2 0x1406281ad017a 0x5840cc40318006 0x8411c8121037e)) (q (w 0xbc018810d082e 0x8600180050c82 0x67411880730025 0x140108003018a) (w 0x28e42ac40138c82 0x5542158c4703f6 0x4345a281810242 0x122c09d85e2805f)))) (q (q (q (w 0x27c21a8c9102be 0x6140d08b6b005e 0x5b40b48cc9082e 0x2cc06588d700b6) (w 0x8c08680130172 0x12ec06286410042 0x4e00180050106 0x4c04e80730159)) (q (w 0x105c0864013800a 0x1404880850062 0x153c07940218006 0x19a400c811d02d6) (w 0x3c411880790012 0x3140d680bd02c6 0x8404880270006 0x1600180050026))) (q (q (w 0x148c0024013947a 0x19c41cc823e8043 0x2e2c1a380831992 0x1401086410006) (w 0x65c02940058026 0x19b2009c36b03de 0x7c183402181d6 0x33418a40238006)) (q (w 0xf4001809f098a 0x222013ccc9000a 0x2417e811303a2 0xaa417681070256) (w 0x94247846f0372 0x7042c58193030e 0x1400b80cf09b2 0x9601383150006))))) (q (q (q (q (w 0x9400e80130cbd 0x332401380050126 0x129c04980c30027 0x3a012c005013e) (w 0x33c01140278286 0x1152011c09f098e 0x194401380470c5a 0x19bc33880230cee)) (q (w 0x1fc04f84c7010a 0x14012866f096a 0x401040238026 0x8601180050026) (w 0x4c01087250055 0x14000861b004a 0x66424882b8800b 0xc1f982b705b6))) (q (q (w 0xc7c0764013800a 0x1400181728043 0xf7407280768047 0x9e420d80d500c2) (w 0x105c012c0050006 0xae0498cc8804f 0x109c1a0897b0839 0x56c07480610572)) (q (w 0x4c4263815500ee 0x6bc04f8049196e 0x202017c003000a 0x2ac1ee804f0202) (w 0xec32f4031800a 0xbc32080310067 0x25404340318126 0xdc0168035068a)))) (q (q (q (w 0x404176816700e2 0xf74027813707ae 0xbc00280030156 0x4fc320837b0066) (w 0x14018813907fe 0xb62918093005e 0xbe05281010181 0xeaa016c02d0ce1)) (q (w 0x1c9c08a40318d8e 0xc05583d7031e 0xc4016802b000a 0xb4049875f0056) (w 0x28ec080402b810a 0x1d2008c12f0022 0xb5401081a3027e 0x2a9c0cc826900ca))) (q (q (w 0x197c04c833b0686 0x4c066897b07be 0xac0028a3d0046 0xac0138003035e) (w 0x1409f800e8027 0x4c15a8640801f 0x860de80088027 0x4c34e83150375)) (q (w 0x3401740138056 0x14009812f0136 0x1024039814c801b 0x19b409a8651008e) (w 0x4bc0a88011001a 0x3601580050026 0xac00d40118122 0x360068b8b0022))))))) (q (q (q (q (w 0x1afc20b81b7012d 0x4cc068808b021a 0x5540d2801902ca 0x16c03c82570012) (w 0x8c438283e70976 0x2a404180f1033a 0x14001800d018a 0x1425b82de8013)) (q (w 0x50400f8009019e 0x2400e80050006 0x2e2c012808e8007 0x105c66484a70002) (w 0x5c0018a3d0a46 0x287c04b80038012 0x4600a8008801b 0x3c00886c7012d))) (q (q (w 0x287c00281410002 0xa2007c0090006 0xe450f83d300fa 0x3c0a3805b00c6) (w 0x4600280091a16 0xe400886c90019 0x51c685805b00c6 0x3c0048001000a)) (q (w 0x287c68c80d2801f 0x4007865f0006 0x186400640038012 0x400780030126) (w 0x50400340018012 0x60008009000a 0x504005809b0041 0x480050002)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h48 h79 h87 h95 h109 h112 h123 h125 h128 h143
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u23 := (R (R (R Z4025 u48 48) u87 87) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1285 u81 81),(R (R Z2379 u109 109) u112 112),Z3944⟩,⟨(R u65 Z441 65),(R Z1494 u95 95),(R Z2752 u125 125),Z4157⟩,⟨Z707,Z1790,Z2958,Z707⟩,⟨(R u82 Z1012 82),Z2064,Z3221,(R u82 Z1012 82)⟩⟩,⟨⟨Z175,(R Z1363 u155 155),(R Z2616 u179 179),Z4046⟩,⟨(R u79 Z539 79),Z1533,(R Z2802 u114 114),(R u79 Z539 79)⟩,⟨(R u79 Z768 79),Z1852,Z3004,(R u79 Z768 79)⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),(R u63 Z3242 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z249,Z1402,(R Z2645 u123 123),(R (R Z4070 u48 48) u112 112)⟩,⟨Z562,(R u63 (R u23 Z1562 23) 63),(R u127 Z2840 127),Z562⟩,⟨(R u79 Z809 79),(R u98 Z1948 98),Z3071,(R u79 Z809 79)⟩,⟨(R u23 Z1192 23),Z2209,Z3328,(R u23 Z1192 23)⟩⟩,⟨⟨(R u79 Z344 79),Z1436,(R Z2699 u114 114),Z4118⟩,⟨Z624,(R (R Z1656 u95 95) u128 128),(R Z2906 u128 128),Z624⟩,⟨Z952,Z2009,(R u63 Z3126 63),Z952⟩,⟨Z1235,Z2269,Z3903,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1303 18),(R u63 Z2399 63),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u65 Z449 65),(R Z1498 u125 125),Z2781,Z4161⟩,⟨Z719,(R Z1795 u97 97),(R Z2962 u123 123),Z719⟩,⟨(R u23 Z1027 23),Z2093,(R (R Z3226 u125 125) u128 128),(R u23 Z1027 23)⟩⟩,⟨⟨(R Z191 u66 66),Z1369,Z2623,Z4050⟩,⟨(R u79 Z544 79),Z1538,(R u63 Z2808 63),(R u79 Z544 79)⟩,⟨(R (R u79 Z774 79) u95 95),Z1882,(R Z3016 u114 114),(R (R u79 Z774 79) u95 95)⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),(R u63 Z3246 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z281,Z1413,Z2653,Z4076⟩,⟨Z594,Z1606,(R Z2855 u87 87),Z594⟩,⟨Z820,(R Z1979 u167 167),(R Z3096 u188 188),Z820⟩,⟨Z1222,(R Z2221 u123 123),Z3561,Z1222⟩⟩,⟨⟨Z387,Z1440,(R Z2724 u181 181),Z4122⟩,⟨(R u79 Z647 79),(R u98 Z1736 98),(R Z2911 u128 128),(R u79 Z647 79)⟩,⟨(R (R Z966 u81 81) u87 87),Z2021,(R u63 (R u45 Z3136 45) 63),(R (R Z966 u81 81) u87 87)⟩,⟨Z1251,(R (R u45 Z2297 45) u173 173),Z3913,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1323 82),Z2488,Z3960⟩,⟨Z460,Z1504,Z2788,Z4165⟩,⟨Z723,(R u98 Z1827 98),(R Z2989 u50 50),Z723⟩,⟨Z1057,(R (R Z2112 u97 97) u109 109),(R u63 Z3233 63),Z1057⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1390 u95 95) u123 123),Z2630,Z4059⟩,⟨Z548,Z1542,(R u63 Z2817 63),Z548⟩,⟨Z788,Z1905,(R u63 Z3024 63),Z788⟩,⟨Z1126,(R Z2193 u171 171),(R u63 Z3265 63),Z1126⟩⟩,⟨⟨(R u23 Z310 23),Z1425,Z2681,(R (R Z4105 u48 48) u112 112)⟩,⟨Z610,(R Z1631 u160 160),(R Z2884 u184 184),Z610⟩,⟨(R u82 Z907 82),Z1985,Z3117,(R u82 Z907 82)⟩,⟨Z1226,Z2232,Z3641,Z1226⟩⟩,⟨⟨Z403,Z1447,Z2732,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u79 Z658 79),Z1751,Z2922,(R u79 Z658 79)⟩,⟨(R u82 Z998 82),Z2044,(R u63 (R u45 Z3140 45) 63),(R u82 Z998 82)⟩,⟨Z1265,Z2329,Z3917,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1331 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4039⟩,⟨(R Z509 u66 66),Z1528,Z2795,(R Z509 u66 66)⟩,⟨(R u79 Z755 79),(R u98 Z1837 98),Z2995,(R u79 Z755 79)⟩,⟨(R (R Z1071 u81 81) u87 87),(R u34 Z2125 34),(R u63 Z3237 63),(R (R Z1071 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z237 65),Z1394,Z2639,Z4063⟩,⟨(R u79 Z555 79),Z1551,(R u63 (R u23 Z2824 23) 63),(R u79 Z555 79)⟩,⟨(R u79 Z804 79),(R u98 Z1937 98),(R u63 Z3031 63),(R u79 Z804 79)⟩,⟨(R (R u23 Z1155 23) u151 151),Z2200,(R u63 Z3271 63),(R (R u23 Z1155 23) u151 151)⟩⟩,⟨⟨(R u79 Z331 79),Z1429,Z2692,Z4111⟩,⟨Z614,Z1649,Z2892,Z614⟩,⟨(R u23 Z922 23),Z2003,(R Z3121 u123 123),(R u23 Z922 23)⟩,⟨(R Z1230 u87 87),Z2257,Z3849,(R Z1230 u87 87)⟩⟩,⟨⟨(R Z429 u137 137),(R Z1473 u157 157),(R Z2747 u125 125),Z4153⟩,⟨Z700,Z1777,(R Z2938 u185 185),Z700⟩,⟨(R u82 Z1008 82),(R Z2059 u112 112),(R Z3200 u190 190),(R u82 Z1008 82)⟩,⟨Z1277,Z2375,(R (R Z3931 u48 48) u112 112),Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1286 u81 81),Z2382,Z3945⟩,⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),Z2753,Z4158⟩,⟨Z713,Z1791,(R (R Z2959 u123 123) u125 125),Z713⟩,⟨Z1021,(R u45 Z2065 45),Z3222,Z1021⟩⟩,⟨⟨Z186,(R Z1364 u155 155),(R Z2619 u179 179),Z4047⟩,⟨Z541,Z1534,(R Z2804 u114 114),Z541⟩,⟨(R (R u79 Z771 79) u95 95),(R u45 Z1854 45),Z3007,(R (R u79 Z771 79) u95 95)⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),(R u63 Z3243 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z261,Z1404,(R Z2646 u123 123),Z4073⟩,⟨Z565,(R u63 Z1566 63),(R u127 Z2843 127),Z565⟩,⟨(R u79 Z811 79),(R u98 Z1949 98),(R Z3092 u188 188),(R u79 Z811 79)⟩,⟨Z1197,(R Z2217 u123 123),Z3488,Z1197⟩⟩,⟨⟨(R Z349 u87 87),Z1437,Z2700,Z4119⟩,⟨(R u45 Z628 45),(R (R Z1657 u95 95) u128 128),(R Z2907 u128 128),(R u45 Z628 45)⟩,⟨Z953,Z2010,(R u63 (R u45 Z3127 45) 63),Z953⟩,⟨Z1239,(R Z2270 u112 112),Z3907,Z1239⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),(R u127 Z2425 127),Z3955⟩,⟨(R u65 Z450 65),(R (R Z1499 u95 95) u125 125),Z2782,Z4162⟩,⟨Z720,(R Z1796 u97 97),(R (R Z2964 u123 123) u125 125),Z720⟩,⟨(R u23 Z1037 23),Z2094,(R (R Z3227 u125 125) u128 128),(R u23 Z1037 23)⟩⟩,⟨⟨(R Z193 u66 66),Z1370,Z2624,Z4053⟩,⟨(R u79 Z545 79),Z1539,(R u63 Z2811 63),(R u79 Z545 79)⟩,⟨(R (R u79 Z775 79) u95 95),Z1894,(R Z3017 u114 114),(R (R u79 Z775 79) u95 95)⟩,⟨(R u82 Z1119 82),(R u98 Z2163 98),(R (R u63 Z3247 63) u191 191),(R u82 Z1119 82)⟩⟩,⟨⟨Z287,Z1421,Z2678,Z4077⟩,⟨Z597,(R Z1628 u160 160),Z2859,Z597⟩,⟨(R Z829 u112 112),(R Z1982 u167 167),Z3111,(R Z829 u112 112)⟩,⟨Z1223,(R Z2222 u123 123),Z3613,Z1223⟩⟩,⟨⟨Z388,Z1441,(R Z2726 u181 181),Z4123⟩,⟨Z650,(R u98 Z1739 98),Z2912,Z650⟩,⟨(R (R Z969 u81 81) u87 87),Z2040,(R u63 Z3137 63),(R (R Z969 u81 81) u87 87)⟩,⟨(R Z1259 u17 17),(R (R u45 Z2299 45) u173 173),Z3914,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1325 82),Z2499,Z4034⟩,⟨Z471,Z1510,Z2789,Z4166⟩,⟨(R u79 Z751 79),(R u98 Z1828 98),(R Z2990 u50 50),(R u79 Z751 79)⟩,⟨Z1058,(R Z2114 u97 97),(R u63 Z3234 63),Z1058⟩⟩,⟨⟨(R u65 Z231 65),(R Z1391 u123 123),Z2632,Z4060⟩,⟨(R u79 Z550 79),Z1546,(R u63 Z2820 63),(R u79 Z550 79)⟩,⟨Z789,(R u34 Z1917 34),(R u63 Z3025 63),Z789⟩,⟨(R (R u23 Z1151 23) u151 151),(R Z2195 u171 171),(R u63 Z3266 63),(R (R u23 Z1151 23) u151 151)⟩⟩,⟨⟨(R u23 Z319 23),Z1426,Z2682,Z4108⟩,⟨Z611,Z1643,Z2886,Z611⟩,⟨(R u82 Z910 82),Z1989,(R (R Z3118 u123 123) u128 128),(R u82 Z910 82)⟩,⟨Z1227,Z2233,Z3756,Z1227⟩⟩,⟨⟨Z404,(R Z1469 u157 157),Z2733,(R (R Z4138 u48 48) u112 112)⟩,⟨(R Z669 u109 109),Z1752,(R Z2933 u185 185),(R Z669 u109 109)⟩,⟨(R u82 Z999 82),Z2053,Z3177,(R u82 Z999 82)⟩,⟨Z1268,(R u45 Z2339 45),Z3923,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1332 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z510 u66 66),Z1529,Z2799,(R Z510 u66 66)⟩,⟨(R u79 Z757 79),(R u98 Z1838 98),Z2997,(R u79 Z757 79)⟩,⟨(R (R Z1072 u81 81) u87 87),(R u98 Z2145 98),(R u63 Z3239 63),(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z238 65),Z1397,(R Z2641 u123 123),Z4064⟩,⟨(R u79 Z556 79),Z1552,(R u63 (R u23 Z2826 23) 63),(R u79 Z556 79)⟩,⟨(R u79 Z805 79),(R u98 Z1942 98),(R u63 Z3035 63),(R u79 Z805 79)⟩,⟨Z1182,Z2201,(R u63 Z3273 63),Z1182⟩⟩,⟨⟨Z333,Z1430,Z2693,Z4112⟩,⟨Z616,(R Z1653 u95 95),Z2895,Z616⟩,⟨(R u23 Z934 23),Z2006,(R (R Z3122 u123 123) u128 128),(R u23 Z934 23)⟩,⟨(R Z1231 u87 87),Z2258,Z3866,(R Z1231 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),Z1478,(R Z2748 u125 125),Z4154⟩,⟨Z701,Z1780,Z2946,Z701⟩,⟨(R u82 Z1009 82),(R Z2061 u112 112),(R Z3201 u190 190),(R u82 Z1009 82)⟩,⟨Z1280,(R (R Z2376 u109 109) u112 112),Z3936,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1288,(R u63 (R u45 Z2394 45) 63),Z3946⟩,⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),Z2755,Z4159⟩,⟨Z714,Z1792,(R (R Z2960 u123 123) u125 125),Z714⟩,⟨Z1023,(R u45 Z2076 45),(R (R Z3224 u125 125) u128 128),Z1023⟩⟩,⟨⟨(R Z189 u66 66),(R Z1366 u155 155),(R Z2620 u179 179),Z4048⟩,⟨Z542,Z1535,(R Z2805 u114 114),Z542⟩,⟨(R u79 Z772 79),(R u45 Z1866 45),(R Z3013 u114 114),(R u79 Z772 79)⟩,⟨(R u82 Z1113 82),(R u98 Z2158 98),(R u63 Z3244 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z275,Z1406,Z2647,Z4074⟩,⟨Z579,(R u63 (R u23 Z1568 23) 63),(R u127 Z2846 127),Z579⟩,⟨Z815,Z1955,(R Z3093 u188 188),Z815⟩,⟨Z1200,(R Z2219 u123 123),Z3495,Z1200⟩⟩,⟨⟨(R Z378 u136 136),Z1438,(R Z2721 u181 181),Z4120⟩,⟨(R u79 Z645 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2909 u128 128),(R u79 Z645 79)⟩,⟨Z963,Z2011,(R u63 Z3128 63),Z963⟩,⟨Z1247,(R Z2271 u112 112),(R (R Z3909 u48 48) u112 112),Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1319 82),(R u127 (R u79 Z2427 79) 127),Z3957⟩,⟨(R u65 Z452 65),Z1500,Z2783,Z4163⟩,⟨Z721,(R Z1824 u164 164),Z2965,Z721⟩,⟨(R u23 Z1038 23),Z2106,(R Z3229 u128 128),(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z221 65),Z1381,Z2626,Z4054⟩,⟨Z546,Z1540,(R u63 Z2814 63),Z546⟩,⟨(R (R u79 Z776 79) u95 95),(R (R Z1900 u97 97) u109 109),(R u63 Z3019 63),(R (R u79 Z776 79) u95 95)⟩,⟨(R u82 Z1120 82),Z2170,(R u127 Z3260 127),(R u82 Z1120 82)⟩⟩,⟨⟨Z300,Z1423,Z2679,Z4078⟩,⟨Z598,(R Z1629 u160 160),(R Z2881 u184 184),Z598⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1983 u167 167),Z3112,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1224,Z2223,Z3632,Z1224⟩⟩,⟨⟨Z400,Z1444,Z2727,(R (R Z4135 u48 48) u112 112)⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2914,Z652⟩,⟨Z970,Z2041,(R u63 (R u45 Z3138 45) 63),Z970⟩,⟨Z1262,(R (R u45 Z2300 45) u173 173),Z3915,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1328 82),Z2525,Z4035⟩,⟨Z472,Z1516,Z2793,Z4167⟩,⟨(R u79 Z752 79),(R u98 Z1829 98),Z2992,(R u79 Z752 79)⟩,⟨Z1069,(R (R Z2115 u97 97) u109 109),(R u63 Z3235 63),Z1069⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1392 u95 95) u123 123),Z2633,Z4061⟩,⟨(R u79 Z551 79),Z1547,(R u63 (R u23 Z2821 23) 63),(R u79 Z551 79)⟩,⟨Z791,(R u98 Z1932 98),(R u63 Z3029 63),Z791⟩,⟨(R (R u23 Z1153 23) u151 151),Z2197,(R u63 Z3268 63),(R (R u23 Z1153 23) u151 151)⟩⟩,⟨⟨(R u79 Z328 79),Z1427,Z2690,Z4109⟩,⟨Z612,Z1644,Z2888,Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1991,(R (R Z3119 u123 123) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1228,Z2252,Z3817,Z1228⟩⟩,⟨⟨Z405,(R Z1470 u157 157),Z2739,(R (R Z4139 u48 48) u112 112)⟩,⟨(R Z694 u142 142),Z1763,(R Z2934 u185 185),(R Z694 u142 142)⟩,⟨(R u82 Z1000 82),Z2056,(R Z3198 u190 190),(R u82 Z1000 82)⟩,⟨Z1273,Z2348,Z3924,Z1273⟩⟩⟩,⟨⟨⟨Z139,Z1337,Z2594,Z4044⟩,⟨Z512,Z1530,(R Z2800 u114 114),Z512⟩,⟨(R u79 Z763 79),(R u98 Z1839 98),Z2998,(R u79 Z763 79)⟩,⟨Z1076,(R u98 Z2148 98),(R u63 Z3240 63),Z1076⟩⟩,⟨⟨(R u65 Z239 65),Z1400,(R Z2642 u123 123),Z4067⟩,⟨(R u79 Z557 79),(R u63 Z1557 63),(R u127 Z2834 127),(R u79 Z557 79)⟩,⟨(R u79 Z806 79),(R u98 Z1943 98),(R u63 Z3036 63),(R u79 Z806 79)⟩,⟨(R u23 Z1190 23),Z2203,Z3317,(R u23 Z1190 23)⟩⟩,⟨⟨(R u79 Z335 79),Z1432,(R Z2696 u114 114),Z4113⟩,⟨Z617,(R (R Z1654 u95 95) u128 128),Z2897,Z617⟩,⟨(R u23 Z935 23),Z2007,(R Z3123 u128 128),(R u23 Z935 23)⟩,⟨(R Z1232 u87 87),Z2259,Z3901,(R Z1232 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),Z1479,(R Z2750 u125 125),Z4155⟩,⟨Z703,Z1781,Z2947,Z703⟩,⟨(R u82 Z1010 82),(R Z2062 u112 112),(R Z3202 u190 190),(R u82 Z1010 82)⟩,⟨(R Z1282 u81 81),(R (R Z2377 u109 109) u112 112),Z3938,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),(R u63 (R u45 Z2396 45) 63),Z3950⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),(R Z2779 u50 50),Z4160⟩,⟨Z718,(R Z1794 u97 97),(R (R Z2961 u123 123) u125 125),Z718⟩,⟨(R u23 Z1025 23),(R u45 Z2077 45),(R (R Z3225 u125 125) u128 128),(R u23 Z1025 23)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1367 u155 155),Z2621,Z4049⟩,⟨(R u79 Z543 79),Z1536,Z2806,(R u79 Z543 79)⟩,⟨(R (R u79 Z773 79) u95 95),(R u45 Z1867 45),(R Z3015 u114 114),(R (R u79 Z773 79) u95 95)⟩,⟨(R u82 Z1114 82),(R u98 Z2160 98),(R u63 Z3245 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z276,Z1411,Z2652,Z4075⟩,⟨Z584,(R u63 (R u23 Z1571 23) 63),(R u127 Z2849 127),Z584⟩,⟨Z817,Z1958,(R Z3094 u188 188),Z817⟩,⟨Z1202,(R Z2220 u123 123),Z3496,Z1202⟩⟩,⟨⟨Z385,Z1439,(R Z2722 u181 181),Z4121⟩,⟨(R u79 Z646 79),(R u98 Z1735 98),(R Z2910 u128 128),(R u79 Z646 79)⟩,⟨(R (R Z964 u81 81) u87 87),Z2017,(R u63 Z3135 63),(R (R Z964 u81 81) u87 87)⟩,⟨Z1248,(R Z2275 u112 112),Z3912,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1322 82),(R u127 (R u79 Z2428 79) 127),Z3959⟩,⟨Z455,Z1503,Z2787,Z4164⟩,⟨Z722,(R u98 Z1826 98),Z2966,Z722⟩,⟨(R u23 Z1039 23),(R (R Z2111 u97 97) u109 109),(R u63 Z3232 63),(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1389 u95 95) u123 123),Z2627,(R (R Z4056 u48 48) u112 112)⟩,⟨Z547,Z1541,(R u63 (R u23 Z2815 23) 63),Z547⟩,⟨Z777,(R (R Z1903 u97 97) u109 109),(R u63 Z3023 63),Z777⟩,⟨(R u82 Z1121 82),(R Z2191 u171 171),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 Z306 23),Z1424,Z2680,Z4103⟩,⟨Z599,(R Z1630 u160 160),(R Z2883 u184 184),Z599⟩,⟨(R u82 Z906 82),(R Z1984 u167 167),Z3113,(R u82 Z906 82)⟩,⟨Z1225,Z2227,Z3639,Z1225⟩⟩,⟨⟨Z402,Z1446,Z2730,(R (R Z4136 u48 48) u112 112)⟩,⟨(R u79 Z656 79),Z1746,Z2921,(R u79 Z656 79)⟩,⟨(R u82 Z997 82),Z2043,(R u63 Z3139 63),(R u82 Z997 82)⟩,⟨Z1264,(R (R u45 Z2301 45) u173 173),Z3916,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1329 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4038⟩,⟨(R Z507 u66 66),Z1527,Z2794,(R Z507 u66 66)⟩,⟨(R u79 Z754 79),(R u98 Z1836 98),Z2994,(R u79 Z754 79)⟩,⟨(R (R Z1070 u81 81) u87 87),(R (R Z2116 u97 97) u109 109),(R u63 Z3236 63),(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1393 u95 95) u123 123),Z2636,Z4062⟩,⟨Z554,Z1548,(R u63 Z2823 63),Z554⟩,⟨Z794,(R u98 Z1936 98),(R u63 Z3030 63),Z794⟩,⟨(R (R u23 Z1154 23) u151 151),Z2198,(R u63 Z3269 63),(R (R u23 Z1154 23) u151 151)⟩⟩,⟨⟨Z330,Z1428,Z2691,Z4110⟩,⟨Z613,Z1646,Z2889,Z613⟩,⟨Z917,Z1997,(R (R Z3120 u123 123) u128 128),Z917⟩,⟨(R Z1229 u87 87),Z2253,Z3848,(R Z1229 u87 87)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1471 u157 157),Z2745,(R (R Z4140 u48 48) u112 112)⟩,⟨(R Z695 u142 142),Z1764,(R Z2935 u185 185),(R Z695 u142 142)⟩,⟨(R u82 Z1007 82),(R Z2058 u112 112),(R Z3199 u190 190),(R u82 Z1007 82)⟩,⟨Z1274,Z2374,Z3925,Z1274⟩⟩⟩,⟨⟨⟨Z146,Z1341,(R Z2615 u179 179),Z4045⟩,⟨Z522,Z1532,(R Z2801 u114 114),Z522⟩,⟨(R u79 Z765 79),(R u98 Z1841 98),Z3003,(R u79 Z765 79)⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),(R u63 Z3241 63),(R u82 Z1103 82)⟩⟩,⟨⟨Z244,Z1401,(R Z2644 u123 123),Z4068⟩,⟨Z558,(R u63 Z1560 63),(R u127 Z2837 127),Z558⟩,⟨(R u79 Z808 79),(R u98 Z1944 98),(R u63 Z3037 63),(R u79 Z808 79)⟩,⟨(R u23 Z1191 23),Z2205,Z3325,(R u23 Z1191 23)⟩⟩,⟨⟨(R u79 Z341 79),Z1433,(R Z2697 u114 114),(R (R Z4115 u48 48) u112 112)⟩,⟨Z618,(R (R Z1655 u95 95) u128 128),Z2898,Z618⟩,⟨Z951,Z2008,(R u63 Z3125 63),Z951⟩,⟨(R Z1233 u87 87),Z2265,Z3902,(R Z1233 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z1490,(R Z2751 u125 125),Z4156⟩,⟨Z704,Z1789,Z2948,Z704⟩,⟨(R u82 Z1011 82),(R Z2063 u112 112),Z3220,(R u82 Z1011 82)⟩,⟨(R Z1283 u81 81),(R (R Z2378 u109 109) u112 112),Z3939,(R Z1283 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
