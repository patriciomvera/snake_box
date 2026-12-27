import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2577931 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030849705) (lf 68725987057693) (lf 85772107743256)) (node (lf 7600770206283894702214) (lf 12685107381) (lf 15503777959) (lf 14362632278)) (node (lf 837755303000948874) (lf 15638012103) (lf 132506990543024) (lf 1597530)) (node (lf 1384489) (lf 8855446076609772716176) (lf 1056879) (lf 131956831289446))) (node (node (lf 10134610055) (lf 102816485367955) (lf 6376087631) (lf 133051108442136)) (node (lf 14161436819) (lf 4228341807) (lf 4501501009324950700074) (lf 11677384750)) (node (lf 10671579279) (lf 1053955576194228418) (lf 134706483585203) (lf 16913031292)) (node (lf 58827831894059) (lf 16443416787) (lf 3162371) (lf 58827831894059))) (node (node (lf 11476787339) (lf 16443220149) (lf 1859683) (lf 128653330300956)) (node (lf 118208171532435) (lf 1728707) (lf 132507057873101) (lf 12482723894)) (node (lf 1253521) (lf 4058707078566841466894) (lf 16242229462) (lf 126458199326806)) (node (lf 7315365933) (lf 53332287348809) (lf 3260741) (lf 7315365933))) (node (node (lf 96216999387275) (lf 4501284810151336230954) (lf 1892455) (lf 15369224222)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 7449960495) (lf 113262180548666)) (node (lf 1417385) (lf 62128917192781) (lf 2072701) (lf 126458870415456)) (node (lf 97318524510351) (lf 977398781112287384) (lf 10939924496) (lf 97318524510351)))) (node (node (node (lf 1597575) (lf 11879686289) (lf 139103322218653) (lf 10200989720)) (node (lf 14027202705) (lf 139100906021045) (lf 66527500755017) (lf 1335397)) (node (lf 414364153013288972) (lf 14027399305) (lf 67627817787443) (lf 1876163)) (node (lf 11342766217) (lf 50033618214931) (lf 1007711) (lf 131957099724906))) (node (node (lf 13355901063) (lf 837768498751226002) (lf 6375989279) (lf 10940022812)) (node (lf 1237015) (lf 4228243487) (lf 130307900334251) (lf 113261375242286)) (node (lf 15100797085) (lf 7315497035) (lf 2007157) (lf 13825253454)) (node (lf 129204361732267) (lf 9003002018649834406036) (lf 3350935) (lf 129204361732267))) (node (node (lf 13624500363) (lf 279253966913847318) (lf 133606435250403) (lf 138548935098396)) (node (lf 963853893275631750) (lf 1679555) (lf 139104396091597) (lf 14362001462)) (node (lf 1008893188419813520) (lf 114912858267791) (lf 576527280542253112) (lf 14362280022)) (node (lf 12685025453) (lf 66526963769429) (lf 3342667) (lf 12685025453))) (node (node (lf 113809185431687) (lf 103916399648939) (lf 495453140528414758) (lf 133051511095326)) (node (lf 50029859659795) (lf 127008023060679) (lf 1974385) (lf 12483076154)) (node (lf 1876141) (lf 132505178595533) (lf 4722929499901061201980) (lf 15033368672)) (node (lf 96768768688294) (lf 67626206978075) (lf 13087408144) (lf 96768768688294)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 1135030266232471708) (lf 113259898847256)) (node (lf 5570256915) (lf 16980091061) (lf 1080992019110461608) (lf 15704342563)) (node (lf 17044242358287) (lf 8560262142083443769480) (lf 549502933931933746) (lf 15705071722)) (node (lf 15637815465) (lf 133604958691475) (lf 778303) (lf 133057014022256))) (node (node (lf 756688309946753158) (lf 7852171315) (lf 576514084926357592) (lf 10469531676)) (node (lf 47832447000599) (lf 12617973936) (lf 129758144512170) (lf 11677769774)) (node (lf 1302673) (lf 14832771277) (lf 139104664576181) (lf 131955220676686)) (node (lf 129204361715851) (lf 423386749323493398) (lf 3178789) (lf 129204361715851))) (node (node (lf 1171471) (lf 66524279136297) (lf 827491) (lf 102265185058846)) (node (lf 252215324504653832) (lf 1876169) (lf 9298226494919463764140) (lf 15435874358)) (node (lf 1368227) (lf 114363102478478) (lf 8389615707) (lf 15435874394)) (node (lf 1433647) (lf 119311441764505) (lf 3285391) (lf 1433647))) (node (node (lf 96217938911371) (lf 103366643826858) (lf 128108608643271) (lf 11678277678)) (node (lf 102815008792731) (lf 8486466157489772093634) (lf 4722875450107926020144) (lf 131953878499386)) (node (lf 56628540203047) (lf 132506252353743) (lf 139104127525053) (lf 15704342629)) (node (lf 1450033) (lf 4501428942933745811482) (lf 123154966773776) (lf 1450033)))) (node (node (node (lf 2617319431) (lf 63225610018867) (lf 6510338135) (lf 15369175064)) (node (lf 12013723795) (lf 139100905971869) (lf 61030211084363) (lf 16241279011)) (node (lf 423372451913875470) (lf 50033081278475) (lf 16443662547) (lf 16241942642)) (node (lf 8560118009301034123400) (lf 1744981) (lf 8658067553) (lf 138554706460786))) (node (node (lf 900812294652559497) (lf 12148170901) (lf 15101305049) (lf 10469720092)) (node (lf 118207768879251) (lf 680003) (lf 1941613) (lf 131953073193006)) (node (lf 15100780697) (lf 1695823) (lf 1103514964915290292) (lf 14362034262)) (node (lf 8633859947400709554314) (lf 14430036119) (lf 3309875) (lf 8633859947400709554314))) (node (node (lf 43433863553039) (lf 101716906541208) (lf 1876195) (lf 117658348077086)) (node (lf 7969822186296669536392) (lf 1026937276964864194) (lf 7584211023) (lf 983094)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 8255332411) (lf 983130)) (node (lf 4058562945784431853582) (lf 123709622493337) (lf 3219847) (lf 4058562945784431853582))) (node (node (lf 113810124955783) (lf 1548349) (lf 128108608413863) (lf 1335363)) (node (lf 102815008776331) (lf 1646665) (lf 132507057660081) (lf 13825065027)) (node (lf 127005338427527) (lf 132506252353737) (lf 139104060407996) (lf 16242221170)) (node (lf 11879702701) (lf 53332555817037) (lf 131951059927056) (lf 11879702701))))) (node (node (node (node (lf 1138823) (lf 11879702673) (lf 139103322218709) (lf 86871619387416)) (node (lf 1187857) (lf 12685107373) (lf 1044962122311188646) (lf 1335386)) (node (lf 837756402512576650) (lf 13490512009) (lf 132506722107568) (lf 15033172035)) (node (lf 7046832169) (lf 1728595) (lf 1056863) (lf 133056342933606))) (node (node (lf 11208351879) (lf 133603213615283) (lf 6376087583) (lf 10201530392)) (node (lf 7748434236364146507923) (lf 4228341791) (lf 4501501009324950503466) (lf 102266258800686)) (node (lf 87421510402190) (lf 927853687049044106) (lf 16309313747) (lf 117661569302606)) (node (lf 58827026554891) (lf 14832836821) (lf 3187075) (lf 58827026554891))) (node (node (lf 13624270987) (lf 16443154581) (lf 63229100089443) (lf 131951865233436)) (node (lf 118208171532423) (lf 1859779) (lf 132507057873069) (lf 548918)) (node (lf 15100747921) (lf 4058707078016750108686) (lf 66528305946681) (lf 128657222615126)) (node (lf 11879686315) (lf 66526963769431) (lf 3293509) (lf 11879686315))) (node (node (lf 113809185431691) (lf 4501284810151336230938) (lf 57731273482311) (lf 126454441230366)) (node (lf 50029859676187) (lf 118211393167559) (lf 7449927759) (lf 117660227125306)) (node (lf 1482921) (lf 62128917192777) (lf 68727329366109) (lf 128657893703776)) (node (lf 97318524477583) (lf 1008925627905540248) (lf 95667175669776) (lf 97318524477583)))) (node (node (node (lf 1204363) (lf 16174686381) (lf 139103053717661) (lf 102264782405656)) (node (lf 7674638247921714299016) (lf 139100906021037) (lf 132506789404873) (lf 1876131)) (node (lf 14832345243) (lf 15638143177) (lf 64329148555315) (lf 15435874371)) (node (lf 15637749927) (lf 63228026183699) (lf 1007679) (lf 133056611369066))) (node (node (lf 13356032135) (lf 1089973376486105250) (lf 1843297) (lf 95667980976156)) (node (lf 30238650343447) (lf 1548473) (lf 130307900137643) (lf 117659421818926)) (node (lf 10671562897) (lf 14027432139) (lf 68727597867123) (lf 15369617486)) (node (lf 129205167038635) (lf 1761367) (lf 3178773) (lf 129205167038635))) (node (node (lf 42333143965709) (lf 279253416822489110) (lf 8634112179769926238370) (lf 10940039198)) (node (lf 963857191877664902) (lf 1745091) (lf 139104396091565) (lf 737334)) (node (lf 352291) (lf 113813078204559) (lf 576527279736946744) (lf 138552827412566)) (node (lf 15906250925) (lf 66526963769417) (lf 3318163) (lf 15906250925))) (node (node (lf 96217938927759) (lf 103916399583387) (lf 495453140528185382) (lf 10604183582)) (node (lf 50029859659787) (lf 127008023109831) (lf 62129856946257) (lf 15369453626)) (node (lf 1876149) (lf 114912858316945) (lf 4722929499900524331068) (lf 138553498501216)) (node (lf 96768768688270) (lf 50033349713947) (lf 113259361976336) (lf 96768768688270)))) (node (node (node (lf 1597587) (lf 16174686353) (lf 1135030266232406172) (lf 117657945423896)) (node (lf 10403094675) (lf 12684992669) (lf 1049465172316979368) (lf 15704809578)) (node (lf 279240221072211982) (lf 1663051) (lf 549502933931802674) (lf 16107044931)) (node (lf 12416524425) (lf 133605092909203) (lf 576527829895462974) (lf 16107110512))) (node (node (lf 900803498022609030) (lf 7852204085) (lf 576514084926357584) (lf 13087506460)) (node (lf 30238650327047) (lf 1597507) (lf 129758144315562) (lf 15369355310)) (node (lf 1843359) (lf 15906513101) (lf 139104664330421) (lf 133054732320846)) (node (lf 129205167022219) (lf 423386199232135190) (lf 3326245) (lf 129205167022219))) (node (node (lf 25839664226315) (lf 66524279136281) (lf 860261) (lf 10603749406)) (node (lf 396330512580509704) (lf 1745101) (lf 9298240007367613317292) (lf 15704342582)) (node (lf 1400995) (lf 114363102445710) (lf 8389615675) (lf 15704342618)) (node (lf 61026049810471) (lf 123709622509769) (lf 3309941) (lf 61026049810471))) (node (node (lf 113810124955787) (lf 103366643826842) (lf 128108608643239) (lf 1335350)) (node (lf 102814874558611) (lf 7896134315035445444742) (lf 4722875450107657584688) (lf 133053390143546)) (node (lf 56628540137479) (lf 132505178595473) (lf 139104597410012) (lf 15705350250)) (node (lf 26941189333009) (lf 4501428942383386017818) (lf 15369109520) (lf 26941189333009)))) (node (node (node (lf 4764917767) (lf 63225878470707) (lf 6510338127) (lf 126454038577176)) (node (lf 14161207443) (lf 139100905906333) (lf 61030211084331) (lf 16241680498)) (node (lf 423372451913842702) (lf 99740291179273090748661770) (lf 16443662515) (lf 983107)) (node (lf 1400875) (lf 7852433429) (lf 8658034801) (lf 16912449656))) (node (node (lf 2885787659) (lf 16443154611) (lf 15101305041) (lf 123155772080156)) (node (lf 87421443301511) (lf 811075) (lf 68727060930667) (lf 133052584837166)) (node (lf 1286289) (lf 61028331806795) (lf 1990887) (lf 123159664394326)) (node (lf 8633913990596238000266) (lf 972895731106496662) (lf 3350935) (lf 8633913990596238000266))) (node (node (lf 25840603750411) (lf 1531963) (lf 1908965) (lf 10603937822)) (node (lf 1269787) (lf 1630279) (lf 7584210991) (lf 16912449590)) (node (lf 1384611) (lf 62128917192783) (lf 8255266907) (lf 16912449626)) (node (lf 4058562945784431820814) (lf 123709622395033) (lf 83572547584016) (lf 4058562945784431820814))) (node (node (lf 113811198697607) (lf 68723570860061) (lf 15504007367) (lf 1597603)) (node (lf 711654513434574986) (lf 7047028745) (lf 132506789224625) (lf 13826023502)) (node (lf 783718705347707014) (lf 132505178546321) (lf 1139544861982818492) (lf 1876088)) (node (lf 132503030849709) (lf 68725987057755) (lf 133050571571216) (lf 132503030849709))))) (node (node (node (node (lf 1204359) (lf 16174686383) (lf 123709890928797) (lf 10939990040)) (node (lf 11879456911) (lf 12685107357) (lf 1908841) (lf 15033172003)) (node (lf 1286173) (lf 14564335817) (lf 1085497268139327664) (lf 15033983072)) (node (lf 11879653543) (lf 63228026200147) (lf 1056831) (lf 15436021862))) (node (node (lf 13355835527) (lf 133602810945683) (lf 6376054863) (lf 138548666662936)) (node (lf 10182981059645553156114) (lf 4228309039) (lf 4501501008774590709802) (lf 11677491246)) (node (lf 10671595673) (lf 1053954476615417994) (lf 16309313715) (lf 13825163342)) (node (lf 90068884478223274941366282) (lf 16443449557) (lf 3195139) (lf 90068884478223274941366282))) (node (node (lf 11476885643) (lf 279253966913945638) (lf 106993846205060452603936802) (lf 133051376877596)) (node (lf 711652314142883974) (lf 11953940565911115726914) (lf 139104127639757) (lf 1597494)) (node (lf 1843353) (lf 114912858300615) (lf 576527280542384216) (lf 131955757547606)) (node (lf 12684992683) (lf 53332287348761) (lf 3162439) (lf 12684992683))) (node (node (lf 87420906365063) (lf 4501284810151336165402) (lf 61029808136231) (lf 128653464518686)) (node (lf 50029725442059) (lf 127007486189767) (lf 7449927727) (lf 12482986042)) (node (lf 1876137) (lf 62128917192721) (lf 4722929499901061333084) (lf 131956428636256)) (node (lf 96218744414351) (lf 1008925627771322520) (lf 9664118800) (lf 96218744414351)))) (node (node (node (lf 1335435) (lf 11879653521) (lf 139103053652125) (lf 10201096216)) (node (lf 1204243) (lf 139100906021021) (lf 132506789404841) (lf 15435874339)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 64329148424243) (lf 15436636262)) (node (lf 12416589993) (lf 133605092925651) (lf 909407) (lf 15704457322))) (node (node (lf 7305658333200028598407) (lf 1089970077883973778) (lf 4722803383716721393744) (lf 10469425180)) (node (lf 47830836387863) (lf 1548465) (lf 129207851638955) (lf 11677679662)) (node (lf 1302681) (lf 14832738507) (lf 112434676543674628493180980) (lf 126457662455886)) (node (lf 102816082649227) (lf 423386749323591750) (lf 3277077) (lf 102816082649227))) (node (node (lf 918828891648401546) (lf 1515577) (lf 8929260084949279064226) (lf 95668115193886)) (node (lf 963857191810515078) (lf 1679561) (lf 9298240007368016167116) (lf 15033172022)) (node (lf 417827) (lf 114363102478534) (lf 8389615731) (lf 15033172058)) (node (lf 15906349229) (lf 66526963769369) (lf 3342691) (lf 15906349229))) (node (node (lf 113810124972175) (lf 102816351084699) (lf 495452590436827174) (lf 138549069316126)) (node (lf 50031738740763) (lf 118211393151111) (lf 4722875450107926216784) (lf 126456320278586)) (node (lf 1026919682631073954) (lf 123709085573321) (lf 139104664527069) (lf 15435874405)) (node (lf 96768768655502) (lf 4501428942933745877066) (lf 117657408552976) (lf 96768768655502)))) (node (node (node (lf 873787397950750854) (lf 8855234388183685070992) (lf 1135028616360984732) (lf 10201284632)) (node (lf 12013707411) (lf 16980091053) (lf 1080992018976014504) (lf 16107044899)) (node (lf 423355409148067854) (lf 50033081294923) (lf 549502383035138098) (lf 16107724912)) (node (lf 15637881001) (lf 963886882651390098) (lf 8658067577) (lf 138554572243056))) (node (node (lf 900812294115631238) (lf 12416622771) (lf 576514084926324816) (lf 113260167282716)) (node (lf 47832447049751) (lf 581699) (lf 1062978719843958954) (lf 126455514972206)) (node (lf 10537345169) (lf 15906611405) (lf 1135041812513980628) (lf 13825409102)) (node (lf 6862972516324592599178) (lf 14564384967) (lf 3326251) (lf 6862972516324592599178))) (node (node (lf 25840603766799) (lf 12416622745) (lf 893029) (lf 13087522846)) (node (lf 396347555212083220) (lf 1876173) (lf 7584211051) (lf 16107044918)) (node (lf 1466531) (lf 113813011087502) (lf 8255332459) (lf 16107044954)) (node (lf 61026049777679) (lf 123709622509721) (lf 3252619) (lf 61026049777679))) (node (node (lf 113811198697611) (lf 103366643761306) (lf 15638257863) (lf 12482723875)) (node (lf 102814874558603) (lf 8486430125394151096454) (lf 132507057856721) (lf 12483231802)) (node (lf 96218610196615) (lf 132506252353741) (lf 139104597409980) (lf 16108003440)) (node (lf 62125695688721) (lf 1810525) (lf 126453501706256) (lf 62125695688721)))) (node (node (node (lf 11208302727) (lf 63225610002451) (lf 6510338079) (lf 128653061865496)) (node (lf 12013756563) (lf 9298010295745849426076) (lf 59930565173323) (lf 1335416)) (node (lf 3468267126078467915790) (lf 129206509478091) (lf 134706483716307) (lf 1597560)) (node (lf 32438747504683) (lf 14564368595) (lf 8658034785) (lf 32438747504683))) (node (node (lf 13624254603) (lf 12685090997) (lf 15101272273) (lf 15369207836)) (node (lf 118208171548823) (lf 1630403) (lf 110016382146554406048989228) (lf 11677925422)) (node (lf 15100780689) (lf 4058707078566841499718) (lf 1990871) (lf 14362124374)) (node (lf 8633913991695749628042) (lf 1777753) (lf 3178821) (lf 8633913991695749628042))) (node (node (lf 25840603750407) (lf 67623924949019) (lf 1941733) (lf 123155906297886)) (node (lf 17044376608787) (lf 56630151028807) (lf 7449960551) (lf 12482797626)) (node (lf 1417379) (lf 53331750412305) (lf 8255266875) (lf 15033213024)) (node (lf 4058562945234340462606) (lf 1008925627905638600) (lf 85771570872336) (lf 4058562945234340462606))) (node (node (lf 113811198828687) (lf 68723570810909) (lf 15504007335) (lf 13825761358)) (node (lf 837756402579759250) (lf 14027399367) (lf 132506990739664) (lf 14362001475)) (node (lf 1035923583082487970) (lf 132506252353681) (lf 1139544861982818492) (lf 16913309820)) (node (lf 11879702697) (lf 53332555816989) (lf 9664659472) (lf 11879702697))))) (node (node (node (node (lf 1335431) (lf 132503030849681) (lf 139103322218701) (lf 95667712540696)) (node (lf 14026940559) (lf 16980091067) (lf 66528037642343) (lf 15033720928)) (node (lf 33537051025429) (lf 15638077641) (lf 1990771) (lf 1597541)) (node (lf 12416524455) (lf 63228026216531) (lf 1007727) (lf 138553901154406))) (node (node (lf 11208417415) (lf 133603213598867) (lf 6376054815) (lf 86871887822876)) (node (lf 117108257235091) (lf 4228309023) (lf 130307900334283) (lf 13087653934)) (node (lf 1302685) (lf 1053955576127045770) (lf 1099011914909499570) (lf 123159127523406)) (node (lf 102816082665643) (lf 16443482325) (lf 3326211) (lf 102816082665643))) (node (node (lf 13624369291) (lf 279253966913945622) (lf 106994141370980030466244642) (lf 10469965852)) (node (lf 963857191877664914) (lf 1646787) (lf 139104127639725) (lf 13825065014)) (node (lf 1843345) (lf 114912858300559) (lf 576527280542384184) (lf 133055269191766)) (node (lf 15906218155) (lf 66526426882073) (lf 3211591) (lf 15906218155))) (node (node (lf 96216999387271) (lf 4501284809600976371738) (lf 495453140528414790) (lf 131951999451166)) (node (lf 50031738724379) (lf 113812943986823) (lf 7449731119) (lf 123157785346106)) (node (lf 1482925) (lf 123709085573325) (lf 4722929499901061333052) (lf 133055940280416)) (node (lf 792729753094504590) (lf 67626206978131) (lf 102264245534736) (lf 792729753094504590)))) (node (node (node (lf 1597579) (lf 16174686377) (lf 1008927826794610844) (lf 13087473688)) (node (lf 3422724115) (lf 12685058205) (lf 132506789159081) (lf 15436374118)) (node (lf 1302559) (lf 15638012041) (lf 549502933931933778) (lf 15704342595)) (node (lf 11879653513) (lf 118211795902611) (lf 909375) (lf 138554169589866))) (node (node (lf 13745036271623) (lf 1089973376418857106) (lf 436900847076180048) (lf 102265050841116)) (node (lf 30238247673863) (lf 1515697) (lf 129758144512202) (lf 123156980039726)) (node (lf 15100797081) (lf 15906480331) (lf 139104664576213) (lf 128656685744206)) (node (lf 129205167055019) (lf 423386749323591702) (lf 3293461) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 66524279136309) (lf 8929278099347788546210) (lf 10603642910)) (node (lf 1253401) (lf 1745097) (lf 8855504637150434525356) (lf 1876022)) (node (lf 811043) (lf 936862535504150670) (lf 8389615723) (lf 1876058)) (node (lf 15906218125) (lf 123709622509781) (lf 3244397) (lf 15906218125))) (node (node (lf 113811198713999) (lf 846779546229620890) (lf 15638257891) (lf 11677319203)) (node (lf 87421711769747) (lf 127007486173319) (lf 4722875450107926216752) (lf 128655343566906)) (node (lf 1368103) (lf 132505178595529) (lf 139104664527037) (lf 15436914790)) (node (lf 96218677297294) (lf 4501428942933745877018) (lf 9664413712) (lf 96218677297294)))) (node (node (node (lf 1105927) (lf 1466419) (lf 6510338139) (lf 123155503644696)) (node (lf 10403111059) (lf 16980091037) (lf 1925227) (lf 16107462768)) (node (lf 423372451913875478) (lf 58829979639883) (lf 16443662563) (lf 16241279043)) (node (lf 15637749897) (lf 1089987672217763986) (lf 8658067569) (lf 16241328242))) (node (node (lf 900812294652502150) (lf 12685058227) (lf 576514084792107088) (lf 117658213859356)) (node (lf 87421443301523) (lf 614467) (lf 129207784521898) (lf 128654538260526)) (node (lf 1286297) (lf 15906480269) (lf 1135041812513980596) (lf 138552290541646)) (node (lf 8633913991695816810658) (lf 14564384919) (lf 3162419) (lf 8633913991695816810658))) (node (node (lf 43432789811215) (lf 12416524441) (lf 958565) (lf 113260301500446)) (node (lf 396347555212083208) (lf 1876181) (lf 7584211047) (lf 16241279030)) (node (lf 1859747) (lf 1712209) (lf 8255332443) (lf 16241279066)) (node (lf 4058562945784431853606) (lf 119311441666201) (lf 3187075) (lf 4058562945784431853606))) (node (node (lf 96217938911367) (lf 102816283967642) (lf 15638257831) (lf 12483584058)) (node (lf 102815008776339) (lf 8486466154191170060422) (lf 132507057856689) (lf 138550948364346)) (node (lf 127005338443943) (lf 132505178579089) (lf 139104597278908) (lf 16241279077)) (node (lf 62125695639569) (lf 53332555817045) (lf 128652524994576) (lf 62125695639569)))) (node (node (node (lf 13355786375) (lf 92487031319405306755432466) (lf 6376087639) (lf 131951596797976)) (node (lf 14161240211) (lf 4228341815) (lf 4501501009324950700106) (lf 16912769148)) (node (lf 10671579287) (lf 129206509461643) (lf 134706483716275) (lf 16912449603)) (node (lf 58827026571307) (lf 14832804051) (lf 8657969249) (lf 58827026571307))) (node (node (lf 10403045515) (lf 16443187381) (lf 123709823844560) (lf 126454307012636)) (node (lf 118207768879239) (lf 1663171) (lf 139104396091627) (lf 138550143057966)) (node (lf 1843357) (lf 4058707078566841499662) (lf 1892567) (lf 15369683030)) (node (lf 3020251149) (lf 53332287348821) (lf 3227973) (lf 3020251149))) (node (node (lf 43433863667727) (lf 67623924883483) (lf 2007269) (lf 10604027934)) (node (lf 17044376608779) (lf 56630687948871) (lf 7449960527) (lf 13087752250)) (node (lf 1482915) (lf 62127843434513) (lf 8255135803) (lf 15369764960)) (node (lf 97318524510375) (lf 1008925627905638552) (lf 86871082516496) (lf 97318524510375))) (node (node (lf 6420178585566483398790) (lf 68723570745373) (lf 127008828350631) (lf 14362001443)) (node (lf 837756402579759242) (lf 14564270279) (lf 132506990739632) (lf 14362894422)) (node (lf 1035920284480454790) (lf 8265082710607389065360) (lf 1056891) (lf 128658296356966)) (node (lf 97318524493969) (lf 68725718605853) (lf 138548129792016) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7626b84d90e59 0xd423cfc30505b1 0x1ad23d0c35505fa 0x1ae23d1c78109b6) (w 0x1e8e3d184d709ca 0x11b23d2c05503b1 0xf3430d47a782e2 0x1d941e6861e8f53)) (q (w 0x10403f47ab8f26 0xdae1b583508f5b 0x1ea63c287a90ec1 0xb623d7c0ed0dcd) (w 0x121c2a243d787ae 0x1d4407686ec8f63 0x1e041b285f48f67 0x199c1b285de8f6b))) (q (q (w 0x1ee626b85928f6f 0x1eee15f82c3095d 0x1ef61a9832b0f3d 0x7ba3dfc2db0759) (w 0x5c40eb47c1835e 0x1f161ab84348f87 0x1f1e3aa83fd0c85 0x19423e4c0f704e5)) (q (w 0x10d23e5c64d035e 0x157437247cd86ca 0x13743c047cf8ab6 0x106439c47d189aa) (w 0x107c3a647d3882e 0x1f5e3e987d58e76 0xd523ecc0ed0231 0x107432d47bd8f7a)))) (q (q (q (w 0x108c32e47db882e 0x7623edc7db0e9a 0x193432887dd8342 0x1f861e184348fbf) (w 0x184c1fe81250c6d 0x10cc1e183cd0e72 0x89c00a47e3886a 0xbac3a847e582aa)) (q (w 0x175c2db47e78e72 0xc0423c84928b6f 0x1fae243854a8fd3 0xbf417a836905b1) (w 0x7ac02184b285eb 0x1fbe055811a8fdb 0x71c2ba47f1854e 0x12fc27e47f3838a))) (q (q (w 0x1fde1b884fc8feb 0x5b23fcc4bf095d 0xa3413947fb84aa 0x1bfc34080148ffb) (w 0x1a8403e86c68fff 0x200e20e81149003 0x1942402c41f0cb5 0x154437b4807853e)) (q (w 0x1a0c00a48098dca 0x1c8400a480b8e02 0x1c1400a480d8d3e 0x19dc00a480f8d0e) (w 0xbac1a648118dbe 0x101c20182d89027 0x1fee12b87fa902b 0x1c921e8c3d107ad))))) (q (q (q (q (w 0x1c921ebc6ad00fa 0x1c9a40bc80b00e6 0x1aba40cc80f00e6 0x3f240dc72700fa) (w 0xb6207ec0ff0016 0x109c39140ff86ce 0x109432c481d8cae 0x5240ec81d0852)) (q (w 0x105c3a7468b8d16 0x105c3ad481f8ebe 0x117c2b948218ed6 0x25c066482388ba) (w 0x1b143398014904b 0x1b241e186d88ce7 0x7f40b648278d9a 0x1cfc34086ab0502))) (q (q (w 0x1fea414c1c90dc6 0xa0c143877d0d3e 0x1afc0fc816c9057 0x7aa416c77d0d3e) (w 0x15342b4482f80fa 0x20b40fe86be9063 0x1cfc340816c905b 0x20ce2de82c48d03)) (q (w 0x20d60a9815504e1 0x20de22e845f0ae9 0x5b23fdc8350ff6 0x1fec34fc77d0d3e) (w 0x16ca41ac25504ae 0x9c22d4c1590b52 0x16ce14182b10386 0x202a41cc28704e5)))) (q (q (q (w 0x7a241dc0f901ee 0x1c4091483d835e 0x52420c0f9107f 0x12ca421c0f901ee) (w 0x1f40914845835e 0x212610282b0908f 0x2052425c4190865 0x1654336484d86f2)) (q (w 0x19b44268666909f 0x1cac40a48518cc2 0x214e1b883790df6 0x1b3c36d884d0da9) (w 0x16543b4484d8d8a 0x167433548558b32 0x167c3b448578cba 0x167436c48598b36))) (q (q (w 0x10c03f485b8d9a 0xbda42ec353069a 0x157c3a9485f857a 0x1c523e7c7cf0dde) (w 0x1a8a430c70d09ae 0x1942431c64d0546 0x218e43182a90542 0x1962432c3410cad)) (q (w 0x108c39c4805900a 0x1992402c805084e 0x195a433c66709aa 0x1992434c66309c6) (w 0x164a435c65709be 0x108c3ac486d8a9a 0x46c432486f8cd6 0x19c4353801490cb)))))) (q (q (q (q (q (w 0x1c8c271874090e3 0x1bec33e801490e7 0x21d622187628cfb 0x21de31d80e30e99) (w 0x21e63b0859d0f09 0x1d443dc1ad03d5 0x21fe15481da90fb 0x140a17ac2f50a05)) (q (w 0xc1c24948818316 0x1e22441c50109fe 0x7b2442c4dd09ae 0x16743c9488783fa) (w 0x140a42cc8590eca 0x1ae2444c3050616 0x1ada445c78909c2 0x222e44584db09aa))) (q (q (w 0x3c02384b3089d 0x1aac1e186bc911b 0x1abc2708762911f 0x1dac1ff874c9123) (w 0x73425948938c76 0xccc2694895838a 0xb4c1c0489788ba 0x14ac2a44899859e)) (q (w 0x227617783529137 0x227e0b0816704b1 0x98a450c3c70a91 0x162428848a38436) (w 0xd541958324914b 0x13fc3b248a786a6 0x13fc19984d09153 0x22ae0b281950a06)))) (q (q (q (w 0x5f2456c48709d9 0xbb401648af830e 0xaf416083ba9163 0x1b2c0b887509167) (w 0x22de1e68548916b 0x144245cc4bb0ac9 0x22f62c488bb8436 0x205a45fc2ed06a9)) (q (w 0x7d42784817882e 0x30c06080149183 0x1d1429e87909187 0x231e22e84d0918b) (w 0x232629f853d0f05 0x23243a0853b0e8d 0x8d411e82729193 0x23360cd81dc9197))) (q (q (w 0x16442c681a103b9 0x9dc0e281b8919f 0x1cc03c884304e6 0x2346210874c80e7) (w 0x1c1403988d38e4e 0x175c2d048d58d0e 0x56400085b111af 0x1f6a0cfc19f0346)) (q (w 0x14446786e711aa 0x179a0d1c21703a2 0x2356370865100da 0x1f6c41d80650bdd) (w 0x106c20b88d504ee 0x5c0cf4065883a 0x4840e8865300fe 0x85c0a68277007e))))) (q (q (q (q (w 0x105c372419f8336 0x197c039872891ab 0x23540cf86890e0e 0x66c032808303e6) (w 0x87410c81dd03b6 0x1442c8858d119e 0x107420d821703a2 0x1960d184170eae)) (q (w 0x1cbc33280730ddd 0x1e2c20d841d0436 0x1943b187110d26 0x1f5a032c21703a2) (w 0x140a032c0650a7a 0x14ac3354073868e 0x16440328244833f 0x68e468881a80cb))) (q (q (w 0x68c20b841b07ad 0x1940f9c7db0347 0x1940b881f280cb 0x1d8429f87d480cb) (w 0x14fc3a841f380ca 0x1940f987d7082e 0x1d2c295874880cb 0x19436541f39192)) (q (w 0x19603286cd082e 0x1da409682530c2d 0x185c09687da8433 0x194366876904a6) (w 0x1a261eb86568cbf 0x1852383c1210cb5 0x105c3ed8729825a 0x19603282530cbe)))) (q (q (q (w 0x1e143eac53f0e91 0x197c20b875891a3 0x67c336406580ca 0x235629e8748833f) (w 0x14f43ab48d98f2e 0x14f436b48db8fae 0x9ec41848dd8d92 0x105c03286ca91bf)) (q (w 0x168400040658cbe 0xbf442f465f8b46 0x238e10b824a91c3 0x92c129821b11b1) (w 0x9e42b548e58492 0x94c45b48e78562 0x23ae102850291d3 0xd4a476c4bb0ad5))) (q (q (w 0x14ac28948ef8052 0x23ce10d826091e3 0xd4247ac2530491 0x992470c35511c2) (w 0x6ea47bc1eb0336 0x23e60f781ed0386 0x7ba47dc217048d 0x23e447ec15102a6)) (q (w 0x5f60a8817c91f3 0x5f445883090071 0x83c14e82b082fb 0x1af247fc16102c6) (w 0x1c92480c6f50342 0x234e46984170836 0x240e09688e90c29 0x1d6429586cb0b06))))))) (q (q (q (q (q (q (w 0x241629e84170eae 0x110c3b4852b1149 0x1d9c29f87610ec6 0x1f5c41089050a7a) (w 0x3e417688a6914b 0x12440748a79086 0xee406180c106aa 0x85c453812304ee)) (q (w 0x14ac45e86e7114a 0x1da43b087670886 0x1c1434387630d9a 0x19441088d3120a) (w 0x1963eb853d0a7e 0x1f6a452c1710491 0x94c2a4406580ca 0x22f62008568914f))) (q (q (w 0x99a482c36f05b1 0x241e2c885890436 0x1d44484c17103b9 0x1442c8858d07ae) (w 0x1d6429589029217 0x1f6c20b85831042 0x105c46d84170d96 0x55c22c844c9043)) (q (w 0x12e446684b09207 0x16342c485830aca 0x1c1448180650b22 0x1d9c3b587690a56) (w 0x14fc3b081710a7a 0x1b9a466c8210d9a 0x243610b821b04ee 0x206c09388931199)))) (q (q (q (w 0xce43ed812300a2 0x206e41087d711a6 0x230c40c831f06a9 0x1c141dc80c30182) (w 0x12da466c3390d0e 0x18ea487c045008e 0x203c077889311be 0x1c142c188430dce)) (q (w 0x3be3ed876b0d0e 0x77246fc1270fb5 0x91410e800100a6 0x5642d885a30b42) (w 0x17c40b8818104a6 0x4c4357817d0c2e 0x12c40cd81af025a 0x15a425c81c104fa))) (q (q (w 0x224c31d81010aca 0x16242c1835311be 0x1c0c34285910b1a 0x5c00287610eba) (w 0x240c48780ef05da 0x233440d87050a7e 0x1da429580650fb6 0x1b3429e87670ed6)) (q (w 0x1e43eb88d31042 0x233440d890f01de 0x1da448187670a56 0x1f6c469853f0a7a) (w 0x1dac38280650fae 0x14ac3b340539042 0x1b32032c53d0ed2 0x3be29e8767121a))))) (q (q (q (q (w 0x13fc280830706fd 0x10402184b68303 0x86c41c86e6843b 0x12fc25845a1842e) (w 0x1d760b882448b47 0x16842c8881b8d5e 0x48c03e82190b43 0x1b343b08767119a)) (q (w 0x1f5c29f853d00a6 0x20e4372482191a6 0x5c412282170436 0x1854091825307ae) (w 0x1d643a8812d1186 0x105c36588db0d06 0x234c19c831f1042 0x14fc15f80530b22))) (q (q (w 0x66c0f743d78fae 0x1624122826702de 0xac0f648218b22 0x15e41d3840e919b) (w 0x24360d781ea91bf 0x5f445781931161 0xd4c29f82b1121a 0x63c458419385da)) (q (w 0xa1c0c948af830a 0x86c410881a8327 0x1f04357481b8b22 0x9c2458c16f02e2) (w 0x244e0298911850e 0x12ac13588df0ae9 0x22c412282171226 0x48440d86e701e2)))) (q (q (q (w 0x1b3406d80530b22 0x14f43b3853f0ec2 0xc743ed87d707ae 0x1f6c366821911a6) (w 0x22c610d82449037 0x63c01c48df8dca 0xc361da802d061a 0x2082489c36509e5)) (q (w 0x7bc0d786e50436 0x105c0b781710d5a 0x1d5424389129043 0x16342c181f1040a) (w 0x66c4834913882e 0x244c48681eb0dca 0x16444584907882e 0x1b940c9883a9227))) (q (q (w 0xd4a0c9c4171226 0x14fc17688af02fa 0x22bc41d88de915f 0x4c42f789070326) (w 0x1d444108591025a 0x48420b87590a7e 0x12fc2b9419381b6 0x1b2c0c988da9043)) (q (w 0x1a0c461805311a6 0x1f5c023881b082e 0x64e3ed83d7057e 0x1b2c3ac82530e51) (w 0x206c20b819307af 0x1440ec41938fb6 0x206e10d85148e53 0x1b32457c4b909e1)))))) (q (q (q (q (q (w 0x105c1eb48c38432 0x1132461c7db1186 0xe0246fc1570586 0x241e1aa835105c6) (w 0x241c090807d0b41 0x1b343b087670262 0x12fc46987db1186 0x14f446f84af098a)) (q (w 0x64c40f87d70a7e 0x242c48345a180a6 0x168420b86cb0262 0x12bc0cd84bf098a) (w 0x14f419c88df096e 0x1f6c40f88d30a7e 0x64e0c980530fae 0x1686382841b0df5))) (q (q (w 0x230e0b385390fe5 0x76a46fc3a50a71 0x2ac123490782e2 0x91a48ac2531217) (w 0x5c446749178436 0x15e41208572919f 0x7140e481ea9233 0x24760c281ea9237)) (q (w 0x7bc0c2802702fd 0x105c341491f83d6 0x23e435646838d0e 0x1b2c489816f02e2) (w 0x105c46d81930dca 0x5c40f786ac8d0f 0x1a1c022891302de 0x236c3a883d70dca)))) (q (q (q (w 0x210c29f84170d96 0x1f6c1dc81230d06 0x1140f74687857a 0x163423648db91f2) (w 0x5c446d86ae9227 0x1d9c221891302de 0x1a1c3b186cd0ec2 0x64c17686831086)) (q (w 0xb6c15e853d0a7e 0x234c3ed83b90246 0x15cc12085388773 0xb4c196832f0af2) (w 0x64c029881f064a 0x1b2a341c0470a7a 0x1ab2343c6cd082e 0x16443a883d7114a))) (q (q (w 0x2a420b853f0fb6 0x54024891f0d0e 0x1a0c09180c30182 0x91a1ebc53f0fb6) (w 0xf5c077881f8432 0x2a42c880150092 0x1f6c09180c30182 0x23921ebc6830d0e)) (q (w 0x9dc438867702e2 0x55434788fd0c0a 0x1a1c1eb800d02a6 0x2a406080bd0186) (w 0x1f6c2c886830246 0x234a05ec53f0756 0x2f61dc80bd06aa 0x2f415f83550b41))))) (q (q (q (q (w 0x4b430940bd8772 0x8dc11443b984a6 0x185a1ebc5770a4e 0x13e426745a191ea) (w 0x234422188d88cef 0x2f605e87d68d07 0x10da452c48b09f9 0x105c3a8443786ca)) (q (w 0x239629f88db8ec2 0x14c47ec28704e9 0x1b92489c4170dca 0x1f6c20b89131076) (w 0x8641224913800a 0x244c373884301de 0x44002859102e2 0x1f5c47287db0026))) (q (q (w 0x205c40c40ef8d0e 0x1f6c469833900f2 0x3be0778817817a 0x20663b184170ea5) (w 0x206405e8051119d 0x14fc0c988db0d0e 0x15e2077c0ef0fae 0x71c4618687874e)) (q (w 0x6e40b481c50fe6 0x14c005801101de 0x7443eb853d0326 0x2f43ed81a3102e) (w 0x2f6058824680a7 0x1cda077c0b10c2d 0xdc421f41938a56 0x1e403e88708347)))) (q (q (q (w 0x1f6e242854a8faf 0x13c240bc2870aed 0xf1c2a5481983e2 0x1fae2c187ea9187) (w 0x48a467c5290a8d 0x13c2469c079004e 0x121c2a348db8976 0xeea489c25311cb)) (q (w 0x1f41a8491f8056 0x248e171834c9243 0x13f428081910925 0xf3c1e982d8924b) (w 0x24a61b88500924f 0x1592495c9270775 0xe7c16c492d8972 0x24c62958546925f))) (q (q (w 0x11a2499c05903b1 0x86c289493582e2 0x24e61268246926f 0x7ba277c48709dd) (w 0x12ec276493b8362 0x3fe1b680fe927b 0xd3249fc07d06a9 0x181400a494186e2)) (q (w 0x14a42a446058c1e 0x446b85bc9287 0x56c00a45bd858a 0x235e1bc82d882b7) (w 0x76a4a2c48709e5 0x9d20edc5ed03ea 0xd7c27849478506 0x252e1d285729293)))))))) (q (q (q (q (q (q (q (w 0x253635484250d55 0x253e39c80e70c6d 0x2546355841f0d59 0x112a4a9c3ff0ad5) (w 0xb4c209444b88b2 0x1542f244118822 0x15dc35f44138d42 0x255e2af875492ab)) (q (w 0x45a4acc589022d 0x240a4adc427015a 0x16642c9495d88fe 0x14f429f844c92bf) (w 0xc5418c85bc889b 0xc66070895a862b 0x148611d85210a71 0x13fa268c33509a1))) (q (q (w 0xa8c08b45bd841e 0xfc24b1c0ed12c3 0xf6416c496581da 0xdd446b496787b6) (w 0xc5c07183f091af 0xc5c25249698ab6 0x8ec120827092d7 0x25be02b811892db)) (q (w 0x25c615180e1022d 0x121c4b9c3cd0a95 0x15441fd83f092eb 0x247648e81ee92ef) (w 0x25e6023803f06a1 0x164a4bdc4e70b25 0x1f342f1497d8f46 0x26061ad84ec92ff)))) (q (q (q (w 0x45a4c1c0b10761 0x15c08d498581c6 0x1ae425f86be930f 0x262e2cd85951313) (w 0x10c24c6c0b50761 0x2d408b498f87fa 0x154435f4991854e 0x26561e684309327)) (q (w 0x10d24cbc3fb0861 0xfd4218499986ba 0x267616f83b09337 0x10c24cfc3fb0ac9) (w 0x138c2c949a18802 0x18aa4d2c6b51347 0xff435f89a7851a 0xfec4aa89a987f6))) (q (q (w 0x14bc4cf86be92ab 0x264e29789930a52 0x26224aac3f512a9 0x10c421a83fb06b6) (w 0x26ae2a985929313 0x1ae24d6c2a70d41 0x121c23349af8f62 0x26ce35c87a31363)) (q (w 0x154429484b9133d 0x1ad24dac52f0d7e 0xa9c48549b39366 0x26de1ab84329217) (w 0x1afc4dcc3fb0859 0x1ae43d188ac9377 0x26fe1ab86b5137b 0x12e44df84bf1375))))) (q (q (q (q (w 0xd3444786bd06ae 0x26f24ddc6a705ee 0x1af44dd86af1282 0x254417b834d06ae) (w 0x1ad425c86a70a7a 0x121c4c049bb8d5a 0x15442c949bd89c6 0x12e44de86b8937f)) (q (w 0x270e21085929383 0x1a8c4e2c1b30fc9 0x149c25b89c3053e 0x270a4e3c6a10d4e) (w 0x210c13b49c389c6 0x12a44e1829f0d46 0x263432689c70a4a 0x270425f86bf0aa2))) (q (q (w 0x19c444789930d42 0x108427184b90d4e 0x210e35e86ab05be 0x19324c9c3ff0c55) (w 0x270e4c689c18266 0x2c0da49c78d42 0x15dc11b82690452 0x12dc0e384d3102a)) (q (w 0x11044d949c98a4e 0x1acc33889c91397 0x271a4e4c2d30d4e 0x210c35782df0842) (w 0x26ec354853d0d56 0xc524e3c6b50d5a 0xa9c2c943898712 0x273e097864c939b)))) (q (q (q (w 0xf1c4e8c1450c0d 0x210c35789c713a7 0x1aa429e86ab0d7a 0x210e35a86ad1376) (w 0xcf24d7c9af0d69 0xdc435484e305be 0x10fc1ab89af1377 0xc4c35a89b50d5e)) (q (w 0x254435686bd0d56 0xe9c1d285290a7a 0xf1c4e886ae938f 0x1aac4e389d5911e) (w 0x1a8a4e3c6bd0a7a 0x164c14f89d7850e 0x26f435449d98d42 0x157c35187e5063e))) (q (q (w 0x15dc35c87a313b2 0xe8c4cb86bf097e 0x1af435a84b90d4e 0x265c35649bd8d5e) (w 0x1abc29e895113b7 0x2544cd83a893bb 0x277e3538671002a 0x1aa44f0c35b0869)) (q (w 0x1ae429389df063e 0x26f44ee86bf097e 0x14f44a886ad0d5e 0x210c25389c70a4e) (w 0x1a8415389c0937b 0x91a4efc59313bb 0xf6430380b104a6 0x9ec073826293c7)))))) (q (q (q (q (q (w 0xea4202862b13cb 0x1f9404a86a313c6 0x138c354831f002a 0x1a9c338855113be) (w 0x14f435586a10d6a 0x149c4ee82170d7a 0x27642af89d6880b 0x12fc2bb87a313af)) (q (w 0x26f420286bf102a 0x254435686a70d66 0x210c25389c70a7a 0x1af429e86ab13aa) (w 0xd44012834c880b 0x26f61ab842c9087 0x9342a349c79086 0x278e42186a893b3))) (q (q (w 0x229a4dac9b50d59 0x51430389e7878e 0x1aac35089b50d5e 0x26d629486bd0a7a) (w 0x13b41ab835b13c5 0x12e435c87a3090e 0x1aa24f1c6af0d6a 0x1afc1fd89c71312)) (q (w 0x254444789e3097e 0x1abc202853d0d7a 0xf5c35f49898d5a 0x19c41fa83fb12aa) (w 0x223c4c484a70862 0x10144da80050d5e 0xf5e29e89510d5a 0x210c4aac35709d9)))) (q (q (q (w 0x272424382df0d52 0x1ad425c86b90f46 0x10144da86bd0d56 0x210a4c4c3d70a7a) (w 0xb7c4e149c786e2 0x1aa429e86ab0d42 0x101435a8989138e 0x26261eb853d12a2)) (q (w 0x26224e1c9cd0c99 0x14f435e86ab13a6 0x270c350498987ae 0x18ac1ff83f09387) (w 0x9d406d89c301e2 0x15842a884d3039a 0x205a4e1c6ad0d66 0x1acc4e186bf102a))) (q (q (w 0x20542bb49c38d4e 0x8a40b3823709a6 0x1acc33887a31386 0x152a114c0050d4e) (w 0x514242860704a6 0x5b4350820f0a06 0x1af435986710446 0x264c4b249c386e2)) (q (w 0x1a8c4e08551027e 0x12fc26186bf1386 0x254435682d30452 0xc8c29389d30a7a) (w 0x262418984a70956 0xc16986a707ae 0x26d435e853d0d56 0x1af2114c53b080a))))) (q (q (q (q (w 0x1592114c2291316 0x210c17b43d78a52 0x165c4c042f7869a 0xf844c689ce880b) (w 0x1014357843f13a6 0x1af4354848705be 0x1a84355895105ee 0x12e435a87a30a7a)) (q (w 0x1ae41998335065e 0xb6426286bf0982 0x14ec35986a70452 0x101616f83ac8453) (w 0x260619a8333087d 0xfb23d8c5290f61 0x223c21849898626 0x270e1ad842c936b))) (q (q (w 0x10122dfc5bf0589 0xbdc354894d13aa 0x1ad4353832f0666 0x25fa4e4c6bd0d56) (w 0x2d4303864d0256 0x1a8444783af0162 0x1af435c898b0d56 0x1a8412989d08257)) (q (w 0x1abc4aa843e92ff 0xe741cf89510256 0x1e8c24389c905b2 0x12e435386b30d72) (w 0x14ec35a82290706 0x4ae35e898b0a7a 0x1af44c5888f132d 0xb7c4e983ac92ab)))) (q (q (q (w 0x255435781a30d52 0xe741cf86ad12a2 0x12fc26086bf05b2 0x1ad435586bd0256) (w 0x8a41c1853b0a7a 0x99a095c6a70d66 0x2ac08b422981da 0xd6c20c842c92ab)) (q (w 0x3fc18e82f69317 0x36c1f849c985b2 0x170e2e182c4939b 0x164a4e7c3fb0d59) (w 0xa9c4e8c5510846 0xc744de82f693a7 0x166c2a249bd8d52 0x15c19f49d5890e))) (q (q (w 0x38c4d386a293c7 0x167421649a781da 0x25962af896493d3 0x119a4f5c9b70a01) (w 0xfc2233c4e305be 0x25f24f6c55f01ce 0xdc449249ef8aa2 0x27ce14f86a293e3)) (q (w 0xbdc1aa806d0701 0x27de0cd826093eb 0x12c425780490645 0x19324e5c9cb13f3) (w 0x100c2b949ad935a 0x1abc4fec52f13f7 0x27fe2ca859d0d7e 0xfd41fd85730d7d))))))) (q (q (q (q (q (q (w 0x1ab4501c9e91403 0x272a502c92506ae 0x1aa416f82d30d4e 0x1aac09586bd0d6a) (w 0xe241f749cb8a7a 0x138c236817307e2 0x3c44c9417385be 0xa0413980db02e6)) (q (w 0x13fc2de820b02da 0x1a8c23384850912 0x19c433786a5053e 0x15441cc86b30d62) (w 0x1aa427189d30c9a 0x110429285930d42 0x1af4353855113f2 0x138c4fd86bf05a6))) (q (q (w 0x1ab429e86ab0d52 0x5ce09586b51396 0x27043d189d30d41 0x27c409589fb0d7e) (w 0x4ac35981730d5a 0x1aa41ad8a0282e7 0x15d44d381168713 0xa9c05a89ef0d7e)) (q (w 0x4ac29e86ab0d42 0xa41c083528733 0x89c3eb81230262 0x149c02489c504da) (w 0x25da233c4b1095e 0xc4c256827701b6 0x14944d982db13ea 0xa7c35184670882)))) (q (q (q (w 0x1ae41c486a10d4e 0x14f435e82d3111e 0x1abc1cc864d0256 0x15d21c4c9ef02e6) (w 0x1e8c1c486bf13ae 0xa1413943898256 0x223c1ab8a028733 0x14f435e81730d5e)) (q (w 0xe24359812b124a 0x138c4df41738d5a 0x20542b943898d6a 0xe264ee838888cf) (w 0x235c49244898d52 0x1afc24486ac8cdf 0x14f409589c908ce 0x122635986a702e6))) (q (q (w 0x1a9c500898b1379 0x281435686b90d56 0xb6424486af111e 0x4ac35386b302e6) (w 0x151a0b9c6bd0a7a 0x121c294848992fe 0x5cc35e86b50d72 0x26ea338c53d12a2)) (q (w 0x1acc338892506ae 0x12bc18986ab0d6a 0x14f44a881730a2e 0x276c35f46718256) (w 0x249419582d90a5e 0x1abc44787b10d72 0x5cc28b84af0ce2 0x1ad409586a70d66))))) (q (q (q (q (w 0x5ce29e89510d7a 0x27fc35c866f0d5d 0x1af40b9859b0b3a 0x14ec09586a70d66) (w 0x19be2cb859282e7 0x240a338c59b0d79 0xaf44ae47b18586 0x112e0ab844a8faf)) (q (w 0x14d20bdc15102f5 0xb041ca453588be 0x14e622f8538872b 0xbc2227c157089d) (w 0xaf417942f1857a 0x8b60aa822c85e7 0x6d21cbc2c1072d 0x54c0db41b582a6))) (q (q (w 0x6ee0a981ba836f 0xc8a0dcc1530371 0x5440bf4323857e 0x8be0aa822e82ff) (w 0x14da3f4c45b0fd1 0x554115453788be 0x6f60a981bc8457 0x133a192c2bf0649)) (q (w 0xafc19044cf88ba 0xc9e15f83268643 0x1252248c45b0921 0x1174269449588b6) (w 0x133622e84cc89a7 0x237a249c45b0925 0x117c29048df88be 0x11360ab844c8a43)))) (q (q (q (w 0x14b20a5c14b0349 0xadc18d41a588ae 0x5360a6821e8637 0xb8210fc4550979) (w 0x53c22242e1856a 0x53e0a78446888b 0x23a220ec41d0fe1 0x117433b44478b3a)) (q (w 0x115e211896288ab 0x25da25ec0711275 0x167c3e6452d882e 0x1f3641588348cef) (w 0x1d223f8c65510a1 0x218c3ef43b98772 0x1f4e3e987e28fbf 0x92a3f1c1571119))) (q (q (w 0xa9c48a482b853e 0xc361db830c906b 0xec2428c2a7048d 0xadc18a48638832) (w 0xc661518318862b 0x25ba446c41b0869 0x105c4cb49038852 0x257620b83ee922b)) (q (w 0x25d217ac2bd05e9 0xf144c149638b3a 0x207640e886492df 0x10da432c3c313d1) (w 0x169c00044378b3e 0x62d280008b4f 0xb120acc5b102b1 0x175c2e242c58b82)))))) (q (q (q (q (q (w 0x62ec80008b4b 0xb122d8c5d50b7d 0x172c2d742c58ba2 0x16fe2e585c28b5f) (w 0x169a2dac5bb0b69 0x54400a45a78b76 0x57e0af801482a3 0x520abc1570029)) (q (w 0x55400a415382a6 0x5760ae801482ab 0x522ddc6790029 0x1a3c00a45c18c96) (w 0x171634d80148b87 0x522e5c6970029 0x1a7400a45d18c52 0x175e34980148bab))) (q (q (w 0x5b200ac5e10029 0x340b64007800e 0x46008816c801b 0x11120b6c67b02d9) (w 0xaec0a744458576 0x11162288444829f 0x1a2a0a7c451029d 0xb0c22544518e12)) (q (w 0x113e22c844e8bb3 0x14822f0c18b0fd1 0xb0c22645218742 0x55e1618156889b) (w 0x5b22ddc2b30b75 0xccc22a416d8e12 0x170632a85c088ab 0x17122e1c70d0b85)))) (q (q (q (w 0x1c542e545c58e32 0x174631985d08b97 0x175a2eac71d0ba9 0x17a400a45d78e22) (w 0x18a614387fa802b 0x2592325c4271321 0x16743e946798846 0x1a2e02287e28cf7)) (q (w 0x2632347c5991229 0x16644e84693884e 0x1a6e21288648d2f 0x16540d187a313bd) (w 0x154429186bd13f2 0x1ab44a884670d7e 0xe7c1c6839d0742 0x4ac35986a705b2))) (q (q (w 0xb6c1a6438d82e6 0x16541c486ac8d3b 0x1af435f894d0d52 0x146429e84671392) (w 0x1acc353838d05a6 0xe2629d81730256 0x140a1c6c4dd0b25 0x231c0e581610926)) (q (w 0x5523e9c92508cf 0x164a3f1c00d000e 0xcd428047e98ab6 0x219602281b88ff7) (w 0x2456139804501f5 0x98a4a6c97f0a91 0x2c41d7496581da 0x19c435c49758d42))))) (q (q (q (q (w 0x277a4bbc3750ce3 0x14f44a886b509ba 0xe2435b86ad0ab6 0x19344ad86068713) (w 0x18ac0738133028a 0x15dc14382970d46 0x165435f88150a5e 0x1aac35683890b0a)) (q (w 0x1acc16c86bd0a7a 0x38c32549518d4e 0x260e264892492ff 0x16542cd86bf0d72) (w 0x254435e86b312ee 0x2d442843898712 0x25de26f87e892a3 0x164a4c5c88b0b25))) (q (q (w 0x10c192498d89be 0x264e1a9834d1323 0x13f428181cb118d 0x15dc0e684ce932f) (w 0x26364c686b6934f 0x278a1c4c53b0711 0x1c43849b386be 0x256a4ddc00d0022)) (q (w 0x181c31589bd81c6 0x15e24e2c145027e 0x2d408d49c9850e 0x27462ae85929397) (w 0x1aac4e2c9c50c99 0xe2c18a49d38266 0x1ae42438488862b 0x1afc1c486bb0a56)))) (q (q (q (w 0x1a9c35982d90806 0x24b4492438b8d6a 0x14ac356855707ea 0x100c35f83890d76) (w 0xe2c35386b305b2 0x25321c5c6bd0876 0x1aac0a28607078e 0x100c35f852b0a7e)) (q (w 0xb641c486bb0d7a 0xe2e1c586a70d66 0x51432689bd0c0d 0x12e428044898266) (w 0x12742b2494d8ad6 0xfba24ec3ed0a1e 0x217c1a949d781ce 0x276e19280430006))) (q (q (w 0x13b24efc5570b25 0x2b41d744ed8972 0x12e440c49e3878e 0x27be26c859293d3) (w 0x25f24e2c1331389 0x271435589f18a7e 0xe2435d89dd0aae 0x13b6276857293eb)) (q (w 0x5424fdc52b135d 0x14a428749ff8046 0x101435a4a018882 0x15c0718118880b) (w 0x280e2f1864d0c56 0x28160a1812f0272 0x181a503c3c70c0e 0x27745038a0512ea))))))))) (q (q (q (q (q (q (q (q (w 0x28160d186a9070e 0x268c503c53f0d69 0x281435589dd1347 0x155c1c581a30d52) (w 0x27121c5c3890d76 0xe2c1e786ab13ba 0x1a9c35982d913ea 0x14ac4ea438b8d7a)) (q (w 0x28162aa859293eb 0x1ae2504c05106a9 0xe2c3564a0b93de 0x1ab421189c08717) (w 0x38c08a438b8716 0x283629586be9383 0x282a287c3870a1d 0x2b408d4a0f8aae))) (q (q (w 0x269e4d385729423 0x13fa509c0db0c95 0xffc1f74a158986 0x155c4f74a1781c6) (w 0x2866120857893df 0xfb2120c2410a71 0x9042bc4a1b8aae 0xcb425742418ae6)) (q (w 0x26ea50fc9f9143b 0x28860e489bb8d66 0x26a61fa89a90af1 0x15ca4e1c9c30d71) (w 0x5cc28c8523143e 0x164c2ad86b70256 0x1aec29d86b509c6 0x1afc35686a90d4e)))) (q (q (q (w 0x13f4108837e943f 0x10b2108c48d09fe 0x288e2c983ed0676 0xb4c14d82111375) (w 0x9042bc82118a66 0x1ad435b84bf1042 0x1ae44ef84e309be 0xfd41fe862b13de)) (q (w 0x289628386a90d5e 0x14fc35583871445 0x288e4ef84e30d6a 0x1abc50f8557144a) (w 0x287e35f86ad0d52 0x1036205840d05b1 0x1aa44ef84e3140d 0xfb2503c88f0d5a))) (q (q (w 0x14f44474a258706 0x287c50386bb144f 0xe8c4a54a078d5e 0x287e26f89de9297) (w 0x27e2514c52b0ac9 0x281c25f82cd089a 0x10ac35986a70d7e 0x70410f4a07911e)) (q (w 0x24920e0c5651062 0x8ec139421f8a7e 0x1adc19c8a069457 0x277c4f786b909be) (w 0x28b62208510940f 0x7062d885cf0381 0x137c35286b106b2 0x27bc503852b0866))))) (q (q (q (q (w 0x1af44ef83c90796 0xb3c10843599446 0x12fc12085730af2 0x138c26f86b50d6e) (w 0xff435f862b13be 0x1ae41ac83f507f6 0x10ac19c850713de 0xc0417e84fc8423)) (q (w 0x140418384fe86b3 0x1aec29d89a48b63 0x112425742118422 0x152c11981a48b9f) (w 0x12fc1ac42338a8a 0x22e629588b8934b 0x14e2108c2110d59 0x145c25849ef8476))) (q (q (w 0x14c42478a20940f 0x20843fa85790b62 0xd5c1ad86b9097e 0x1ab425f89a90d36) (w 0xeb41f3842c8d37 0xd6c29d86b505be 0x1a8c0b9869b0d72 0x1afc2ab86bb0abe)) (q (w 0x1ab42ad86b70aa2 0x155c29d86ba8d37 0x1ad2510c2110d5a 0xe0c1d68a2105be) (w 0x1aac10886bd0d36 0x145c2ba469b911e 0xce435384bf13f2 0xb3c207828d1386)))) (q (q (q (w 0x223c2158173059a 0x155c35d855f0d46 0x156c35b85510d7e 0x1a6c1fa82110d5a) (w 0x173c19689f89443 0x1a9c25f84050892 0x1afc2ab86bb0672 0x1ab42ad86b70aa2)) (q (w 0x1aac51083831386 0x1a6c1fa8211111e 0x1a6e11b822c880b 0x288613b89c384ea) (w 0x288e182830b0fe9 0x1aea517c25312c5 0x84435685570a7a 0x2e44384211880a))) (q (q (w 0x271435740bf817e 0x1aac202c6ad0422 0x150e2a1856890e3 0x12dc25781ab09a5) (w 0xa0c0d582749463 0x28d61bc843e9467 0x10fc1bc83750715 0x15344d1887086f3)) (q (w 0x21c429e86bf0d76 0x268e264824090e3 0x1ab450782d310e2 0x1aec10886af0716) (w 0xde4511898c946f 0x844357855710e2 0x1aec35685571416 0x122c3d84379946e)))))) (q (q (q (q (q (w 0x263625f87f513f2 0x27e635d8a1f0d59 0x27e435b898d141d 0x2054203843b0d5a) (w 0xce435986a706f2 0x1aec10886af10e2 0xcfe18b833e8423 0x844202853d0d55)) (q (w 0xde620084328423 0x1402202c35b0865 0x130425748718426 0xe8c198879e93f3) (w 0x282e26084fc8f3f 0x15e2507c0e104c9 0x8b250fc4c70516 0x28de1388275013a))) (q (q (w 0x28e6263829b0af1 0x28ee16782d30715 0x26ea51ec8d70fe9 0xc5214dc2990536) (w 0x28e43154315870a 0x282a1c2c3f507fa 0x7342bb4a0b91ae 0x14b6076852c947f)) (q (w 0x15d2520c4b90ae9 0xa0c1584a438996 0xfb4189869c948b 0xe1c1d6469d875a) (w 0xd3417f82f6948f 0x292e21886ae9493 0x6d2526c31d05b1 0x131c2ba4a4f838e)))) (q (q (q (w 0x294e1b2843294a3 0x295635b85550719 0x25f2436c7a310d9 0xe3435b4a578aae) (w 0xeb400d82e094b3 0xe1c34e401b875e 0xb6426282408d3b 0x12dc020835094b7)) (q (w 0x252c1ee4a5d863e 0x28a252fc4bf1446 0xc744fc4a298a9a 0x298605380a293f3) (w 0x1ad2418c52b1061 0x155c356438d871a 0x2996167840e94c7 0x24924f8ca6313e1))) (q (q (w 0xe0c1dd82e3068a 0xc7c35680bf07da 0x70425c8329095e 0x1a9435886b30aca) (w 0x1af429584e9092e 0x113410886a90d7e 0x87a0e0c53f0d66 0xeea194c2e3068a)) (q (w 0xc7c05f8329144a 0x12fc25786ad0626 0xf241e583bd0382 0x292c4f883cd0c0e) (w 0x113435786bb0d7a 0x298c10886a90d66 0x14fc35a8a550d76 0x13ac2b240bf8d76))))) (q (q (q (q (w 0x91a0e0c52b085a 0x1a7435643298a1a 0x844354842d06ae 0x2fc44786ab0d76) (w 0x2fe35d8a630d5e 0x13f21a2c31d06d5 0xc741a6436b865e 0xf2e1b489048793)) (q (w 0xb62275c36f1245 0x241625f8a231296 0xbac409899106a5 0xb3416983dc9247) (w 0x289605a84569323 0x119a525c2e31325 0xdac4cb4467865e 0x119e233892486d7))) (q (q (w 0x9da52ac48d0b79 0x102c2bb4a63844e 0x2fc29e89b494cf 0xcb449740bf8d5e) (w 0x14642918573095e 0x1acc35381730256 0x148e25c84ae8257 0x1afa2a2c52b0a89)) (q (w 0x24be05f86af139e 0x6d24dac53f0d55 0x26a425784b1063e 0x29641c2c4bf070a) (w 0x26d435a87b114ae 0x1abc35686bb0aae 0x84435480bf125e 0x1ec41c2897c9353)))) (q (q (q (w 0x20cc2d2801a92fb 0xe1c10886a50d62 0x6c1b184348037 0x1ae423083f707f2) (w 0x2fc35d86ad1352 0x2804410401b8d5e 0x155c1fa801b070a 0x26a41c386af017e)) (q (w 0x84435486ad0d76 0x844354897d125e 0x1abc05f8557125e 0x34a00dc6ad0d76) (w 0xb4c4d140d3805e 0xd8c3df899286c7 0x2fc2ab898b07ea 0x1aec35683870036))) (q (q (w 0x844354892f1352 0xeac44786af0f8a 0x5ea00dc6af1352 0xccc16c45a5830a) (w 0x123c1b787f48f7f 0x15e428e829b02e6 0xfd41c284bf1042 0x8ca0b9c3fd0c56)) (q (w 0xbe424385bf0ba6 0x14ec09586b50d7a 0x1a9435881730d72 0x141c2b082110d52) (w 0xfdc1fc892f0036 0x2fe35780bf0d5a 0x1adc2ad853b0719 0x289c356801b017e))))))) (q (q (q (q (q (q (w 0x133a00dc01b0d5e 0xe1c1d740bf85a6 0x1aac508864c8257 0x8ce4c4834c82e7) (w 0x6a14dc0ad0255 0xe5c1dd4385827e 0xfde42e80050042 0x24944fd451d85c6)) (q (w 0x28ec07f82eb0d7a 0x1acc10886a90036 0x1aaa2dfc3bd0d4e 0x14fc4d7469d8d3a) (w 0xcbc10f46b18d7a 0x24b42df47c5869a 0x1af429586b10f8a 0x28ec07f83d3124e))) (q (q (w 0x1acc10886a90036 0x1ab41ff854d0d4e 0xef41c2862b0d7e 0x28ec07f83bd0d3a) (w 0x1acc10886a90036 0x1ab41ff854d0d4e 0x16fe1c2862b0d7e 0xcb4409886d0d7d)) (q (w 0x16fc21f8385082a 0x1a9c3598a3b01fe 0x249410886a90036 0xcb44c082cd1026) (w 0x16fc21f8385082a 0x1a9c3598a3b01fe 0x16fe00d82110d52 0x1aac31584890d59)))) (q (q (q (w 0x12261c2801b0b7e 0xd4c028813302e5 0xf4c1ed82ff0c0e 0x28ec07f8415087e) (w 0x1a9c35982110d52 0x1aec1c482cd070a 0x296a0b9c01b0912 0xef44ba4385902a)) (q (w 0x1aac1c383db0c0e 0x28ec1c2801b07a6 0x6c0b986a70d66 0xbfc4c944898d76) (w 0x122444589de8b7f 0xd8a244c6bb0d5a 0x1a9c359838b102a 0x264a1c5c01b02e6))) (q (q (w 0x1a7616682ff1446 0x28ec07f84890716 0x1acc10886a90036 0x1aea1c5c1730d4e) (w 0xb94119448993e2 0x1aac1c385930f46 0xfd435685570912 0xe2c21f86bb102a)) (q (w 0x1a9c3598a3b01fe 0x5cc00d82110d52 0x4cc28e86aa8467 0x14041a98085138a) (w 0x1ab451e84bf0602 0x3fc1c5843f102a 0x1a9c35981731476 0x84435482330036))))) (q (q (q (q (w 0x264c172838c8467 0x205420382330d6e 0x1aec2ab838b087e 0x8443548a3b01fe) (w 0x6c0b986a70d66 0x94c35042338d5a 0xe241ed86070d7a 0x14ec35a84870a96)) (q (w 0x8cc35e83bd0d72 0x25fc326438b8036 0x4cc350862b0d5a 0x8cc29e86ab071b) (w 0x3fc1c5843f0812 0x1aa435386b31476 0xe2e0b9801b0422 0x122616689050b7d))) (q (q (w 0x1aac21f84090719 0x28ec07f84890a7a 0xe2c1c486a70d66 0x6c10886a90466) (w 0x167435e401b82e6 0xfc2108c6af02e7 0x51c501423387fa 0x1ab43548133027e)) (q (w 0x240a108c01b0422 0x14c42bb438b81c6 0x12262988574871b 0x13f22dfc3871435) (w 0x6a354c2d9066a 0x165435e417382e6 0x249a358c01b0d7e 0xe244e286ab06c6)))) (q (q (q (w 0x1ac435686b30d4e 0x6c35e859b0d72 0x1a7440a81730d5e 0x1af42cd86b906e2) (w 0x84400d86b30d4e 0xe2635881730d5e 0x1aac171851d06a5 0x205420186ad138a)) (q (w 0xe240a38133087e 0x1abc35386b10d66 0x274a1c4c21102e6 0x1abc35683890a7a) (w 0xdc4338438982e6 0x1abc108801b0712 0x72c2ba401b82e6 0x8461b2837882e7))) (q (q (w 0xe262c7858509e1 0x11a228ec4010ad5 0x161421846718882 0x12d628f84b48d3b) (w 0x1b2a353c12d1359 0x156c36946b18aa2 0x1b4c26f86c68d6b 0x1f160d884b28d6f)) (q (w 0x2002436c19b03b1 0x10ca447c4d909b6 0x6bc13b492f87fa 0x25f621a86cc92eb) (w 0x10d24c4c3cd0d1d 0x112425b498b879a 0x268e1a986c68893 0x1b2a4d4c3cd0db1)))))) (q (q (q (q (q (w 0x135446d49af87f6 0xf1420c843491b7 0x27160d98276936b 0x9da476c54f11d9) (w 0x274e13a89cf846e 0x1b3c008800d0ce5 0x27ee201857893e3 0x268e26c888f1345)) (q (w 0x1792496c52b1259 0x26642f24a0186ba 0x8143504a03840e 0x136436a84e71437) (w 0xc2c26c86d50a06 0x78c2414a27860a 0x1b4429d87bd089e 0x222427084dd0d42))) (q (q (w 0x1b3c36287f50da6 0xc1417f830b059e 0x179251dca270d8e 0x1b143de806f0cee) (w 0xb3c2c683bd0d9e 0x136c3508a270d8e 0x26bc36d8a3b0daa 0x78c2d24a3b85fe)) (q (w 0xef421841e38046 0x169651d858d0b02 0x120c36884e51435 0x140c27e81e3094e) (w 0x1b5a50dc6c7069a 0x193c51dc53b0536 0x1b5426b888f0da2 0x264c2c686cb1436)))) (q (q (q (w 0xf4c30486c90f7a 0x1b1c2d286cd07b6 0xc2c17f8305144e 0x1b3c36282cd059e) (w 0x26444c94305877a 0x1b1c26e86d10a7e 0xf821edc6d309be 0x264a2d2c305028a)) (q (w 0x1b1c29f85a505a6 0x1b4c26e86d109be 0xff44ae43db87b6 0x264600389f08b4b) (w 0x14ac2c38581133d 0x161c2c08564933f 0x4a414d864e9437 0x1b2450d83ff0c5a))) (q (q (w 0x1b344b389270c12 0x12fc36d852b133e 0x1b3c36284b90982 0x1b5c1ed858d077a) (w 0x16041de85448253 0x4a427e84850dae 0x87c52f45458db2 0x1b6c4828363102a)) (q (w 0x1b1436c81290a8a 0x4a61ed83050d9e 0x1b2a2a2c47703d1 0x62c0f441298252) (w 0x8944f882010a06 0x130c25384ab0a4e 0x19cc1d2839d124a 0xc7418f807b05b2))))) (q (q (q (q (w 0x1b3c362834d06a6 0x1b1c1ed8129060a 0x1b4427286a109c6 0x15e2094c1290a76) (w 0xf243634225851a 0x24744c844a789b2 0x15dc51c84ab0532 0xff436d862d1296)) (q (w 0xe941d186cf07f6 0x19dc36642998d96 0xe1c4f1860912ce 0x179429f86d90d92) (w 0xd4c4d1806f0c9e 0x16341de84a70d96 0x14ec36b84db0d42 0x135c36884d90d8e))) (q (q (w 0x1b3c1ed81290daa 0x19c0f641298d8a 0x16342c089b887b7 0xdd436686cb06ae) (w 0xef409484d90daa 0x129c1b186da894f 0x1b14367879f0a76 0x136436a84e30da2)) (q (w 0xef44dc44a78252 0x1b6c1ab858d0b02 0xe9426c86d51042 0x1e7c18284a705b2) (w 0x129e36286cf0252 0x129c4b3c43d0d99 0x9d2253c1290d96 0x160421a499f835e)))) (q (q (q (w 0x268e1de83570b1a 0x4a44dcc3710d9a 0x10b24f1c4a70d8e 0x16342c083bd0532) (w 0x1a841aa812906ae 0x1b5444787bd09b6 0x1b1c36286cf13c6 0xa660948967094e)) (q (w 0x1b243048a3b0da1 0x1b541e783d909ae 0x16341de837101fe 0x1b1c36286cf0252) (w 0xa6614c864f094e 0xa6436689a30251 0xf6622b86c08533 0x7b214cc2990d95))) (q (q (w 0x7ec0f5442d89f6 0x13544dc86d4894f 0x1b4c26f86c70252 0x11dc21641298532) (w 0x10b603a83548533 0x1b5a3dec39d0729 0x12040f6488f948e 0x24740bf81ee92cf)) (q (w 0x278e11b85769373 0x1b2a4f8c48103dd 0x223a513c6d7148e 0xb6c2c683bd0a76) (w 0xb6c1de8a46911f 0x28e6364858d0252 0x1b541b484c11249 0x28ee36786d109ae)))))))) (q (q (q (q (q (q (q (w 0x1b2416d85cf144d 0xffc31645cf85d6 0x14ac3658a1b0272 0x1b641ee83e10dae) (w 0x12e426286db0a76 0xc74169858d0b9e 0xef41828a3b05d6 0x12ac0f743dd8252)) (q (w 0x1b5c51c86ca8b9f 0x10c250dc129076a 0xef41fd858d0b02 0x135c36a89050db6) (w 0x1b2c50d853b0da2 0x289e1ee86c50d9e 0x217c1a5802b0b9d 0x249c1b882f7124a))) (q (q (w 0x1a8426b86d50252 0x286c29d86d109ca 0x1b14367830507ba 0xf7451386cc87bb) (w 0x173e28387d687bb 0x1b2224dc49b0acd 0x137436882eb111e 0x1b2c09483dd0da6)) (q (w 0x223e10381ec87bb 0x16041de8a030a05 0x1a8426c86d50b1a 0x268c1ee86c709ce) (w 0x138c368812908ea 0x13f24d1c3dd0d8e 0x268c3668475087a 0x138c36884d90daa)))) (q (q (q (w 0x280e09483dd0d8e 0xac50dc20503d9 0x130449382f3004a 0x1a844d186cd1406) (w 0x136427386d30daa 0x4a41ee86c709be 0x4a636786c5060a 0x1502182c07d06a5)) (q (w 0xc921eec44b0a4e 0xc141aa89a38656 0x289e1ae888c9407 0xc8a51cc22304e1) (w 0x28ee25b84b1065e 0xf7e1ef82cf07c5 0x9ca1f1c6cf1321 0x1bc0f64991844e))) (q (q (w 0x2966240817e94af 0x7a252dc18b02fd 0xa041f14a6982ee 0x2741384a6b8506) (w 0xd743664a6d84ea 0x1ac5004a6f8bca 0x1792400c6a11002 0xfc2500c6d506be)) (q (w 0x95c1f14a71862e 0x108c08c4a7384aa 0xe8429c4a7581c6 0x154c0d243a18a32) (w 0x8c42dc85d3029a 0x14660d084a0834b 0x12822dcc36f0699 0x8ec11645d38972))))) (q (q (q (q (w 0x29e646d876a94ef 0xd4a53dc09902a9 0x110c23649a39346 0x6b45104a7d8ece) (w 0x10de1e6843694ff 0x92a540c52b088d 0x5440f74a8382de 0xafc49f4a8582a6)) (q (w 0xbac49f4a87857a 0x7ac0c3804902fe 0x202a544c07d03da 0x11aa545c0c30182) (w 0x293c2574a8d85b6 0xd942f64a4f896e 0x2a4616d846c951f 0x15dc2ba8335081d))) (q (q (w 0x2a5619883809527 0x11aa54bc1f103ad 0x82c522446b82e2 0x2a6e22184689533) (w 0x32254ec4bb0945 0x1d8254fc0030016 0xc041a94aa182e2 0x23d2551c36f132e)) (q (w 0x1e444e48f58162 0x2a9e1728814954b 0x12da554c30110bd 0x177a555c4b1065e) (w 0x17aa556c05900be 0x2ab6556865700aa 0x2abe15482a50c9d 0x1b32558c05f0235)))) (q (q (q (w 0x167c4f04aa19542 0x199c070864293c3 0x130c2584ab38de2 0x16442c58232956b) (w 0x3400385c48467 0x7e40034ab78ef2 0x7e43f14ab983fa 0x54c0f44abb83fa)) (q (w 0x5440b6800d000e 0x204255ec00d000e 0x2afe375800d000e 0x2b0600680071015) (w 0x2b0e372829f0d95 0x27ca403c8070c9d 0x162c1f849f3854a 0x2b1e18b8ac58b22))) (q (q (w 0x198255ec16d1579 0x6b400681eb00e2 0x2b2e09686609593 0x114455e4acd800e) (w 0xf8c1538acd1592 0x1144565801088a3 0x1702228c3e3054e 0x7a4011803f14da)) (q (w 0x16142194ac983d6 0x2b2413a4acb8b22 0x27fa566c1a71593 0x27fe0f581e9007e) (w 0x2b3e15386c5034e 0x2b3a568c38712b9 0x2b3413a81a714da 0x114414181a7025a)))))) (q (q (q (q (q (w 0x1a9a228c25704aa 0x1144353c12d155e 0xa9c15186c088a3 0x2afe0088abe959f) (w 0x1144567812d100d 0x2b4e18b823288a3 0x11424d6caaf1359 0x3e413a4451855e)) (q (w 0x2b3e567880695ab 0x2af256bca6d13fd 0x2b5c13a4abd8022 0x2af456cc1a715af) (w 0x144a56dc6550cc2 0xe7c1cb4513870e 0x1c00685c095bb 0x23943314adf8cc2))) (q (q (w 0x19840088ade95c3 0x15d41d3853895bf 0x151a572c57915c7 0x151a573c669033e) (w 0x16144724ae98b0a 0x2bae0fd89fe91cb 0x13fc2818333118d 0x2bbe07b812295db)) (q (w 0x1dc0af4af1816e 0xd742194af380e2 0x163c1ae833e95eb 0x28b4258433f8b22) (w 0x121c3384a2d8b16 0x2bde11e82708ce3 0x2be60c6818703d1 0xa2c2638ae3143d)))) (q (q (q (w 0xd0e18b834295c7 0xe5257dc28b146d 0x1a1c29c4afd873e 0x2bfe03b81228d0f) (w 0x2c060d3891b04e9 0x2bda581c3fd15e9 0x1a1c29b4af7846a 0xd741b287308d0f)) (q (w 0xfec1fe8648960b 0x18bc56986e4960f 0x3e4584c6ef0dc2 0x3dc5844b0b81b6) (w 0x2b4c41d4b0981b6 0x175c33e85d11022 0x2c2606d8b0b1612 0x1b9c07c80f7101d))) (q (q (w 0x2c362c886769617 0x2c3e32383cd0c01 0x2c463ac83cd0c29 0x140a589c3cd131d) (w 0x16144cc4b1591ae 0x2c661e68b178b22 0x1b8258dc6770de1 0xd741bc49999332)) (q (w 0x1b9c1fe862e963b 0x2c861fe862c963f 0x2b0a591c4bf09fd 0x49c3168585131e) (w 0x1b6409986cd079a 0x164414f84510c12 0x1dc0c3817e964b 0x2662593c1eb03d2))))) (q (q (q (q (w 0x27cc2c8858500fa 0x226c37b4999879a 0x220c00181bb097e 0x26640f6818702fe) (w 0x1bb44b186f1164e 0x161429e853f0de6 0x27cc375889f049a 0x182c37a83cd0d82)) (q (w 0x2c6a44dc451164a 0x27cc2c8889b040a 0x182c37a83cd0d82 0x1b9a44dc451164a) (w 0x2c9444d89998266 0x27ce09885e69137 0x5244dcb251136 0x2c6e03b806b00e2))) (q (q (w 0x7aa592c1310029 0x30c59281ad055e 0x17f2592cb1b1136 0xff42c88585132a) (w 0x17c42f780f10bba 0x114409881330bb6 0x226c58d8b250246 0x16442c2898e9637)) (q (w 0x17c42fe83cd0bde 0x176c09381330bba 0x3dc060812300d6 0x2c6e44d84511636) (w 0x9ca57fc0c315fd 0xcfc3994b258556 0x1d62593c7570ece 0x162c4b586151632)))) (q (q (q (w 0x18d2594c4510b1e 0x18443448b2b9626 0x16442c28b290e6a 0x25ac3a6468988a2) (w 0x162c22186890e4e 0x1a260288b270b1e 0x1d44396833f0ec1 0x1a2629f80510d12)) (q (w 0x1d8c4b5c35d1315 0x1a24397878d0c3a 0x11442c885850266 0x66c58d81d1021e) (w 0x1f9403e889b035e 0x54c0608123164a 0x1a2644d81ad15fe 0x16140998b030e09))) (q (q (w 0x2a1c37d86330b22 0x2c6c3448b278e02 0x1d544b187588d13 0x93430a874d0ea2) (w 0x1d4c58187629653 0x16442c2872f0c82 0x2b4c587888c9607 0x1d82446c58506ba)) (q (w 0x22362c7888d14fa 0x1d5c44184430ba5 0x163c2c587511652 0x2cac39345d388a2) (w 0x174c44687350c22 0x11442c885851606 0x1c9c59587248ba7 0x16442c287350c22))))))) (q (q (q (q (q (q (w 0x25cc310488d88a2 0x161422184630ece 0x1d82231c451049a 0x1a0c231863f15a6) (w 0x163c2c58317094a 0x118e29f853d0756 0x18543a6896b0eb1 0x16442c2888d08c6)) (q (w 0xc544ae446388a2 0x1e2c1fe82dd0466 0x19043a987630efe 0x118c34887710e5e) (w 0x14fc29e80170b16 0x964501816b0ba6 0x7b40b781870056 0x2c6c228853d0a7e))) (q (q (w 0x226c0d781ad0336 0x5c5938152802f 0x48407b82af0266 0x6b458d868901b6) (w 0x9d200bc1271136 0xabc15581eb0242 0x9ca00bc89b002e 0xd0c3a642dd845a)) (q (w 0x16442c787630e4e 0xb7646582dc862b 0xd0e35682a50d95 0x118e35782a50d99) (w 0x1d6a252c4011329 0x174e58386390802 0x17ea0c9c1930e65 0x1522341c5ff0a56)))) (q (q (q (w 0x2c4c35e46898b0a 0x16442c286070c56 0x26a44c7488d88a2 0x223415286090c5a) (w 0x16442c284630686 0x4cc093801708a2 0x1b5415286b8802f 0x1b2415286aa911b)) (q (w 0xf142c8869c9137 0x114415286070d3b 0x5c44d813308c6 0x263e1fe834292d7) (w 0x49c152862b12d6 0x10c24b5c13308c6 0x1614093862d131e 0x118c4b58609078a))) (q (q (w 0x5c44d85910266 0x14fc368496b88a2 0x2c0e02c85e494fb 0x2c1e2f182a50bc9) (w 0x6bc589c335099d 0x9ba58dc5770aea 0x7f400882810442 0x1702593c1e103f2)) (q (w 0xf8a594c673054e 0x28ea595cadf054e 0x6bc25b4a3b835e 0x2cbe29d83dc965b) (w 0x25262c785851291 0x2cc622784830a81 0x105616682cf0829 0x1b32449c5d31125))))) (q (q (q (q (w 0x199a599c65d054e 0x1a2259ac6d5054e 0x19ac33483cd033e 0x23964728b34966f) (w 0x196259cc3ff0d95 0x112a59dc53d1186 0x29b429381af0a76 0x112e0098991013e)) (q (w 0x26462ba8b130aed 0x16142524b13847e 0x6bc57644a58b22 0x14f457e4b3d83d2) (w 0x5e40f64b3f8a4e 0x2b7c0ba83da9683 0x19540d381ad02a6 0x19c030815087b7))) (q (q (w 0x19541ed81eb03d2 0x8401381ec87b7 0x8040fd8ade9687 0xcc440a840e968b) (w 0x13ca5a3c3a7081a 0xb4c1bf4b4989b6 0x19b42a8865a9697 0x7b402081ba969b)) (q (w 0x61c0b08af9169f 0xa1c1584b51831a 0x19a42ab865a96a7 0x2d5e2ce87e096ab) (w 0x286625f8a191041 0x2d1e2ba8b470af1 0x16c25acc3870cb1 0x196a5adc4cb0416)))) (q (q (q (w 0xa545a34b5d867e 0x132c330865516b6 0x275e2af89d696b7 0x10fa5afc8651195) (w 0x12fc2ba4b6191ae 0x2d9655681d896c7 0x196a5b3c3730291 0x112c0dc4b698ab6)) (q (w 0x9c4139804501f6 0x23ac0dc4b6b8446 0x12fc1388273008a 0x21244d64b6d8aea) (w 0xc5c32d4b6f846a 0x2dce293866896e3 0x13a42b087f116d9 0x266c2bb4b6d8aee))) (q (q (w 0x19741e688570512 0xb624cdc66b0c06 0x2db44cd437b86f6 0x165c49e499b8512) (w 0x2db61fd865a927b 0x19b25adcb5b0a01 0x1e6a5bac6510aa6 0x2dde42a876b0b3a)) (q (w 0x2de637a83c70c15 0x26a45bdc1330d99 0x18225bec609159e 0x2df25bfc6d9078e) (w 0x12525bec29f04b6 0xf1c2ea4b81860e 0xf1c30b4b838c0a 0xf143b44b858786)))))) (q (q (q (q (q (w 0x184a5c3cb850c46 0x180a5c4c73b079a 0x2e243a44b8b879a 0xff44eb4b8d970e) (w 0x18441e2872293af 0x18841e28766971f 0x7e414a82b09723 0x2e5602081e89727)) (q (w 0x201a5bec12d16f9 0x201e12d8b7d0546 0x4dc2ef82110c4d 0x6c43f642118282) (w 0x2df65ca81ec8fdb 0x2e56107820b15bd 0x7b25cbc53b0cd1 0x2a125ccc1910316))) (q (q (w 0xb345514b9b8182 0xb3419287a09547 0xa9c0998664973b 0x2e86038887a973f) (w 0x2c225d1c0f90245 0x2a1c09180f11476 0x2e8c0a8880f02ae 0x2bbe099825b15de)) (q (w 0x2af2584c2df10c5 0x2e8e22c85d902ee 0x2e960a88a870cf9 0x9cc13a81ad14f5) (w 0x16d62da85c8974f 0x1726107820b07c5 0x2ea6104820d07c5 0x2eae13d80e104c5)))) (q (q (q (w 0x164a5d6c05f0d8d 0x14cc16c4baf89c2 0x1f7627087dc9763 0x1132227c2c3089d) (w 0x72c22a444d88b2 0x2b7604f8adc88ab 0x2962268c45d09a1 0x2e145c44a598056)) (q (w 0x236e2cb88da970b 0x6923f1c0110fc5 0x165441841a58a12 0x23b62cb88ec9063) (w 0x1a2a5c4c41f0255 0x10844b4468b88b2 0x285e2118a1692d3 0x1f624f2c55113c9))) (q (q (w 0x109c4e547d98846 0x10162cf84049397 0x1462571c16715c5 0x162c4ac45198aba) (w 0x25be20c896e92b3 0x2a2245cc5551171 0x16542c94a898006 0x26ce21489b29767)) (q (w 0xfca4c6c2c71319 0x105c21943f3883e 0xa6e211829a976b 0xeb2213c4271421) (w 0x167421a4a11884a 0x8462cf8210976f 0x10c20e0c58d0381 0x140654bb9882e))))) (q (q (q (q (w 0x12419140c7818e 0x1f8a065c4af0962 0x154450b47e382da 0xa8e15187d8942f) (w 0x272a3ecc41f148d 0x106c2024a47854e 0x89e113844a880b 0x22e2225c4e10a31)) (q (w 0x106c4f045198b36 0x22e60058a7e8837 0x2eca4f0c23716dd 0x10844bb4a7f8a9a) (w 0x26ce26c89b292ef 0x26325b7c59906f1 0x1f4501498d859a 0x107e20f85be9407))) (q (q (w 0x702108c12d0421 0x71c26741c18b02 0x2ca40ba88868b7f 0x9d458081ad0fc6) (w 0x8fc1584887935a 0x69c0ef83e31777 0x2ef60bb8a6b14da 0x2efe23e85250f61)) (q (w 0x27ba5e0c89f1489 0x11c19249ef8a36 0x2afe3758abe9787 0x25f24d8c4d71361) (w 0x201c2c885850266 0xbac4dc4807853e 0x2f1644f82b092fb 0x201e12d8807159d)))) (q (q (q (w 0x179436a836516f5 0x7b45e3c203040a 0x80c1028a009793 0xa845e486a09403) (w 0x201c14f825b159e 0x4c40998a6e9793 0x201c14f825b159e 0x17941b286cc94df)) (q (w 0x140c36a81310266 0x201c1ab83530bc2 0x2b3c14f8a6f0d8e 0x2b3c5e38bc904b6) (w 0xa7c15086a104b6 0x20045bd4a6f900e 0x96c567880714de 0x268214fc29f0542))) (w 0x17fa150c5910b0a 0x18d2400c73706ba 0x403c5dd06ba 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,118209916428351),(13,95663820357678),(41,1835103),(50,1008924522420543584),(57,8892375592454631850127),(94,3210012722792375926809),(95,1080994218402029740),(99,117658348617879),(101,1062978719843991756),(105,3246739559059535568903),(119,8264825944947636494359),(126,102265185861787),(127,8412728724089973891266),(148,14563532854),(149,4243174525351855054870),(165,10994736874783114616842),(166,11289920815357093109778),(167,194621209395299),(168,873790146729820294),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,14315123789751604543522),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,107214464712872),(185,1139544858761240749),(189,95668787273862),(190,313095504809186272934324138565507451306119),(191,126455112851590),(192,72846488503903778604712080),(201,9298248997517256466510),(207,1134993975368638494),(209,1085491220020134095),(210,14905523218638552064018),(218,837765199746654346),(219,1053944579064430763),(220,1053937981860438154),(221,1053944578930204810),(222,1053944579064422538),(224,2535603294400293739227754827317336),(237,4340792216068984735397028978540558),(241,11879637135),(249,1135024761694109782),(264,5645266698637461405726),(268,1008893734148317239),(270,129207784038539),(271,8892393618398818992328),(274,1139540462862295197),(275,9003105586046356021395),(276,36875595084923220812709919),(277,133053390684339),(278,133052988022930),(279,133053390676114),(281,3579078218551902052378),(288,1139543762471190740),(332,8892380109248801398926),(333,4243161012903637934105),(335,516155),(336,563003285641355293),(337,50031738740750),(354,14794739153262386675778),(366,8929070911222122234002),(368,12027736546106405347334),(376,1035945575865450695),(377,963883583378350214),(378,596757225119620152176533700742),(379,69521130771167260737863874),(386,936862535235526815),(390,537330963343554408828233695367),(394,70730425516595133094027278),(396,391845605254864921),(397,12175328513094859710474),(400,128656686547147),(401,113263389532298),(402,128656552321162),(403,128656686538890),(404,35365323348697714247786518),(415,32342344752912631104413710),(417,11677679679),(418,1058459725644046478),(428,132506990485703),(433,1139543762806735053),(437,9298244509318241714379),(444,4722929486155689361437),(445,72846193301957052991029393),(450,626470808561485763231843156162),(452,508966136889991216),(453,3357663239872641736721),(454,1139544311153000629),(458,117661972979858),(459,133055135768722),(460,102816283861146),(464,16443400372),(476,963857737203523639),(484,1058460275534569670),(485,8892357580805304344770),(488,8412692696941886718105),(491,9039481125597648617564),(492,837719562094108694),(493,463043982848657011876903919646),(494,73753109108664451861070002),(495,123159866687640),(497,98967590600758),(505,4501415429385480650778),(507,329429224696597639594661628985422627602575),(514,62128917282895),(518,9335079443521531822237),(520,138553499295900),(521,783705503623798799),(522,138553297805468),(525,62128917250127),(526,436879402505281550),(527,517964540790104138),(531,391847254522273806),(534,932356186829086859),(539,4464621025928092524561),(546,194620672491619),(547,544999333096251417),(548,1094503917571096746),(549,486447590205251631),(550,1859799),(551,16242262243),(552,12416393279),(554,130307833077937),(555,50031738740758),(561,123156980039743),(563,623994626214575619725585899720),(565,4058752127206894788655),(580,1139544312226742453),(584,131957033582760),(585,128108541313192),(586,131957033337000),(589,316950433490448340107867422763),(590,21270183535851543102898591488895836242),(594,4612231007312841777177),(595,1085463729074946190),(602,74055672631994578025996458),(606,1058442130840871051),(614,1135039063399416012),(615,1080994218401956012),(616,1135037413930541228),(617,1135039063399170220),(629,1085485721589465289),(630,626471412470542826792909865040),(631,38690090848701209583083568),(647,4501528034770401583191),(649,4501528034769931788338),(652,4612231017211802509404),(654,38690238463185095655653405),(656,16443400371),(657,129207784521837),(662,4612122917623988445215),(666,138554908754132),(667,138554908754100),(668,134706416484532),(673,316950433490470847659435851833),(674,1049465718582927530),(720,554643081245540164553937305622),(721,1139543212648317098),(722,4501442453182267760666),(723,15089733908562725388294),(724,15089887040847405711394),(727,3318037),(728,132506990485680),(729,102816686686381),(730,2711851),(731,3186995),(732,1085481323207401670),(733,80273610948675),(734,132506990739625),(735,1080994218401956011),(736,711649014735487006),(737,1035908187906162790),(738,1089951383434608754),(740,132503232192566),(741,1080944184179867760),(743,124807925784691),(744,702641815480746012),(745,138548934877277),(746,80273610948728),(747,1053922586415644778),(748,15705358563),(752,15637995687),(770,684627416971264024),(788,1139513522478481561),(805,47832447049754),(815,14351864145614343323654),(823,4612235519711716819006),(824,8375366807148838051878),(825,80273610948662),(827,508960090515767313),(828,414381198463688735),(829,963857739552661584),(830,927821796849270862),(832,963869287847886934),(833,9298248963432396005392),(835,1103514965451964596),(836,544999332492337208),(837,1090000867430719627),(839,68725987041368),(841,396364600662482975),(843,4612181467718820020255),(845,133053592002706),(846,436899747228803097),(847,1135006073687965820),(851,11678195775),(852,596757225045801650684908077250),(856,8389615670),(858,128651115585590),(859,128656685785142),(899,85221748457502),(916,5276264235128024588330),(942,3800308533151081578543),(974,126457662546031),(975,1026942225639678146),(976,113813011112078),(977,131956831797359),(978,33247747651866065744683025),(979,4058747620858488348719),(980,1035951069798907993),(981,1080987066072694873),(982,6420237140058287759494),(983,8264979067335235330075),(984,16242229475),(985,1035930175721955355),(986,8855473062466563088465),(987,8855148803293056737310),(988,4722915984153504366654),(989,15839617219),(990,119311374639250),(991,8744783628215627874498),(992,1058448728514674830),(993,33249260347934903160397866),(994,1062978718233125003),(995,1080949679992873053),(996,846779546229530771),(997,8670739917045080899614),(998,842274846687830140),(999,15704998011),(1000,131956831281259),(1001,623994626214575619725585907912),(1002,15503130710),(1003,133056142303399),(1004,517963990832963654),(1005,1049409090042396728),(1006,3947882487389555646478),(1007,460566288716981280709896552462),(1008,4722911471757179936848),(1009,1026919683100868776),(1010,8965991420966902775942),(1011,932354531118497878),(1012,4722861937658837033022),(1013,4464621029226829250616),(1014,1062978716488294539),(1015,3468267139272943017998),(1016,68010231755542662560481310),(1017,139104596893867),(1018,1139543212648366288),(1019,1085497268139466959),(1020,1139543212648317130),(1021,1085489020191482032),(1022,1139513522008596634),(1023,963850593868234838),(1024,9298086833846011830353),(1025,436866208030179342),(1026,14362591327),(1027,7600761199081552486428),(1028,138550948356154),(1029,80273610948698),(1030,1134987379708313724),(1031,1008886590141939808),(1032,837749804301860922),(1033,1040449725382910154),(1034,9335079445721964413122),(1035,139104597278907),(1036,6530723924975274524752),(1037,4501523521823851372599),(1038,4340945734234271566198495974178830),(1039,67705712395414326200385558),(1040,1139544862318485724),(1041,16980418780),(1042,963857192078991494),(1043,123159664336950),(1044,7896057741189812011054),(1045,265742617940377622),(1046,1135006074023149614),(1047,932341891634380959),(1048,563016481593065532),(1049,14315123807345938333762),(1050,544965794837291033),(1051,16980418748),(1052,139100771729562),(1053,842260551895662682),(1054,1058448728581857446),(1055,788217356300238987),(1056,842269348257251467),(1057,114363102478471),(1058,1062978718233223343),(1059,932341340804694166),(1060,132503769120943),(1061,576514084792098896),(1062,8302030243594234626102),(1063,1134993976173994014),(1064,252231819058208790),(1065,9335137992517120303182),(1066,15033442429),(1067,123155906568222),(1068,16107962497),(1069,15033442358),(1070,62871780463815627174445190),(1071,1035945575462789254),(1072,131956831969391),(1073,436897548205604886),(1074,1053937981860438171),(1075,1080992564033478686),(1076,1035941174596984862),(1077,1053955573106466846),(1078,6309281903255759478798),(1079,10604183647),(1080,132506990542993),(1081,1035945575864721494),(1082,8634085096041432768608),(1083,1008892084880662555),(1084,126458870636646),(1085,842269899086741643),(1086,932347939015483531),(1087,4058499894839288782862),(1088,1085481871218122919),(1089,8892393619499202773160),(1090,131957099716711),(1091,37886811435919571851059116227704242239),(1092,132505715417264),(1093,131957100232815),(1094,131953073193023),(1095,1085463728604979342),(1096,1053965469784858720),(1097,138553498763357),(1098,129206173802669),(1099,1135039063399211180),(1100,1080987070167130256),(1101,117659421818943),(1102,1040445877024571527),(1103,12416557208),(1104,4722911482202070384665),(1105,36876480528639309231087642),(1106,1085497268072218825),(1107,4722911482202137485337),(1108,8707908161061572706400),(1109,76171219020309195453202601),(1110,38690090848701209583083600),(1111,8744333213820420489264),(1112,4243030392569445408806),(1113,118761685803158),(1114,126449877377063),(1115,4722911482202741473305),(1116,1089973925906169995),(1117,4501528034770401321015),(1118,38690238463189493702164509),(1119,968387732895285383),(1120,38689795687284129957011473),(1121,4722911475605000618009),(1122,131949046661206),(1123,1135037413930401964),(1124,7651246166),(1125,102816753819802),(1126,896313094615187591),(1127,1103452285570973752),(1128,8053899350),(1129,932336942758183047),(1130,16308437078),(1131,8892357587952331268290),(1132,8053997654),(1133,563012083009585200),(1134,7651115062),(1135,134706416525492),(1136,8486466158039661658246),(1137,806178421851078678),(1138,72541378893004376199651384),(1139,55617081532716367766978652),(1140,4722911482202741465113),(1141,132506722107567),(1142,563012083009683516),(1143,936862532081139847),(1144,4612235524110098776114),(1145,36876480528639309231087658),(1146,4464503913093844484121),(1147,435807789572486786967824457754),(1148,8633913992245169733770),(1149,806178421918326806),(1150,139100771664026),(1151,9298244482926741102748),(1152,837765196256469035),(1153,355818457503318033),(1154,76473450479740094625972418),(1155,33249260347934903160397838),(1156,33249260347934903093248014),(1157,252231819058208793),(1158,1058448728581857422),(1159,129207784136843),(1160,139100771729578),(1161,38690090862213657396699161),(1162,56826413405905891104096402),(1163,4243030392569445408790),(1164,139104060407989),(1165,103915594293390),(1166,96218677321870),(1167,7969961829222340280455),(1168,936862535503962271),(1169,8634116676221453066444),(1170,8892393619499203035336),(1171,8412728726839155589314),(1172,1085497267669557424),(1173,564568667924532548025408045206),(1174,71633577741666679998275676),(1175,4722803383716654219293),(1176,4722929499351238377528),(1177,33248374904215516744073233),(1178,4058752127208773836847),(1179,4501528034769327579191),(1180,833200019615399958),(1181,1058442130840731787),(1182,4612194985665601798224),(1183,932356186829086879),(1184,1085491219147604166),(1185,1103452285570842680),(1186,38690090848701209247350832),(1187,102815948423322),(1188,4169450592853052227601),(1189,139104060383445),(1190,596749969572003696644192960572),(1191,963856087936098331),(1192,391843957598208031),(1193,38690238463185095253000221),(1194,3468267139272943026201),(1195,131949650640955),(1196,67622045696022),(1197,391847254522282009),(1198,4501442453732627988506),(1199,4612235518061576962110),(1200,423370802646433814),(1201,4464621029226963206169),(1202,36875595084923771172569119),(1203,1040440927142142094),(1204,3948017612972643049501),(1205,101716503814207),(1206,134702725243050),(1207,436896997308817433),(1208,423370802646458390),(1209,4722911475605671706649),(1210,1058448728716075162),(1211,576519582283063358),(1212,114363102093451),(1213,4722915973706533027887),(1214,64987400652645378418655366),(1215,409875398537764893),(1216,130307229155533),(1217,76473450457222095885148360),(1218,3468397747510427492374),(1219,3468343704314898989073),(1220,563016480385097753),(1221,4722911471757179879449),(1222,76473487400253687496032457),(1223,783679667718053917),(1224,9335151511563211866284),(1225,1053956675907190982),(1226,4722911471757179977753),(1227,9298244509318241714380),(1228,102265252479034),(1229,2821376423251938018437531627757795620080566302),(1230,3800452665933491200022),(1231,1058449279075868826),(1232,4722929486155689426973),(1233,8634008583232654786698),(1234,1139543212648112327),(1235,9335151511563212128460),(1236,53332287078425),(1237,4722929493302514794555),(1238,11678236735),(1239,68725987057718),(1240,544997684231815238),(1241,508950193568473105),(1242,576514084456497177),(1243,941322697374941276),(1244,1035924132972314758),(1245,810743601982406702),(1246,3357699268669660700697),(1247,4722929493302515032126),(1248,3468397730467862986766),(1249,8929066403223441719442),(1250,1058448728715903115),(1251,1085491219147604103),(1252,139104060407995),(1253,391847256132935694),(1254,5719040153687721467978),(1255,851283146058317978),(1256,4722861937658836795451),(1257,102816485294234),(1258,544999334170386520),(1259,3579091738697908314141),(1260,833236307928842344),(1261,579425459516329135913662243016),(1262,123706735583278),(1263,4722884457306241327166),(1264,1085467028012384319),(1265,1139544860908757171),(1266,4612095880082298912797),(1267,4722911482202070376473),(1268,8744553898448700424272),(1269,72846488287688108356124764),(1270,3468402267055859392541),(1271,16443408563),(1272,1040440927074992270),(1273,102265252167696),(1274,4612231017211802476632),(1275,6309335946452093329458),(1276,1085496717980852429),(1277,1139540463198052540),(1278,1139544312227045589),(1279,7158129430352400441490),(1280,797233346748473398),(1281,8634008580482332352650),(1282,4722884457307113766974),(1283,1103515515208163498),(1284,113813011087375),(1285,596758131887771846590951170242),(1286,9297942706013082640430),(1287,36874525164759745867014173),(1288,396364601467985990),(1289,85217990074399),(1290,1085496718383251629),(1291,562999986703556637),(1292,1139543212648267957),(1293,132502896558222),(1294,1062978719844114637),(1295,1139539913106481325),(1296,1089973925570625682),(1297,1139543212648243401),(1298,409875398806396959),(1299,576514084523597841),(1300,4722929499351238410332),(1301,1103485275349622938),(1302,71335294092653480842354738),(1303,4464621029226963197977),(1304,76171182131347189529133243),(1305,129205167038618),(1306,1085491220020134089),(1307,1089974476467503274),(1308,1094478076094881962),(1309,8670987641421523443850),(1310,626470506330048875623198916802),(1311,1139544862049927341),(1312,139104597016685),(1313,1139544862318100653),(1314,102816686669997),(1315,47832447049742),(1316,69521241478653850850771138),(1317,8634044614779057307849),(1318,71032804572534009650282690),(1319,8670987639222433071242),(1320,1139544861915447469),(1321,4722875442960161013777),(1322,132506990731433),(1323,932341891634348177),(1324,13356040359),(1325,128108541042822),(1326,1058470171206344843),(1327,9335137998014879834326),(1328,64383048328715367900954771),(1329,1094477525197996179),(1330,1008927826257715356),(1331,1139544860439052445),(1332,1040428282691272873),(1333,103916399558710),(1334,103366643761299),(1336,36876185524866912287842330),(1337,101716369547318),(1338,409861653031788558),(1339,134706416214162),(1340,623989484368605526240795426864),(1341,873796744135131270),(1342,14429241398),(1343,4612231017211601076286),(1344,4612231017210728341529),(1345,752135226322731030),(1346,7158124910807975280774),(1347,113812541137055),(1348,64987400589595533726965899),(1349,968361341193633882),(1350,896276805966422054),(1351,7895855044022946676817),(1352,896276805899272230),(1353,9335151502765642449052),(1354,8855446083207178027152),(1355,6530642832140206948390),(1356,132503702012077),(1357,4243246591743059877926),(1358,37783433377478385053810730),(1359,117657945956491),(1360,1035951066040360999),(1361,9298244509316563935374),(1362,1040445877024710791),(1363,626467483757213892971438072002),(1364,1049465171377447046),(1365,129207784546474),(1366,927828394320977935),(1367,10603716655),(1368,3468343704315972804630),(1369,8855274911783164182555),(1370,1085496717980573866),(1371,8929034874177625145458),(1372,1026919682966675591),(1373,68915929865480813361356946),(1374,8412526042313250930856),(1375,837768498281513018),(1376,8412526040113757700186),(1377,12482986047),(1378,414381198463721498),(1379,3948017612972643311642),(1380,56826413396900891677933598),(1381,53332488618047),(1382,56826413396900891879260190),(1383,12483543103),(1384,36876480686282890522845210),(1385,32342344752912631104512026),(1386,846779545692659851),(1387,7158183480145401471146),(1388,7158183480145401471149),(1389,465521978694990563564387024926),(1390,133055739748507),(1391,810742502202261534),(1392,569500175364061186509813252126),(1393,1139543762403811501),(1394,1139543762470928564),(1395,623994925641665998186183327774),(1396,544999333566079032),(1397,72844938756707061037490322),(1398,9298244509318241452204),(1399,463042471359269038271310643263),(1400,842260551761551502),(1401,7158151948349799022735),(1402,4722803383716721319953),(1403,102816753819818),(1404,101716571013289),(1405,9335142475223274987690),(1406,121510397894802),(1407,968370137823658119),(1408,842269349196808334),(1409,648561780674912271),(1410,1080977166776803345),(1411,95667175809040),(1412,3800466176732373311510),(1413,8264857502583775559738),(1414,508960090112909329),(1415,702645111263797276),(1416,83569394008153),(1417,76473413581726355199271084),(1418,72846340947976033335263408),(1419,436897547668676625),(1420,4464548958436503789585),(1421,626471413208682846405227020459),(1422,38690238350587407181783057),(1423,8264979100320718872634),(1424,702614874425614390),(1425,1139543212648366256),(1426,102816753795226),(1427,68915671597550781978534031),(1428,711649014735487039),(1429,810742502202261567),(1430,1058470170803527855),(1431,73753441168072177142481074),(1432,73148646207864335723151526),(1433,123155906297919),(1434,131951999451199),(1435,623994925641526354708676198425),(1436,68725718302749),(1437,601686616385481067056295297049),(1438,623994626140594960057253593254),(1439,9003105606939358675090),(1440,1040428282691043463),(1441,96768768532615),(1442,8892141388779454971934),(1443,76473265980763713637466300),(1444,4722875446807511826479),(1445,8265100726655300206736),(1446,138549069307934),(1447,70729023428980979902275750),(1448,1053944579802652841),(1449,139100771778736),(1450,133051511169054),(1451,544988887534723152),(1452,7895918095516838813726),(1453,76473450484215103997853726),(1454,391221394758879027505391607822),(1455,70729060363004822636822699),(1456,72846193360509896266252482),(1457,1139544862318485692),(1458,510079054068609174386283765802),(1459,72846045714492561833558168),(1460,86869673861150),(1461,4949509652879197543756899464495260),(1462,711637467111596062),(1463,563003286044147741),(1464,711627570298839070),(1465,73752813870667485261217822),(1466,1135009371282956318),(1467,16913268865),(1468,837753099548024890),(1470,96768768655499),(1471,83568857112630),(1472,131957033410728),(1473,5608467799828595417175),(1474,1008923974476701785),(1475,123155503587415),(1476,517963990832963606),(1477,5829855740962542395422),(1478,123159664853081),(1479,7896134288640320413774),(1480,8929233021562488823895),(1481,139100570378413),(1482,1085466478122352670),(1483,127004197142558),(1484,128104850071694),(1485,532372856252041408883350126726),(1486,1053956125748215946),(1487,1053966014976876599),(1488,842269899086880907),(1489,70730536080009972552138919),(1490,52896666536813259746492494),(1491,58639839069350577686372486),(1492,98967925956662),(1493,37783433147766762685849629),(1494,927771213206642703),(1495,4722915980854365241391),(1496,76473598022154291630325941),(1497,4612235524109763330110),(1498,576514084792131664),(1499,544988887534731344),(1500,576514084792131672),(1501,134702792351920),(1502,74055229689427439557697590),(1503,15235178663),(1504,102816149774488),(1505,128656552321179),(1506,103365905588376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577931,get4 s2577931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124537c1c70375 0x2df45374b7b8956 0xb344634a6f83d2 0x2f2613d8830978f) (w 0x11a25e5c32b0645 0x12145764bcd890a 0xb5422e80ca979f 0x117427f4bd188b2)) (q (w 0x2f1c2494bd388b6 0x162c2c288bc978f 0x2e765ce885e917b 0x1244704bd59406) (w 0x2f5e02289fe91c3 0x177a4cec5911339 0xd7c5ecc65d028e 0x1240da4bdb86b6))) (q (q (w 0x1c9a5eec4b1095e 0xfca5efc5f106be 0x2a341a943f3870e 0x1ec03a85c0951b) (w 0x2f8e204857697c3 0x15da5f2cb890cb5 0x2fa61488be78876 0x134e2588aab09a5)) (q (w 0x345f5c0111509 0x7e40fe816d1572 0x3400885d497db 0x1cea5f7c77b000e) (w 0x2fc63b3874d1712 0x1d2a5f9c2db10c5 0x48a5fac7470a56 0xed41a64bf78152)))) (q (q (q (w 0x1f4c233898105ee 0x51c04083710a02 0x4c002820517a6 0x162c2c2894c97f3) (w 0x2d4c336840104f2 0x21241428627040a 0x3625fdc29f0ca2 0xf2c05380a3073a)) (q (w 0xa14037814917f6 0x4c0cb826904d6 0x123c2468bf91666 0xa045228abd167a) (w 0x7a40d7884917a6 0x19445a981ed16fa 0x180a051c205053e 0x28c0408141094a))) (q (q (w 0x19b40028bf91666 0x2df40f682850c4e 0x123424781e9035e 0x2af45a98b3d0cd6) (w 0x19444248281148a 0x28e1028bd3053e 0x12962c885851639 0x2ba40cf8b3b0cd1)) (q (w 0x2ccc0a2860304a6 0x2f842ef8657094a 0x121433580a307b6 0x193c2c281ed167a) (w 0xa143138b530cda 0x19444248281148a 0x9da051c205053e 0x874574c03f177e))))) (q (q (q (q (w 0x21c1b880811677 0x2fee10281af03d6 0xd5c5fd83791665 0x62c0ba850315da) (w 0x2af433686270146 0x29145a98281050a 0x2f4c2c885851092 0x28e14f8651040a)) (q (w 0x2cda1bcc1af1591 0x65456d823f044e 0x93453681a715da 0x19441bc84510c06) (w 0x2b5a564c205053e 0x2b242e0800f035a 0x2b2614f8651040a 0x2b22344c3cd0d11))) (q (q (w 0x9d2564cb330556 0x2400281a715d6 0x2fee242897295d7 0x2b245758aed0cd6) (w 0x1144301824d0b0a 0xa7c32882ab06f2 0x266a564cb33040a 0x16442c2823f0fb6)) (q (w 0xf3414f8651049a 0x15da4cdc4510c06 0xf6c0a4810b1286 0x9342c2826d1336) (w 0x19ac1e6829f0ca2 0x2ff622886031666 0x14403d8b5d0cad 0x9cc1ed88870bbe)))) (q (q (q (w 0x2bac56b8bfd1196 0x19945e980050012 0x2ccc10282ab06f2 0x221e14f86511592) (w 0x5241b7840d0219 0x13240438081009a 0x25427f850303da 0x2ca40ca81870026)) (q (w 0x232c13981ad04b2 0x1362288bd304ea 0x2ff404380f30291 0x61c57c850303da) (w 0x114414f8651032a 0x2b6c4f0899a821b 0x814335804d021a 0x19445648b330556))) (q (q (w 0x2d6a086c887053e 0x814564810d0996 0x221e4f38658821b 0x2dac335858515cd) (w 0x12140ca8abd047e 0xde41268bd315da 0xaac0868acd027e 0x28c102829f0ca2)) (q (w 0xc041dd85409337 0x2b7400982d90916 0x10e42018b6b01f6 0x2bdc4658577035a) (w 0x2f4c0ca8abd047e 0x278609f82ab040a 0x66c564c3170945 0x8fc12c8af90cb6)))))) (q (q (q (q (q (w 0x1fc41b885770cae 0x12e426489e10a06 0x1994274858f0b16 0xaac0868acd06f2) (w 0x1584051820508a2 0x2b3614f86511336 0x2b344e487f10a01 0x28c086899b0ac2)) (q (w 0xa7c328820509d2 0x266e04b80fa8147 0x2af457b88cb035a 0x13a43f88503032a) (w 0x2023f8c56117a6 0x61c0f68b7d0042 0x15dc0d1823f04b2 0x31c10283b70fe2))) (q (q (w 0xedc51a84928fe3 0x134444143b78a7e 0x2bb40ca853f076e 0x28c0638bd30fe2) (w 0xaac1bc814708a2 0x1944086813f040a 0x25c062410d853e 0x4340d38aeb04ea)) (q (w 0x194405184510556 0x14f459b410d853e 0x19ac5fc82531666 0x2bb45cc848d091e) (w 0x25c04c8277035e 0xa0456f8b530016 0x4344248205148a 0x28c06386030c9e)))) (q (q (q (w 0x195a063c29f0ca2 0x21f42ef8b33163a 0x31459483db028a 0x2d4c33685910b0a) (w 0x212414286270502 0x19440518b43021a 0x2dca1dbc205053e 0x176445e8529033e)) (q (w 0x6bc5998aed091a 0x26c0638277028a 0x28c1db80970132 0x2b7c5a9866d04f2) (w 0x189c1028a450502 0x19440868849050a 0x9e4424409b853e 0x12340d78bf88147))) (q (q (w 0x29ac13b848f1732 0x2c102884916a6 0x8142818b25018f 0x436567809b054e) (w 0x1b1c02b89c10d95 0x51c2f2810d06e2 0x2a404d82a70b22 0x2b4a086c099012e)) (q (w 0xede36986cb01c6 0x2d4c36d88270541 0x1b3410284510172 0x1b6c4d482a08173) (w 0x2c941edc20516a6 0x43436680b90c12 0x25c04d82a70c5a 0x2b3c1cc8acf0132))))) (q (q (q (q (w 0xda05cc099012e 0x38c365410d861e 0x1b3431680571006 0x51409b86c70bca) (w 0x19cc062887d0282 0x2a45a180b9159e 0x2e604d82a7040a 0x161443e8af50d8d)) (q (w 0xe4429340c58b22 0x9a41e586d70bb2 0x7a40408831035e 0x29540c58b990db2) (w 0x14a425c84ff0a02 0x162c2c285690ad6 0x314594801317a6 0x1b6c09b862d0802))) (q (q (w 0x212413c8a6b16a6 0x17940a286cd08a2 0x26c1538acf0282 0x129436340c5840a) (w 0x3140ba81ed00f6 0x1b343168a6b0db6 0x4dc4248b530bca 0x8142288141028a)) (q (w 0x31604d82a7159e 0x1b4c36580e3158d 0x18b459c82a70d8e 0x6bc14382850db6) (w 0xa9c1028acf03d2 0x24ac598430f8136 0x10ec2bb83a10a5e 0x140c1998bd3162a)))) (q (q (q (w 0x262c366439189fe 0x140c59e83570722 0xc3c42481950db2 0x7b40d7807b004a) (w 0x58c0b0817503d2 0x2e410285910b0a 0xa9c0628609159e 0x522187c0090136)) (q (w 0x15dc465843b0216 0xe4611f8503167a 0x232a1d0c58512e5 0x964002800301f6) (w 0x12141d08b33027e 0x18240f680670722 0x2bac12c86d9049a 0x29ac42480c5040a))) (q (q (w 0x26c1538acf061e 0xb344f088c68723 0x8145e988830926 0x140c5f38aec894b) (w 0x1fc64248205094a 0x1b3431682a7076d 0x2c642f243b7854e 0x1fc436683b70276)) (q (w 0x5e401181eb035e 0x1b6430480b90722 0x8145758259047e 0xc3c5358849018a) (w 0xe4604d82a7159e 0x140c5768a670795 0xc941a748bd97a6 0xc24984f5059a))))))) (q (q (q (q (q (q (w 0x140c45e8b669257 0x6bc44187f11256 0x7b40f581790056 0x8fc1c886c700f6) (w 0x29ac4248aeb04b2 0x8145e98009061e 0x2b3c05c809b054e 0xdc40a4430f818a)) (q (w 0xcdc027439186e6 0xcde037808a809f 0x14fc3648b7f0a95 0x13c19b8149094a) (w 0x140c2808485021a 0x31405c85850722 0x6b410286d9049a 0x29ac42481a7061e))) (q (q (w 0x2e604d82a7159e 0x4fc45e8bfb0d99 0x8fc12686d90172 0x161453580111092) (w 0x314304820517a6 0x4c0d3809b054e 0xc3c56781ad1652 0x6540268aec8173)) (q (w 0xa1409f80f31092 0x6b459481a7040a 0x2cca086c30f159e 0xf6c1358269018e) (w 0xe4428181951092 0x81405c810d0c5a 0x26c15380c50c12 0xc3c56781ad1652)))) (q (q (q (w 0x2e6423b817e8173 0x8140a3808103da 0x25cc36c40c7861e 0x12141538585049a) (w 0x2b3c06386cd07b6 0xa9c31680c50c12 0x2ef40bf40c78136 0x2042bb81ed030e)) (q (w 0xa1c1db81470876 0x31c2818aed16a6 0x6b459481a7040a 0x2e4363830f159e) (w 0xe8205cc09b054e 0x93436c804d179e 0x4fc07988490d9a 0x69c59480b9050a))) (q (q (w 0x18245678205035a 0xc3c04d82a7018a 0x2b3c01f8274809b 0x1b241fd869c8173) (w 0x23f429f86db0d96 0x5fc05c8b2901e6 0x4fc42486cd15f2 0x3143048acf050a)) (q (w 0x7a4187809b054e 0x296a086c20503d6 0x8141c885030a8a 0xa0c0c58aec876f) (w 0xfc05c88fd14d6 0x7a4567809b054e 0x2e6102804d03d6 0x20404380c70a05))))) (q (q (q (q (w 0x7ac08683b70172 0x314102804d03d2 0x62c535404d861e 0x21c594850314da) (w 0xc3c04d82a700c2 0x1340d781eb03d2 0x7a205cc205159e 0x6bc10281eb1676)) (q (w 0x29aa063cacf009a 0x20453683911102 0x43405c80c71652 0x1340d781e903d6) (w 0x81456780c5061e 0x202026c09b054e 0xa0455e409b807e 0xd1c25740b98506))) (q (q (w 0x25c13940c58a02 0x43602689ac818f 0x20c2187c4bf1391 0x1a1c52143b787fe) (w 0xf1c4ce43db8996 0x1a761af88da894b 0x1dec3bc852b0ef9 0x20342958ab68efb)) (q (w 0x1c00680110baa 0x1407d477d8efa 0x55a440c0810fe3 0x1164003800d0022) (w 0x24ae0088150917b 0x1cca4b9c1f91489 0x1d5a4c5c5fb06be 0x1b4a4cec64507fe)))) (q (q (q (w 0xa9c31649e1973e 0x26bc2194a358c4e 0x17941b285910b0a 0x2ccc09d810d166a) (w 0x2b2a4d7ca35027e 0xa9c2ef8a4586ca 0x4fc599813b135e 0x2db40868b35146a)) (q (w 0x4fc59989af054e 0xa9c36549af946a 0x23341aa4a678cb6 0x28b433448cd80f6) (w 0xa9c51686d694d7 0xffc5334a2d94d6 0x1b62563c9af14d7 0x2b3636b8acb8a56))) (q (q (w 0x2b34153819f0cd1 0x280650086c6959b 0x28041538bdb0cad 0x28060868b35135a) (w 0xac2566c5611599 0x2a744f04ae783fa 0x3ea54ec19b035e 0x2bae5368275008e)) (q (w 0x26b42c7858b153a 0x41413c810d166a 0x2a761898acf135e 0x195a58ccacd0ac9) (w 0x179258ec6c7054e 0x2cd45ed835f054e 0x16142b2435f821a 0x2782592cac70b16)))))) (q (q (q (q (q (w 0x278625c84bb108a 0x163c2c288190561 0x2a740868b3513c2 0xd3240cc9ad04f2) (w 0x10f4524ca49057a 0xd5c40c8ace887b 0x2ca41eb82269033 0x2064157887d119a)) (q (w 0x9e42c585850a82 0x2cd454e89e1158e 0xf5e56789ad021a 0x2c6240cc2a70da1) (w 0x16141eb8b318a7a 0x2a744f08ac70b16 0x2b3c4d6810d166a 0x206640c866287af))) (q (q (w 0x2cc259bc41510bd 0x10fa598c58b0b0a 0xd345988a49166e 0x4142b083d71086) (w 0x2a744f08ac7135e 0x2b3c4d6810d166a 0xf5c29d8b1887af 0x2784563858b0b0a)) (q (w 0x26b40868b35153a 0x278459243d7959e 0x26b40868b35153a 0x2c42524843959e) (w 0x180c327866b0cb2 0xa9c45686d8894b 0x14f429d8819094a 0x2c741af8843159a)))) (q (q (q (w 0x51c2c7858507ae 0x2cd454e89e1028a 0xf5e56789ad021a 0x2cd2421c1af15ad) (w 0x2ccc563810d080a 0x2dac59548ad87ae 0x7ac0f681a702ea 0x21f41138be11652)) (q (w 0x2b344d68acf06f2 0x4144568b1d0a52 0x16142b28279135e 0x522456cac70b16) (w 0x164445682030422 0x4140868b35135a 0x8461eb8b33135e 0x504456c9a90c11))) (q (q (w 0x10c421983650bca 0x16442c28211054e 0x2ccc563810d166a 0xa9c369421187ae) (w 0x2bac42243d78cca 0x12e425d83d7035e 0x9e44d781050422 0x43459a89ad159e)) (q (w 0x7bc0bc87b08423 0x2ca455d807b0446 0x2b3c1388a6d15ae 0x298a4d7c459135a) (w 0xffc3d88b29139a 0x28d40f48a6902ea 0xa0414282ad1656 0xc7c53389af0506))))) (q (q (q (q (w 0xafc18985910b16 0x12e40d784b1108a 0x2cd425d83d7159e 0x299a4e6c9ad021a) (w 0x51c06d8b330466 0x1ec40408b2914c6 0x7a43f68a6902ea 0xab45958a3503d6)) (q (w 0x12c41418281050a 0x2b3c4228313035e 0x2b1453349e1935a 0x2aec1118a2d0ac6) (w 0x9d456b821701b6 0x27344f0827114da 0x12c418982bf08b2 0x12ec1eb81af108a))) (q (q (w 0x2cd456789ad0972 0x28041c44563821a 0x158c0868b3503e2 0xafc1648a308713) (w 0x51c59949cd8586 0x43459a835b06be 0x51c574808086bf 0x134c0f581e90046)) (q (w 0x26b44e68ad70506 0x27862b0810d159e 0x28d44f0851d1665 0x162c2c28ad7050a) (w 0x26b44e685630422 0xe242b08acf021a 0x225c23f834e8713 0x1a2c3d881ef08ff)))) (q (q (q (w 0x26bc111831f00ea 0x134c595827104ea 0x27340fc81fd055a 0x1476567810d135a) (w 0xa1451a895314cd 0x27341c4851d15ae 0x26b42b0858b0b0a 0x158c108810d159e)) (q (w 0x2cd41ff88ec8713 0xe241eb8211021a 0xfec476451d94ce 0x147451a813f1666) (w 0x8440868b3514ce 0x2cd21c4c38907ae 0xf5c108810d11da 0x37c06e85a68423))) (q (q (w 0xe240d7821081bb 0x299a06fc9ad159e 0x37a108c0df07f6 0x2ccc09f8a3514d6) (w 0xf1415040df8422 0xe265c684308423 0x1f6a1ebc3c717c9 0x59c589451d8b0a)) (q (w 0xbdc2528b1c8ac7 0x14e429d853d1032 0xccc19783350aee 0x133c16682d30592) (w 0x37c33689ad009a 0x196424388c28667 0x1a1c29d853d1032 0x58433583330aea)))))))) (q (q (q (q (q (q (q (w 0x19b41bc856315b6 0x13459a82af0556 0x19442c289ad01be 0x1144301824d053e) (w 0x148456e85768667 0x129621c83de86f3 0x2e22250c4430941 0x2fc29c4521878e)) (q (w 0x239205fc99115ca 0x13414389910a52 0x194406f866d1726 0x169e4d68333053e) (w 0x169c331853f110d 0x19ac327858504a6 0x13414389910a52 0xccc06f866d1726))) (q (q (w 0x26b414f8651035e 0x14fc5ab86588b4f 0x2ccc1b2866b0b22 0x177c2d38603028a) (w 0x37c3368b530406 0x2cd4199829f0ca2 0x2062345c9ad009a 0x2ccc1b2868b128a)) (q (w 0x16142d38603028a 0x7c40268b350b1e 0x19b45a982030bbe 0xccc14f865101be) (w 0x2d622d3c66b135a 0x14543d88a670a7e 0x12dc22082170b16 0x9d42bb810b15d6)))) (q (q (q (w 0x19a4026896d1322 0x2cac14382710446 0x19b45a981fd1726 0xccc14f865101be) (w 0x246a026c5a7135a 0x7a2199c277007e 0xccc13845a7968a 0x1a2e55d81e88667)) (q (w 0x1f6e05f81cb15c9 0x206626981cb0961 0x1462443c1f50bbd 0x2f1c576489787fe) (w 0x10402483509187 0x24a6107892891cb 0x29a24a2c9f50ccd 0x1f2c326895383fa))) (q (q (w 0x1f2e333886709b6 0x1f2c4d7c4d70cc5 0x6bc2d347cb8cce 0x139426e864d0cca) (w 0x169e0c5848d0cc6 0x83c2d389b70a05 0xa0456f825b0f96 0x10042cc80530506)) (q (w 0x189c143866d0cba 0xb7c32b45a7850a 0x1344df865a8f97 0xa1c336859900a6) (w 0x2e5a2d3c65d0b4e 0x6bc4a949b78a9a 0x2806144827293c3 0x175a516c1330c05))))) (q (q (q (q (w 0x1dcc008800d000e 0x4400381529463 0x34003867c9493 0x1b1a535c72b0022) (w 0x99254ec72d02e2 0x110c49a4ac5853e 0x13843bf493589c2 0xa7c3514ac789ca)) (q (w 0x38431c4acd8036 0x2ba608c82a315b7 0x112a3eec29f0fb9 0x15443f444b8886) (w 0x68427084a290ff 0x15741324b138aba 0xa7c15286c084cb 0x228e2ac88a29633))) (q (q (w 0x22c256dc0ed15b5 0x15d258ec2a502e2 0x2f4c55e4b25850e 0x2c41e28b889653) (w 0x2d405586129657 0x1b040d086d29663 0x2ce62ce8592966f 0x1d9c310859d1329)) (q (w 0xff4405499580a6 0x1d4259dc5d1101e 0x1c4074b578896 0x22c25acc00d0022) (w 0x6ec0f548b1853e 0x189a5adc0030046 0x195a5aec0e701da 0x18ba5b3c4210846)))) (q (q (q (w 0x2d6c0bf4b6b81c6 0x194405686e296db 0x2b43644b738c16 0x7625c9cb310c12) (w 0x3400a4b9f853e 0x2d663af8b58977b 0x3400880070b85 0x4455b4bc78ede)) (q (w 0x2f3e02a8a74956f 0x1e125cfc055173d 0x164a5edc6d902e2 0x6845cf4be580a6) (w 0xdcc2814b9f89c2 0x1b8c05a86c097cf 0xa7c1314bf98a7a 0x2fee0b888f484c7))) (q (q (w 0x53e2e6814f08d1 0x24da5fec4e50b25 0xf2c3fa4937870e 0x13843974bff8a6a) (w 0x136c4834c0189ce 0x30161d283e09807 0xd0616f84e30681 0x45a438c4bf10e1)) (q (w 0x7b2603c29f1726 0x1441514c0982ea 0x303602a86589817 0x1ce2607cbf50a8d) (w 0x73456b4c118aae 0x274626a89d09827 0x93e128824f0b51 0x19e2128c1ad0665)))))) (q (q (q (q (q (w 0x2fd445d43338626 0x16a63a585530e8e 0x1ce245dc0ed0e71 0x18443d4c158aa2) (w 0x21ee0bc87fe80c3 0x7aa60bc1370c6d 0x100431b4c1980ea 0x23b613c828511da)) (q (w 0x1a0260dcbf50a21 0x164a60ec20103f6 0x14b439c4c1f853e 0xc74259452d8626) (w 0x259439c4c218982 0x23da4b2c659053e 0x154c14f80ed1816 0x1d1439c82050dc6))) (q (q (w 0x196428388c909ae 0x2e4c22b87389817 0x18dc32c8c23826e 0x302e3718c0b04f6) (w 0x154c14f8bb311b1 0x184a612c8050a0e 0xa7c47b441d883a 0x1b8c6058c2491ef)) (q (w 0x25962a989649817 0x9ec31b8137180d 0x1ce440280ed12ca 0x2596364821b0cb2) (w 0x257e029895f0e75 0x259637189650e8d 0x27de14f89f703d5 0x1d024b2cc0b12c9)))) (q (q (q (w 0x309626b8c0b8a76 0x2b12613c53b10e5 0x165c5f24c298336 0x1d245c68bb697cb) (w 0x1522615c73b00a6 0x94c0998c2d971a 0x23440f9812d0c26 0x135c2cb85610d92)) (q (w 0x30be10289650e8a 0x2f92618c94f04c5 0x25942a9829f0266 0x30bc37182050e8a) (w 0x30be03e8c2697cb 0x220c49f84ab16b5 0x309c29d8a5902fe 0x59c61781eb03da))) (q (q (w 0x30943a2873f02c6 0x9644244c2792ca 0x30ce3a28681038a 0x5840c3829d1091) (w 0x30bc0f581ed1866 0x4b46128745024e 0xa764b28561184e 0x138c46881f3088d)) (q (w 0x9ec4fb807d0e46 0x4b439d86370c26 0x154c2b08133024e 0x1b8c14e87470436) (w 0xa765f289650d92 0x154c14f813312bd 0xa764b2829d0dc6 0x257e2a9829f1755))))) (q (q (q (q (w 0x259611b82351091 0x1d024fbc48d1645 0x1d0c53784dd02ee 0x157c39c4bab897e) (w 0x30961e5850297cb 0x1d22613c5071191 0x157460f4b399672 0x30ce0118a5a985f)) (q (w 0x1d0a61ac55f183d 0x135c3a28b2309ba 0x30de0bb818b0e82 0x307a61cc0ff087d) (w 0x13743a04c3b8ab2 0x30fe2658680987b 0x30c2451c29f1145 0x98a618c5590436))) (q (q (w 0x2e3433b4c418436 0x8143a281371887 0x1cec02982030bda 0x166c4978738988b) (w 0x1cec1b280530e92 0x17b462286370e8a 0xd42497c2050406 0x301a54ac7a1152a)) (q (w 0x3844028c45828a 0x1964497813f0c6e 0x31164a78c44925f 0x14a409683b91859) (w 0x1d242cd8c2d8aee 0xfd42194c478522 0x14c39d8365188e 0x17b40fc81fd0d02)))) (q (q (q (w 0x8143a2859b0406 0x1b8c49781330e92 0x24be14e874b0d92 0x2d42623c8bb180d) (w 0x311a624c1951646 0x311e02986e3026e 0xa441588255180d 0x307c5d589ea980f)) (q (w 0x1ce4371855f07fa 0x1cec3a4859d00a6 0x10ca5d5c2950d02 0x30dc3918a57151e) (w 0x157c1fe8c1f09b2 0x1ce439d859d00a6 0x38460382950d02 0x2eac3a2874900a6))) (q (q (w 0x311c31b80e1180e 0xa743a5892f00a6 0x312461f4a8f8dc6 0x131c4e887429757) (w 0x1674029829f0d02 0x184a4e8c7490e76 0x1d144e8825712aa 0x1b2414f85791756)) (q (w 0x311c31b80e1180e 0x1b8c14e874b00a6 0x27464978a8f0562 0xac45d5c23f0aed) (w 0x30aa61bc291180f 0x29bc0c5850306ae 0xa743a585731042 0x4b41dc8b8d1286))))))) (q (q (q (q (q (q (w 0x1a043a4873b0b3a 0xa743a58c37052a 0x310c2f64c378d92 0x1cec0298131025a) (w 0x274432c8c370e8a 0x274432c8c2d125e 0x1d2c364873b0b3a 0x25524e8c749053a)) (q (w 0x3112616c0e1053e 0x1b8c32c89d1027e 0x27464e88133100a 0x167402983f50711) (w 0x27aa61bc7490e76 0x1d124f5c3f50996 0x1a042f689eb14a6 0x30dc12a82570282))) (q (q (w 0xa743a58a8f0562 0x14c4e883f5125e 0x24be3a4873b0b3a 0x24bc32c812d0711) (w 0x1d24029873b0b3a 0x25521c4c9d107ea 0x1b2414f8659100a 0x253c0a281330c26)) (q (w 0x1d2c1c484090dc6 0x2ff214ec9d1053a 0xcd416c4389853e 0x283a497c5011112) (w 0x23cc46449d1853e 0x1b8c2a986c9053e 0xa7435584e50e96 0x1d2c296844891e7)))) (q (q (q (w 0x112445887468893 0x1b24479819b03a6 0x13843a1873b0dc6 0xa7435584e50e82) (w 0x14b62728c0a83a7 0x173422284490b51 0x23cc0cd819d049e 0x1b2433f873d03a6)) (q (w 0x1d0c39d86590dc6 0x1aac272874109c2 0x18da0cec749053a 0x1d2c0ce827b1846) (w 0x9820cec6e30cb2 0x93e10d81d3853e 0x26aa130c21317cd 0x14c3a5873b0b32))) (q (q (w 0x6760ce86e3053e 0x111613d80e11145 0x2e4a224c1470bd9 0x22ec14f811d028a) (w 0x16a6371819d0cb2 0x16a22e6c0550891 0x196435585cd100a 0x164a0cec29d033a)) (q (w 0xa74355829f0a5a 0x166402986e30aa6 0x253a2d4c74b0e76 0xa7c5d7473d824e) (w 0x1d1c39e88a291e7 0x253e09386368e7b 0x1b8c2d4873d04f6 0x4cc0ce874b0d92))))) (q (q (q (q (w 0x122c5ff419d833a 0x15e42ba840b081a 0x1d143a18723097e 0x1cfc26d84e109ce) (w 0x4c42f6440b8dfe 0x30c414b840a8b53 0x1b24371853b0e8e 0x164c0ce829d0d56)) (q (w 0x1b8c14f83890e82 0x1674029829d0d56 0x1b8c5f2873b0e92 0x1cf62b882b08713) (w 0x1cec029829f1671 0xa7435586e309ca 0x104238834e9357 0x30844fc831d036a))) (q (q (w 0x2ffc1e58167081e 0x15e42ba83a70d0e 0x1d143a18723097e 0x1384273853b0816) (w 0x1aac37f873f09b6 0xe2413c819d053a 0xd3e2978576833b 0x1d242ce819d0b25)) (q (w 0x1cec02986e3053e 0x1b8c5f289ab0e82 0xe2625f8500833b 0x1962205cb930cb1) (w 0x24ba238c1330b9a 0xef421f45cd8746 0x149c04f8b3e925f 0x27ae1b885029357)))) (q (q (q (w 0x112414f80550225 0x196445d81451726 0x112613c88a28227 0x1aac37181330225) (w 0x12ca089c19d053a 0xdea0cec1c30396 0x8f42ba429d86ee 0xdee1008c4886ef)) (q (w 0x2d1a1bbc23f06ed 0xa8a45dc5010b62 0x123c16c4a0f80be 0x1f44442877e94a7) (w 0x1e2c26f87328fa3 0x153c2a88752910b 0x1cd41ae884a951f 0x1d5a425c4310786))) (q (q (w 0x15c5234b398a9a 0x2ebe0d38aec967f 0x291a5f2c68f0d95 0x192c3354bfd80aa) (w 0x1ec0f64c0b8db2 0xad415c83b29847 0x2d0603d8b409863 0x26be333853b135d)) (q (w 0x2ce261bc0751239 0x17c5234b398aa2 0x1e642ab875a987f 0x311603d81ee9887) (w 0x17f2623c4d50ea9 0x212e42584310786 0x312626f84d50e61 0x201e32388070fc1)))))) (q (q (q (q (q (w 0x10043cd88010fc1 0x1b2a3f0c84b100e 0xd6c2fc480794ea 0x1b6a425cb050bd6) (w 0x37e06f804d054e 0x1cb2582cb391885 0x312e2738c4389ca 0x1d62626c54f0ec5)) (q (w 0x153c36d4c4f8786 0x314e2cb876498a3 0x25ee2c9897b1885 0x10d41fd835d0e49) (w 0x2eb43274c438862 0x2e4c0588602975b 0x345244c558756 0x2ff42f84a4982da))) (q (q (w 0x4400680fa98af 0x155c2ad878a98b3 0x12bc15f8a4c98b7 0x315e62b86cc949b) (w 0x3176145828916b1 0x2ee2483c4e5120d 0x156c3b14c5f87fa 0x2c0dc8a6c98c3)) (q (w 0x1de455b4c63845a 0x1c942ad872e956f 0x319e4bb876298cb 0x2ed2634c64b0da9) (w 0xfec2f74bb587f6 0xfc07d4c6b8bfe 0x190c071875498db 0x1f8c524827698df)))) (q (q (q (w 0x31ce2a6874698e3 0x198a289c5870a25 0x154c3ad4c75972e 0x1ce405a86ca98ef) (w 0x10c41f4895898f3 0x1d4c2aa875687d3 0xf0c347495998b6 0x1fc600187f098b7)) (q (w 0x31ee3398a470ffd 0x2ef600380111779 0x1b0263ec23b0fc5 0x157c63b4c7f81da) (w 0x2406480878c98ef 0x1d32509ca1304e5 0x156c3c74c818abe 0x1b2a547ca8f0eb6))) (q (q (w 0x15443aa46b58d6a 0x442e84c838f2a 0x172a642c00d000e 0x321e00680070022) (w 0x196a644c4bf0ccd 0x7345764c8b8abe 0x14c44c64c8d89fe 0x324604f8272991f)) (q (w 0x2922114c1a10451 0x32560c88c938386 0x325e3a385550e85 0x1a4a64cc29507b5) (w 0x2d4a349c3c305be 0xa4445e4c9b8c52 0x15743284c9d852a 0xa445f74c9f8cca))))) (q (q (q (q (w 0x156c3ac4ca1852a 0x156c3a84ca38f1a 0x221c3334ca58efe 0x329e2a986ee910f) (w 0x1bda654c0e11205 0x1e52655c55d0a9e 0x19b2656c59f0b32 0x852657c6650a9e)) (q (w 0x1942658c16302ce 0x19a2659c6e100be 0x29d43724cb58ab2 0x202663b8808996f) (w 0x194263bccb70c5d 0x154c34f4c8b9916 0x154c3cc4cb7957e 0x15343794cb98ab2))) (q (q (w 0x1d4265cccb90dee 0x30543a54cbb8aa2 0x179c07085dc982b 0x190265ecab303ea) (w 0x15443a74cbf92fe 0x1ac635886da9983 0xac2661c64b0cb9 0x157c3794cc58416)) (q (w 0x15643ab4cc78aae 0x1882663ccc70dca 0x1b02664c6150aae 0xfa2665c6cb0abe) (w 0x2b60568593078a 0x29521f4c0111581 0x1dd46434ac1897e 0x18441e68734990f)))) (q (q (q (w 0x29c62ad8a70999b 0x333e3ac80ed0de9 0x1bd21f4c74f07d1 0xf342ed4cd1879a) (w 0x10cc666835d0bfa 0x29244884cd38862 0x17ce2f98bbc99ab 0x2ef631283cd0f35)) (q (w 0x191a668ccd10c15 0xfec4004cd78802 0x2ef266cc4350862 0x1d2a66dccd307f6) (w 0x1e6a66ec625078a 0x336c66c4cd799ae 0x336e1c8850099b3 0x1eaa66fc8931061))) (q (q (w 0x10c42198ccd06b6 0xf1430d4ce18856 0x1c9402c85ee99c7 0x339e078827499cb) (w 0x109a653ccab194d 0x59c64c4ce980aa 0x2f7625f8bdc9933 0x1e3a675cc990f62)) (q (w 0x310a653ccab194e 0x3364635875b1622 0xd742fd4c4399a6 0x10143c84c6b8e66) (w 0x331614a8cc49957 0x33b62ba8297081d 0x340b680071255 0x5ce0b989909257))))))))) (q (q (q (q (q (q (q (q (w 0x1bc2528c29514a1 0x1a1c528495792ae 0x1b92343c295098e 0x12345764cef963e) (w 0x33ce0b0820f19e3 0x191267ac1cb0429 0x7d45a44cf79062 0x18fa5a4c48706ca)) (q (w 0xff43ab495f92be 0x25c422b863899f3 0x33f6498862099f7 0x12da642c63d1909) (w 0xf143a24cff95d6 0xf143714d018c3e 0xf1431b4d038c16 0x10044184d058c02))) (q (q (w 0x17f402c87349a0f 0x2f0e1968bc29a13 0x2f82027c1cf009d 0xa7c13341cf80fa) (w 0x279614f89e484cf 0xd02132c29f04c9 0x8f42b14341884a 0x109620b89d6847b)) (q (w 0x282a2b1c1670d0d 0x264063468785aa 0x25561538954818f 0x2d22277c59b09dd) (w 0x2f4c44149d78b36 0xf6e0b383da9107 0x2ba249bc557126d 0x15744794a0b853e)))) (q (q (q (w 0x241e152890691e7 0x221a114c55b0451 0x2f4c17a4887997a 0x15262ce854885eb) (w 0x7624b5c96b1359 0x117c5ff4ae989ce 0x2f862ca85469693 0x2ac24c2c4171309)) (q (w 0x105c0954ab18852 0x2ffe152824a8257 0x19ba20cc4190fc1 0x105c4ef466f8a9a) (w 0x1a1e1648686882f 0x13ba3f0c29f122d 0x108453844ef89ae 0x8a614f82288843))) (q (q (w 0x17320e0c5870381 0xaa455845cd97a6 0x29c61678b4a922f 0x2ac62f783fd0bb9) (w 0x33525a5c1c71491 0x70c0dc4cbd8fc6 0x12762a6849c99ab 0x17ba3e5c7cb0cc5)) (q (w 0x1b8a685c5e70abe 0x9ec1db4b7996f2 0x1d9c66f876a876f 0x2f3c3224cdf8ed2) (w 0x2abc33485fb0eae 0xa0c1408bee979f 0xa0c1408ab69a1b 0x30c661886fc9a1f))))) (q (q (q (q (w 0x1d32688c1cd09a5 0xf1c30e4d1393ca 0x39c3a84d158e86 0x4ac32e4d178c7e) (w 0xf0c3734d198cb6 0x138c39846e38dc6 0x2b5a3cec79d0f02 0x2e224e6c1af139a)) (q (w 0xf1c30d4d1b8786 0x14ac3124d1d8e82 0x1e2c26e87829a3f 0x1e3c26e87869a43) (w 0x30f661e87429a47 0x1c9a461c8c31105 0x1cda692c76109c6 0xfd428c4d2789c6))) (q (q (w 0x1dac1e1874a8a33 0x1bbc26e86ec9a53 0x18fc26e86409a57 0x1d4426e87529a5b) (w 0x34c60f083509a5f 0x7e41584d338966 0x7d43d242938526 0x34de26f872c9a6b)) (q (w 0xd52693cd270f0d 0xaf400782bf00fe 0x1f7c3324d398012 0x34ee40a85788fbf) (w 0x19aa69ec1a10f49 0x1d42570c66715c2 0x13ba69fc6ed0abe 0x29060f882ad1482)))) (q (q (q (w 0x350637884d70dd9 0x350e3b284d70ec1 0x2d625a7cb4f03d1 0x35163408bef0786) (w 0x1d9265accb50ca1 0x351e3c987450786 0x1d8a371c6e30de9 0x196a6a4c6e70aba)) (q (w 0x98c6a5cb5d15b6 0x3536073842084c7 0x1e126a7c1a71491 0x134a6a8c79309ae) (w 0x2a1c5424d5382a6 0x355e09586149aab 0x356639985570e49 0x356e408855f1015))) (q (q (w 0x357607b80f90ba9 0x357e2e184dd0bad 0xf6a4c1c98305b1 0x35865ee85a3038a) (w 0xb3416a832f1249 0x2f726b1c993069a 0x1b826b2c5a3038a 0x278a6b3c6ed09c6)) (q (w 0xc0c06c49e38476 0x34dc3bf430385fe 0x31ce639874a8eff 0x1cba69bc3cb0699) (w 0x1dfe3bf84dd09c6 0x35a633184dd0cc9 0x195a6b5c3470645 0x1c926b6c6650842)))))) (q (q (q (q (q (w 0x10a65b3865b0852 0x7b40f7818d1a9d 0x1d44211866296cf 0x1d6c211866c9a9f) (w 0x1984211874e9adf 0x355603e8d549ae3 0x35ce2e084231015 0x35d63aa84230ccd)) (q (w 0x193635684230c99 0x35de30a84230c05 0x19a26bcc815087d 0x1d5a4a2c663128a) (w 0x353c4fa89450846 0x108c33249459aea 0xc418849f58ea6 0x108c33444918922))) (q (q (w 0xafc1a64d7b8eae 0x4c6b94d7d857a 0xf4c4c14d73801e 0x116c1b54d7f879e) (w 0x116c3e9436b88ce 0xdc46bf4467932e 0x249419a84668fa7 0x13f24cbcd6305c6)) (q (w 0x19426c0c45b08ba 0x108c3654d838fba 0x229c6bb4d858c9e 0x160c0d183bd07aa) (w 0x3614214880500a6 0x229e6bd886f0a56 0x229c29f892f1289 0x229e437880500a6)))) (q (q (q (w 0x24be15f831d124d 0x249415e84c1124d 0xf4c49788131282 0x108c32849458346) (w 0x229c6b744238dca 0x361e29f8804914f 0x14c12981451aed 0x36262a38d779b0a)) (q (w 0x361c6a784870b06 0x21bc6bd8d6f0a56 0x14c45383711aea 0xaf46b148a78852) (w 0x35d26c5c0530fa6 0x14fc6a78d8b0fd6 0x201421f83bd1aee 0x14c45384291ae2))) (q (q (w 0x246b947eb90de 0x160c46789a69ae7 0x121c45383671aee 0x21bc402853f1a9e) (w 0x14c3f583711aea 0xf4c1c243678852 0x1fae029843f079e 0x121c2c6858309d9)) (q (w 0x35d44378d871a9e 0x1fac1ab805306e2 0x229c1b38d711ae6 0x121c46788050852) (w 0x21bc6bb8d871a9e 0x1fac1b88d750b06 0x35cc453880506ce 0xd9e21480531ae2))))) (q (q (q (q (w 0x2012205cc550815 0x1fa1b3c3670a7a 0x82c52444ed83c2 0x297427684b68fd7) (w 0x204c196892289db 0xd9c0298371132e 0x204e6b88429100a 0x204c6b182e31029)) (q (w 0x10a41b3805306e2 0x201429f8d731ae2 0x146628c83669027 0x35bc40a84071495) (w 0x20141b380530a32 0x27d46b98d710852 0x14c4098d750876 0x14666bd886f06ce))) (q (q (w 0x205410f892d1add 0xd9c1fa85890b06 0x20146b98d7106e2 0x105210fc0530852) (w 0x204e0298367027e 0x168c0f0808507ed 0xb8c1a988130712 0x27e4493821f059e)) (q (w 0x35c4214805306e2 0x20142268d7b1ae6 0x35bc2958d88843f 0xd9c0298583102a) (w 0x35d42438d731ae2 0x160c4988d6e87ef 0x15c457548139aee 0x151a453c1af0962)))) (q (q (q (w 0x36122c1c4870b06 0x2be439e48cf963a 0x9e40e9473d8962 0x66c25585751247) (w 0x51452084910e7a 0x160c29483670b12 0x86c1a684871026 0x1934037807b1b0a)) (q (w 0x10a41718353119e 0xfdc1e98d771aea 0x35ec2268519043e 0x14fc6a7886f00a6) (w 0x912211c423100a 0x16440b884690a16 0x1932234cd850b1a 0x160c2118469114e))) (q (q (w 0xd346bb88130812 0xd9c02983f705c6 0x121c2268d7b0852 0x353c28c821f1aea) (w 0x10ec43788050a7e 0x201429e836700a6 0xd9e02c87dc843f 0x14e0298133043d)) (q (w 0x292210fc15d1aa5 0x123c1398a010516 0xb443fa8d610b46 0x108e50686ba87ef) (w 0xc210fc157043d 0xc62818311031e 0xb620c7c1ad1371 0x1f82214c7750e2a))))))) (q (q (q (q (q (q (w 0x48a234c2530162 0x142e061849180f2 0x14660d788191219 0x160e22c845d095d) (w 0x164a2c4c4bf0195 0x16543ca458d80a6 0xcb419045918b36 0x312426c87888643)) (q (w 0x1936129861c8b27 0x33ea39eca6f0a01 0x165c3c9478980a6 0x14c4f648058b2a) (w 0x10c602984309027 0x21be029829f137d 0x2bd2453c0ab08ad 0x137c39248cf80a6))) (q (q (w 0x14c60f49318ea6 0x1fee19887fa932f 0xcc619883351249 0x1cba4d3c2171215) (w 0x241a2c9cc490b26 0x16443cd472f83ea 0x5602c80148b23 0x33821f7c05307dd)) (q (w 0x137c3b149ed80a6 0x14c08b49f58e4e 0x28360298c34822f 0x2992520c4bf0b61) (w 0x14c4b04a4b859a 0x1d642cd875492c3 0x1c9c2ce873494cb 0x2d642ce8bee95eb)))) (q (q (q (w 0x30d6107820b183f 0x3126335859b0ccd 0x684480859d0ec5 0x3156029825b159a) (w 0x33863ac859d0e99 0x1e0267dc20b0a09 0x45a3c0c7850b36 0x132c67d4d4f8156)) (q (w 0x1646402859099f7 0x19ac36c80e312a9 0x201602986230c8e 0x354e2fa81710bc9) (w 0x35be11181a70fc5 0x310a678c16119e1 0x35bc1394c4380a6 0x14c08c4d6f84ea))) (q (q (w 0xfb602983ec8233 0x12526b8c19b15d1 0x14c2194d739732 0x35de09b82589aeb) (w 0x54a6bdc0f115fd 0xcb44224d85835a 0x14c4bd4335866a 0x361e0f88b6492f7)) (q (w 0x314e6568c530ed5 0x1fba4aac05312a9 0x14c3f447ef80a6 0x319e633874c8fd3) (w 0x2f02656cb110a91 0x2f06143899102e6 0x362630e855b0c29 0x245614389151221))))) (q (q (q (q (w 0x362e32789030bc9 0x18a25b8cb710cc9 0xa1c424820515b2 0x1fae10787ea9b1b) (w 0x2b5c11181fd0fc5 0xa1c41b81af1222 0x64e0c987349b1f 0x364639a84df0f19)) (q (w 0x364e39b84df0f1d 0xfc4029833b0865 0x14c08d433b80a6 0xeb602983ac8237) (w 0x452219c0530869 0x14c08e411580a6 0x10d60298676823b 0x10ba1f8c05307e1))) (q (q (w 0x14c1d8442f80a6 0xece02983b28763 0xcf21d7c053075d 0x14c53f433d80a6) (w 0x25c602989708cef 0x277a53fc0531765 0x14c5b749df80a6 0x2ece0298c3a96df)) (q (w 0x2eda00dc0530035 0x14c5024bb780a6 0x30be0298c2e940b 0x2b32505c0531415) (w 0x14c4df4acd80a6 0x30b60298c2c937f 0x19ba479c05311e5 0x14c4c3466f80a6)))) (q (q (q (w 0x30ee0298cd2930f 0x2b2669c05319b1 0x14c3dc40ad80a6 0x270602989c08f73) (w 0x30c24d0c0531341 0x14c24e4c3180a6 0x127626e858c80a7 0x140417b832f13b5)) (q (w 0x38408c49db86e2 0x2e4c205864e99b3 0x365605883ae8817 0x2f4c6cbc2050035) (w 0xb0c22c88d69b33 0x367605883b09b37 0x2ffa6cfc2db0761 0xe0c1d74da182e2))) (q (q (w 0x3696205811a9b47 0x369e261819d0a01 0x36a630189510c11 0x1f2c1d94dab8c26) (w 0x31de5058c769b5b 0x36be0f5802302fd 0x7aa6d8c08103d9 0x1b2a619c1e91866)) (q (w 0xc5c3694db39216 0x45c22b8b6a9b6b 0xcce1ff833296d7 0x17b26dbc0550235) (w 0x31646384c0d981a 0x31c6484866298b3 0x36e62c2858103b1 0x1d5a6ddc1af19fd)))))) (q (q (q (q (q (w 0x38c4aa4dbd81c6 0x45a6e0c7571b7f 0x115c3ab4dc381b6 0x18e03183529b8b) (w 0x10ca6e3c3571ae9 0x136c2c64dc986ae 0x16326e6c7911b97 0x37463998dcf89ce)) (q (w 0x2de05d80b70b89 0x374e12b8255156d 0x16324e2c0f91389 0x3b43ab4dd589aa) (w 0x2f5e0058bd69baf 0x16326ecc68f0ead 0xefc3a34ddb92b2 0x37761958d6a877f))) (q (q (w 0x1d1a6efc3c30f2d 0x2b8c6634de18a7e 0x2b2571c959160a 0x378e2cf84db155e) (w 0x43c55784db1a69 0xd4c03485fa9a6b 0x167c6ba835706ca 0x2b92034c2e70ece)) (q (w 0x28ae25f85751456 0x46c05581350c41 0x4d635d810f155e 0x197c17183bf1065) (w 0x14402d805d06a6 0x23436b85fb026a 0x54c1ab836506c2 0x167c03484311aea)))) (q (q (q (w 0x1ddc0858a2b0f22 0x1d9c1fa86990e2e 0x1de420682f90812 0x1aec0d9828d0e32) (w 0x16743cb4069835e 0x311403a8154811b 0xbe64d18354826b 0x321b0c1af1371)) (q (w 0xefe0d6891d1602 0xbe2206c17915dd 0x290469d46998056 0xe1c2124717897e) (w 0x1a1c24689828eef 0x20ce16682d306ea 0xfca4c1ca531479 0xcb419149a3862e))) (q (q (w 0x28ae06d82668647 0x294e006800717d5 0xd44045803d009d 0x29b44bc80fa807b) (w 0xc9469881b88117 0x23824bcc1c311ca 0x6dc0dd800300ea 0x35f45538992836f)) (q (w 0x2a9e57b8a3691c3 0x3652577cdaf03d1 0xc044c94beb870e 0x34ee20383629a63) (w 0x20526d7c7bb0e21 0x379621f856d114a 0x379e40a843b1319 0x6a6f4c09d0245))))) (q (q (q (q (w 0x93412d8b1d16a2 0x37b602a81189bd7 0x1b926f7c7f105b9 0x2d1a3c4c78916d6) (w 0x32a5b5c4bf0f76 0x2b62065c4af0656 0x32ec3c34ad983f6 0x37c602383229977)) (q (w 0x52e18d85b50295 0x1d2a18dc5970b19 0x166c2ca87451932 0x37ce46d874a8b6b) (w 0x1a026fac3730a01 0x7a45348473142a 0x1ce250ac1af183a 0x241c3a04df7937e))) (q (q (w 0x37ee6e787229bf3 0x19646fec0510231 0xfd42184dff81b6 0x380e24685029c03) (w 0x2b5a702c3651ae9 0x381e0d3828303f2 0x1a02012c02505e5 0x2552704c2810506)) (q (w 0x153c2c64e0b81b6 0xc6e2a7831a9c1b 0x23f26d2cda50cb1 0x1fa439c4e0f90da) (w 0x384e6e182729c23 0x167c70ac9df0e71 0x1d1c35584db1136 0x38661fe8d749c2f)))) (q (q (q (w 0x167c6ba83fd129d 0x16a639c85a906ca 0x50431b840b1309 0x226c4a7c6590276) (w 0x1ce435585a9181a 0x1cec23886aa8b53 0x107432c44718b52 0x51c39d81310282)) (q (w 0x11c40ed84710d92 0x136c44d86c902e2 0x14ec70b41db8d56 0x4cc39d81db0e82) (w 0x136c44d866e883b 0x76c3a0853b0e8e 0x21b451b44718d56 0x1d2c5a982871962))) (q (q (w 0x17b460681f508e2 0x1aac26d889b09d2 0x1d04089853b083a 0x253c39c41db83b6) (w 0x226c0ed81470e76 0x226c70a41db883a 0x4ec31b441d8e8e 0x102c44d811701c6)) (q (w 0x46a238c10f0282 0x1aac0878c0d1136 0x253e0e38ae48b53 0x14ec6fc4985954e) (w 0x102c12a87cd130a 0x17b460681f50b52 0x76c35586c908e2 0x43c08982870ac2)))))))) (q (q (q (q (q (q (q (w 0x4b432c44718e72 0x258c39d45a988e2 0x93429d87410266 0x1d1a6fcc7490c26) (w 0x166c6fc8e159c2a 0x76c26d889b0e92 0x1aac23886590b52 0x11c644d858c83b7)) (q (w 0x1d2c2cb86ab09b6 0x76c60a45a983b6 0x5e462241db8b52 0x1d0c2aa8dd48b53) (w 0x37562cd8748982b 0x14a43a483b90d11 0x1cec09686131322 0x37cc15386590266))) (q (q (w 0x96c0f8882903f2 0xd943a181d109d2 0x4cc39d81310bda 0x38126f9c2a70cb2) (w 0x1a226fccdd50802 0x1d245e08e178a52 0xac41268df90e96 0x184c093863709d2)) (q (w 0x1cec09885ed025a 0x37cc15386590266 0x37e608986c903b6 0x23b614388ed0e95) (w 0x1964099873b1bf2 0x44c6ea8c15054e 0x236260ac7430d92 0x23b4158824d12c6)))) (q (q (q (w 0x4b409986130e76 0x1b241538df30cb2 0x1d1c29d87410e86 0x3842476c11303b6) (w 0x3054476874309aa 0x135418d49638b3e 0x14a42cd89128637 0x1d042748bc10e92)) (q (w 0xc6c3a586130a76 0x23b44b1873b028a 0x1b243a18c150e8e 0x19c2489c11311db) (w 0x1d0426988d909ae 0x13a4283853b1b1e 0x76c4898e07035e 0x1ec2338c1130dfe))) (q (q (w 0xa1c70484d313c2 0x236637f8e07035e 0x118422081f30a21 0x13a42698271042e) (w 0x7ce37f8e07035e 0x47c090840d03dd 0x134c0f987b0881b 0x1d1c37f8e0718e6)) (q (w 0x244c33888d9035e 0x7ce08984e903b6 0x1036153840d0cb1 0x3e4090887b03dd) (w 0x12dc23e87c090f7 0x103443d8dff15d6 0x6bc4cf810b14da 0xac1c08304881b))))) (q (q (q (q (w 0x4cc09081ef1496 0x12dc3ff8aeb0646 0xcd420687b1121e 0x80c0f989e30216) (w 0x9c45368ad7146e 0x6bc33888d9133e 0x13a436486ff1226 0x4620f9c11303b6)) (q (w 0x2bcc06d8659054e 0x20a4340899f14da 0x381c0f4805103fa 0x1b2437f81af0f82) (w 0x44c0ed81d104b6 0x2fa0edc1f302de 0x69c0f9c9910476 0x44c0ed88ec866b))) (q (q (w 0x140c1a4848283b7 0x12340bb840d83da 0x25e2338c681183a 0x15d243dc1ed09f2) (w 0x168a46cc28912da 0xddc57248ed835e 0x1d0461e84a09227 0x258e64b87430e8e)) (q (w 0x140c40b8a4b06fd 0xe842a484850a52 0x49c099873b170a 0x3634309810d0262) (w 0xac448984c9049a 0x163437f8205050e 0x27aa4bcc8ed192e 0x21ea60ac8150916)))) (q (q (q (w 0x43403e893f0902 0x8fc40b8bc30b1a 0x325c4bc86711196 0x1bfc56b8c9911da) (w 0x81415889130992 0x2e14218487b850e 0x205c1fa8c150e76 0x137c3918671047e)) (q (w 0x244c25c896310f6 0xa1c1588ad70336 0x1bfc64c82051b1a 0x1d1447687430e7e) (w 0x205a43dc11303b6 0x19c460a8963847e 0x814158873f0dfe 0x261c3914671850e))) (q (q (w 0x19640a385ed0ce2 0x12843a045ed8266 0x66c20584b90bda 0xac456b81331226) (w 0x8146c682870e76 0x16042c2859d0b6a 0x325c3a187470dfe 0x44c0ed874511da)) (q (w 0x12041aa45b590f6 0x100c2458b148903 0xbf401245ed902a 0x5dc70181ed0906) (w 0x16d43a44025891a 0x19c67048ad68b6b 0x1d1437f811309ee 0x8746b5487b83b6)))))) (q (q (q (q (q (w 0x2aac25b84f9121a 0x1d12476c1af0962 0x140a4bcc1db040a 0x25e4534887b11da) (w 0x1d1408981af0962 0x304c576487b83b6 0x29a470448ed89fe 0x44c37f897915ae)) (q (w 0x38244ec88489827 0x280c2f081ec93b3 0x12144ec4c1580fa 0x69c4bc8cf115da) (w 0x16545fa887b1826 0x76c3a281130faa 0x16d62a085b50e96 0x58c37f89790ce1))) (q (q (w 0x76c3a287b1142a 0x44c2da844f035e 0x2d1c21d8a4a8b6b 0x19c625f873f0dfe) (w 0x19c443dc46f09f9 0x2b9411d8a010216 0x12fc14389c9164a 0x76c3a2844f0226)) (q (w 0x21ec3a246718f62 0x1d2243dc7b103b6 0x12a413882171836 0x31cc22784410e8e) (w 0x15224ecc1130ce2 0x184c5c68a1584a6 0x1cec2008637026e 0x306e1b88dfa9827)))) (q (q (q (w 0x306c39d8c131ae9 0x31cc3a58bf50b2a 0x276443d88d106ae 0x16d4355889b0d92) (w 0x1ec423081db0e8a 0x16542b3487b8ce2 0x295425c874917ea 0x44c43d82791c12)) (q (w 0x1d2c3d881db0e8a 0x37ea2b3c67118e6 0x19c62da86ab1136 0x1cea238c5b508e1) (w 0x1d1433883711b8e 0x2ed439c487b83b6 0x1d2c1b8873b06ae 0x19c41b7873f16d6))) (q (q (w 0x1aac23884e10e86 0x11c60ed87450b6a 0xa343a583fb10f5 0x44c39c8e190c6e) (w 0x19c41b8873b06ae 0x304423881db0e8a 0x139c20e44718e8e 0x19c62da86ab0e46)) (q (w 0x2a9c0ca8b5f04b1 0x32642818b530c52 0x78c1a94723850e 0x13b41a841e38906) (w 0x29b413984ab01ee 0x78c17787ff0442 0x10762da841c89db 0x1a047048a5d09d9))))) (q (q (q (q (w 0x72c2b38261041e 0x76c3a2850309fa 0x13843a087430226 0x16d4355841d09ca) (w 0x163220ec67108e2 0x1d0c64b84ed89c2 0x1d242428c0e90f7 0x123470482b1049a)) (q (w 0x44c0ed8745083a 0x276425f872293b3 0x76c3a281130a02 0x2c92391c4710b6a) (w 0x8843e449d98a66 0x2e4a3e4caa50ffe 0x226c08d8a75182e 0x196460687390b6a))) (q (q (w 0x1aac257831f0f92 0x123410586811c12 0x107439184f70426 0x16d42b384710ce2) (w 0x11c608981db0e8a 0x31cc23884ed0e85 0x82c27b868113b2 0x1aac44d81130e46)) (q (w 0x1d1420e848d0b6a 0x293443d447183b6 0x226c39f872309ee 0x19c42b385b50d56) (w 0x76c3a2841d0916 0x139470a441d88e2 0x1aac44d841d0e82 0x16543a4441d8b6a)))) (q (q (q (w 0x232c25f886488e3 0x36922b3c37715ee 0x5140a38133181a 0x1cec2da86ab1136) (w 0x107620e87490b3a 0x30ac58a843b069d 0x1cfc37f850306ae 0x83c158819504ae)) (q (w 0x44c20e8681050e 0x220a1a7c1db0e8a 0x584265820b0a76 0x16d60ed8745083a) (w 0x6e4597822715f9 0x2c9440b8045097e 0x88c29889111402 0x1bfc14385b5069e))) (q (q (w 0x44c20e81db0e8a 0x46c05980dc844f 0x219413840b38232 0x153c27640dd84e6) (w 0x19fc059814e869f 0x121420e85070dfa 0x12343a0817109ca 0x196436481db0e8a)) (q (w 0x2e344d040b3981a 0x4b4099814f8e76 0x51c0a0814e8b6b 0x1d2c23885b50166) (w 0xa1431b834f044e 0x89c3a584711c12 0x30f470640b38226 0x123461981af0e86))))))) (q (q (q (q (q (w 0x11c412d88291c12 0x76c3a282270e96 0x2ce08980b30036 0x53e2b5849907e1) (w 0x1cec3a483b90741 0x43409681330c26 0x76c3a286c90166 0x14ec46140b3890a)) (q (w 0x2b5c0ca834f835e 0x226c102884915b2 0x10740ed87450dfe 0xe8605982270226) (w 0x11c420e852d1bed 0xee61d082270e96 0x6c56c834f15ad 0x89c20e86ff0772))) (q (q (w 0x2cc08981db0e8a 0x13942c6434f8742 0xd3c0ca82b08933 0x13943e140b38166) (w 0x9c40cd88c9069f 0x365a296c6810446 0x1d141d080b30772 0x382429640b383b6)) (q (w 0x141c364820f0416 0x44c0ed8745083a 0x25e4355889b03e2 0x1d2c2388df68743) (w 0x1b2427282a5044e 0x93414282b08773 0x10741dc8c2688e3 0x14b65d788ec8773)))) (q (q (q (w 0x6bc0f580870a05 0x1bfc11380b30a5a 0x1aac0ed87450742 0x2022dac1130772) (w 0x7ac5eb89ff01ee 0x1f94292821c8c27 0x8c2da861312ea 0x14b40d781e903d6)) (q (w 0x1bfc20e82270166 0x1aac1d081db0e8a 0x18da2dac1130772 0x9dc079873914ea) (w 0x1f943ff865901be 0x8c028887d105e 0x14b40d781e903d6 0x1bfc20e82270166))) (q (q (w 0x1aac1d081db0e8a 0x2ce2da81130772 0x2122089c84f0cd5 0x268c33441db84aa) (w 0x89e32b865b0cca 0x20544268c8f0b91 0x36bc2ba85790e2e 0x1b543678497097e)) (q (w 0x2e7c3ef43a18db6 0x179436080590266 0x82c10986a101ba 0x213428081f1040a) (w 0x15d42bc89fb13de 0x1b542ca86db0b02 0x1b4c42d86d90b36 0x17941c5864e8773))))) (q (q (q (q (w 0x4fc31681470266 0x814209438b8d96 0x2cc17a864f084e 0xb9c18081470266) (w 0x2054171860905ca 0x1b1c6be8993028a 0x1b3c201884d0716 0x1b6c264885b0b0a)) (q (w 0x1b642cd86d50b2a 0x3743ee86c08717 0x7c410284130d42 0x27bc09988890c9e) (w 0xdc46be83a505b2 0x216c36781470346 0x1b5426484cb0da6 0x1b6c1c585770b36))) (q (q (w 0x201a1c5c6d90b2a 0x4cc2f2864f00ae 0x16141c586c7028e 0xe2e42d813f0c5a) (w 0x35f41d2c3591029 0x101c42686c71326 0x1b3c1c585790772 0x1b6c2cd86d510b6)) (q (w 0xfda1c5c6d90b2a 0x4cc42e87b10fe2 0xd6445285310773 0x27bc43885c9040a) (w 0x27ec1b88717102a 0xe846d785750af2 0x1b3c1c58497097e 0x1b542ca86db027e)))) (w 0xe2e42d86d90b36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,44131105699797614385815567),(11,118209916428351),(13,11677450286),(18,596756922740528242234702028969),(24,4888635183947949998675866315522182),(30,586846450401634976841080094856),(38,10603716638),(39,130302598029450),(41,316950433269082905423695798354),(48,842269899086766219),(49,936862535235281035),(50,1008924522420543584),(52,42041744291720667438282244645521866783),(57,8892375592454631850127),(69,515045625190701289732029251739),(70,133049564938337),(77,7600770212331275804806),(81,132503500611645),(86,316945899096174978375140761625),(89,1753174),(91,8928940288138948984946),(92,8412566580757278351528),(94,3210012722792375926809),(95,76473487395749536770457772),(98,72846488553454369823391887),(99,103366643605651),(101,1062978719844016334),(105,3246739559059535568903),(110,8633923006042299809964),(111,16912728127),(119,8264825944947636494359),(126,102265185861787),(127,8412728724089973891266),(134,16174530623),(137,138549069357086),(138,17044175241230),(139,34086941048854),(140,34086941048846),(141,34086941016078),(142,279240221072211982),(148,14563532854),(149,4243188036150737166358),(154,512565815771121345115649622159),(165,262466865186225998015146319882),(166,11289920815357093109778),(167,2596457951153568316700270065582106),(168,873790146729820294),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,14315123789751604543522),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,107214464712872),(185,9335151511563211866289),(189,95668787273862),(190,313095504809186272934324138565507451306119),(191,126455112851590),(192,72846488503903778604712080),(199,8486344543253510054022),(201,1135040160829710414),(206,129206173704365),(207,1134993975368638494),(209,1085491220020134095),(210,14905523218638552064018),(218,837765199746654346),(219,70730646913613845308473515),(220,1053937981860438154),(221,1053944578930204810),(222,1053944579064422538),(224,309521584070648515997811310680),(231,932341339932188702),(233,549472143847866410),(237,1085470876437438617),(241,70126220951338424833982641),(249,76473487395749536770449580),(264,4612122915424226746393),(268,1008893734148317239),(270,129207784038539),(271,76171182131329593450250374),(274,1139540462862295197),(275,599233708775341703043404251162),(276,3948013091778883608607),(277,133053390684339),(278,133052988022930),(279,133053390676114),(281,3579078218551902052378),(286,1139542662825058485),(288,1139543762471190740),(295,4501523500931586908202),(296,842270998598623371),(304,132506722099345),(305,5829873755908324417586),(306,481918149437243418),(307,549471593488007194),(329,101166815223965),(332,8892380109248801398926),(333,4243161012903637934105),(334,8892357580805304238225),(335,516155),(336,563003285641355293),(337,50031738740750),(354,14794739153262386675778),(366,8929070911222122234002),(368,12027736546106405347334),(376,1035945575865450695),(377,963883583378350214),(378,72846340956976084891861126),(379,69521130771167260737863874),(380,1053956125546889354),(385,7416487435122425118868),(386,936862535235526815),(390,537330963343554408828233695367),(391,1139543212648267963),(394,70730425516595133094027278),(396,391845605254864921),(397,68727060914238),(400,128657693196491),(401,121509860958346),(402,128656552321162),(403,128656686538890),(404,35365323348697714247786518),(408,8892366596801457397960),(409,7489941093911238008861),(410,5132048865247069841195498600784043),(411,62871780364736984255660168),(413,316949526390169680675022168090),(414,495439944778072134),(415,32342344752912631104413710),(416,463918595744325646),(417,11677679679),(418,1058459725644046478),(423,3800308532600855978026),(428,132506990485703),(431,86866855059519),(432,8671005645373866885254),(433,1139543762806735053),(435,3947959048583220944913),(437,76171219020333936612565192),(443,139104060121269),(444,9335142488417951441051),(445,9335137971074227364009),(450,626470808561485763231843156162),(452,1139543212648169648),(453,12617523254),(454,1139544311153000629),(456,8892272009660182266008),(458,117661972979858),(459,133055135768722),(460,102816283861146),(466,626470506366924347722572554434),(470,48384350765126),(471,48384350765078),(472,48384350666774),(473,47834259308566),(475,4612231017210325721117),(476,189339183993120170386785055957319537195957355554242704),(479,68915671611061580860604555),(484,1058460275534569670),(485,8892357580805304344770),(488,8412692696941886718105),(491,47757034504805478029271062),(492,837719562094108694),(493,1139543762806472877),(494,73753109108664451861070002),(495,123159866687640),(497,98967590600758),(500,98967590600794),(502,549489738181656650),(503,549489738181656602),(504,549489738181591066),(505,4501523517975896342554),(514,62128917282895),(517,117658348617751),(518,596757225156504630374375481510),(520,138553499295900),(521,783705503623798799),(522,138553297805468),(523,4722884457306442653758),(524,76169927396920721639481431),(525,62128917250127),(527,517964540790104138),(528,481935743771074586),(529,9298248979925070422062),(530,436899197137412125),(531,391847254522273806),(532,1080980472493310064),(534,932356186829086859),(535,53332488683600),(536,70375254491224),(537,70375254458448),(538,62128917250065),(539,4464621025928092524561),(542,8486515703133926711498),(546,4612203964823819771933),(547,544999333096251417),(548,851243555451494426),(549,4243237584543737667631),(550,1859799),(551,16242262243),(552,12416393279),(554,130307833077937),(555,50031738740758),(561,123156980039743),(563,76171219020333936612573384),(564,4464630027627574779929),(565,4058752127206894788655),(568,102816149643321),(575,41875550232383128860478830525384286350),(576,1040445326933418126),(580,1139544312226742453),(584,932332544376094855),(585,128108541313192),(586,131957033337000),(588,576527829425438767),(589,316950433490448340107867422763),(590,576527829694210110),(592,36876480744838482845556778),(594,121510599245976),(595,1085463729074946190),(602,74055672631994578025996458),(606,1058442130840871051),(614,1135039063399416012),(615,1080994218401956012),(616,1135037413930541228),(617,9298240006267967209642),(629,1085485721589465289),(630,576527829693874223),(631,544997684567400496),(645,968387730009702535),(647,4501528034770401583191),(649,4280162600086766542898),(652,76171182131347188388061326),(654,1049405239536902200),(656,4464630029828476837910),(657,129207784521837),(662,623994626214584608231733461167),(666,138554908754132),(667,138554908754100),(668,134706416484532),(673,316950433490470847659435851833),(674,1049465718582927530),(676,544999333096521784),(689,139104463184045),(691,76473450263543670596026540),(705,15772459210),(708,9335137998015013961932),(710,70376932360254),(712,16913399937),(713,131957100494959),(720,554643081245540164553937305622),(721,1139543212648317098),(722,4501442453182267760666),(723,1008910232930467870),(724,1040445325121503367),(727,3318037),(728,132506990485680),(729,102816686686381),(731,3186995),(732,1085481323207401670),(733,80273610948675),(734,132506990739625),(735,1080994218401956011),(736,711649014735487006),(737,1035908187906162790),(738,1089951383434608754),(740,132503232192566),(741,1080944184179867760),(742,8892326058356624605360),(743,124807925784691),(744,702641815480746012),(745,138548934877277),(746,80273610948728),(747,1053922586415644778),(748,15705358563),(752,15637995687),(758,626470506182456906985476997296),(761,810742502202146832),(770,684627416971264024),(777,4178656755611262944001057986052230),(788,1139513522478481561),(805,47832447049754),(806,8633760840166997958711),(815,14351864145614343323654),(823,563013182924111934),(825,80273610948662),(827,563016481593212990),(828,414381198463688735),(829,963857739552661584),(830,927821796849270862),(833,9298248963432396005392),(835,8892389116998885998797),(836,4464634536725028732953),(837,564559297458018821956389093522),(839,68725987041368),(841,36573806509518714615291935),(843,4612181467718820020255),(844,8634008563437687357575),(845,133053592002706),(846,4612194984014454849553),(847,1135006073687965820),(851,11678195775),(852,596757225045801650684908077250),(856,16912441398),(858,15704481846),(859,128656685785142),(881,1008923976758140986),(899,85221748457502),(907,626470506330030859573341421744),(916,5276264235128024588330),(919,4169428061659701846030),(926,72846414644858892733243558),(942,3800308533151081578543),(955,4243188036150669828125),(958,9298248983227028275317),(959,128658297176175),(960,131956831428710),(964,837755296758882326),(974,131956832059503),(975,1026942225639678146),(976,113813011112078),(977,131956831797359),(978,33247747651866065744683025),(979,4058747620858488348719),(980,1035951069798907993),(981,1080987066072694873),(982,6420237140058287759494),(983,8264979067335235330075),(984,16242229475),(985,1035930175721955355),(986,8855473062466563088465),(987,8855148803293056737310),(988,576527830096863294),(989,15839617219),(990,119311374639250),(991,8744783628215627874498),(992,1058448728514674830),(994,1062978718233125003),(995,1080949679992873053),(997,8486430102296889712670),(998,842274846687830140),(999,15704998011),(1000,131957100691567),(1001,5132046386344455527119172654457026),(1002,15503130710),(1003,133056142303399),(1004,517963990832963654),(1005,76473487395749536770457777),(1008,517946396499173398),(1009,1026919683100868776),(1010,8965991420966902775942),(1011,932354531118497878),(1012,576521232624345150),(1013,1085492866602901675),(1014,1062978716488294539),(1015,279253415547314190),(1016,86871888846983),(1017,139104596893867),(1018,1139543212648366288),(1019,1085497268139466959),(1020,1139543212648317130),(1021,132505983885488),(1022,1139513522008596634),(1023,963850593868234838),(1024,9298086833846011830353),(1025,436866208030179342),(1026,711654513233035355),(1027,279252865791533070),(1028,16912957563),(1029,80273610948698),(1030,1134987379708313724),(1031,1008886590141939808),(1032,837749804301860922),(1033,414381198463688733),(1034,9335079445721964413122),(1035,139104597278907),(1036,9298240006267967250602),(1037,4501523521823851372599),(1038,4340945734234271566198495974178830),(1039,67705712395414326200385558),(1040,1139544862318485724),(1041,16980418780),(1042,963857192078991494),(1043,123159664336950),(1045,265742617940377622),(1046,1135006074023149614),(1047,932341891634380959),(1048,563016481593065532),(1049,626470506330030859574079668393),(1050,544965794837291033),(1051,16980418748),(1052,139100771729562),(1053,842260551895662682),(1054,1058448728581857446),(1055,788217356300238987),(1056,842269348257251467),(1057,8670843516337842946223),(1058,1062978718233223343),(1059,932341340804694166),(1060,132503769120943),(1061,1080977169931051089),(1062,8302030243594234626102),(1064,252231819058208790),(1065,9335137992517120303182),(1066,15033442429),(1067,123155906568222),(1068,16107962497),(1069,15033442358),(1070,62871780463815627174445190),(1071,1035945575462789254),(1072,131956831969391),(1073,436897548205604886),(1075,1080992564033478686),(1076,1035941174596984862),(1077,1053955573106466846),(1078,6309281903255759478798),(1079,576529479162880059),(1081,1035945575864721494),(1082,8634085096041432768608),(1083,1008892084880662555),(1084,126458870636646),(1086,932347939015483531),(1087,4058499894839288782865),(1088,62265509583927458401476746),(1089,1085497268004847784),(1090,1089999766509469807),(1091,594267439737468380210417491995),(1092,132505715417264),(1093,131957100232815),(1094,131953073193023),(1095,1085463728604979342),(1096,1053965469784858720),(1097,138553498763357),(1098,129206173802669),(1099,37783396492999086157029405),(1100,1080987070167130256),(1102,1040445877024571527),(1103,12416557208),(1104,4722911482202070384665),(1105,517946946456313882),(1107,409860005374976025),(1108,8707908161061572706400),(1109,76171219020309195453202601),(1110,83569393999926),(1111,8744333213820420489264),(1112,517946396499173414),(1113,118761685803158),(1114,126449877377063),(1115,4722911482202741473305),(1116,1089973925906169995),(1117,76473450484243692709707952),(1118,124806650757288),(1119,968387732895285383),(1120,38689795687284129957011473),(1121,76171219020333934464827560),(1122,131949046661206),(1123,1135037413930401964),(1124,7651246166),(1125,102816753819802),(1126,932356185352691847),(1127,576514084792033297),(1128,8053899350),(1129,932336942758183047),(1130,16308437078),(1131,8892357587952331268290),(1132,1139540460647653546),(1133,563012083009585200),(1134,7651115062),(1135,134706416525492),(1136,5132029055486136986701179913887948),(1137,806178421851078678),(1138,114363102224523),(1139,55617081532716367766978652),(1140,4722911482202741465113),(1141,132506722107567),(1143,936862532081139847),(1144,4612235524110098776114),(1145,70375925309487),(1146,4464503913093844484121),(1147,53199193063047703353057306),(1148,8633913992245169733770),(1149,806178421918326806),(1150,139100771664026),(1151,9298244482926741102748),(1152,1053944579064004651),(1153,355818457503318033),(1154,76473450479740094625972418),(1155,463901001410535438),(1156,33249260347934903093248014),(1157,252231819058208793),(1158,1058448728581857422),(1159,129207784136843),(1160,139100771729578),(1161,1139543762470928569),(1162,9334894772294490751122),(1163,43433863667734),(1164,139104060407989),(1165,103915594293390),(1166,96218677321870),(1167,7969961829222340280455),(1168,936862535503962271),(1169,851247403742150698),(1170,8892393619499203035336),(1171,8412728726839155589314),(1172,1085497267669557417),(1173,1026919682631073959),(1174,71633577741666679998275676),(1175,71032804631086303169601739),(1176,128656685785178),(1177,33248374904215516744073233),(1178,4243233079294842822703),(1179,4280162589091381600311),(1180,833200019615399958),(1181,1058442130840731787),(1182,4612194985665601798224),(1183,932356186829086879),(1184,1085491219147604166),(1185,1103452285570842680),(1186,596758131740184380453814927567),(1187,102815948423322),(1188,4169450592853052227601),(1189,139104060383445),(1190,596749969572003696644192960572),(1191,9335142475773030801579),(1192,391843957598208031),(1193,127005338452137),(1194,30238650351641),(1195,131953878589552),(1196,16242262139),(1197,391847254522282009),(1198,4501442453732627988506),(1199,69518990574998207399870495),(1200,32437673607190),(1201,1139531664554664117),(1202,132503299317935),(1203,1040440927142142094),(1204,3948017612972643049501),(1205,12416565311),(1206,134702725243050),(1207,436896997308817433),(1208,32437673631766),(1209,102816686661805),(1210,1058448728716075162),(1211,576519582283063358),(1213,8486430085806564032559),(1214,64987400652645378418655366),(1215,409875398537764893),(1216,130307229155533),(1217,5132046387855612801634709605466281),(1218,76473487161536517422612653),(1219,355818457503285265),(1220,563016480385097753),(1221,8929151952371149840465),(1222,76473487400253687496032457),(1223,783679667718053917),(1224,9335151511563211866284),(1225,1053956675907190982),(1226,8929233021562958790748),(1227,70376932360251),(1228,102265252479034),(1229,711654513434615946),(1230,1089956880120168541),(1231,1058449279075868826),(1232,576529478290440221),(1234,1139543212648112327),(1235,806175123316138009),(1236,53332287078425),(1237,9003105606939358675099),(1238,11678236735),(1239,1094506661450473502),(1240,544997684231815238),(1241,508950193568473105),(1242,576514084456497177),(1243,1040418383730794526),(1244,1035924132972314758),(1245,810743601982406702),(1246,3357699268669660700697),(1247,576529479162880062),(1248,409844610467282958),(1249,8929066403223441719442),(1250,1058448728715944075),(1251,1085491219147604103),(1252,139104060407995),(1253,391847256132935694),(1254,76171182131326297667141807),(1255,851283146058317978),(1256,4501275802401184669725),(1257,102816485294234),(1258,544999334170386520),(1259,4464621029226963132433),(1260,1139540462392533173),(1261,4888640139939974756698420328022192),(1262,123706735583278),(1263,576523981604741182),(1264,1058472918575866025),(1265,139102986346675),(1266,562999985160208413),(1267,4722911482202070376473),(1268,8744553898448700424272),(1269,1085495068646301872),(1270,8855364980475297538140),(1271,16443408563),(1272,1040440927074992270),(1273,102265252167696),(1274,1053965471932342368),(1275,9335137998015349260457),(1276,1085496717980852429),(1277,1139540463198052540),(1278,1139544312227045589),(1279,7158129430352400441490),(1280,1139513522210095258),(1281,8634008580482332352650),(1282,576523981604872254),(1283,1103515515208163498),(1284,113813011087375),(1285,85765866643470),(1286,70376126898235),(1287,409871000759820319),(1288,396364601467985990),(1289,6936818042707483484191),(1290,4464634536726706446361),(1291,562999986703556637),(1292,1139543212648267957),(1293,132502896558222),(1294,1062978719844114637),(1295,1139539913106481325),(1296,1089973925570625682),(1297,1139543212648243401),(1298,409875398806396959),(1299,576514084523597841),(1300,4722929499351238410332),(1301,698125016411553834),(1302,123705258917912),(1303,4464621029226963197977),(1304,1053941280395296874),(1305,129205167038618),(1306,86871888093212),(1307,1089974476467503274),(1308,1094478076094881962),(1309,8670987641421523443850),(1310,626470506330048875623198916802),(1311,1139544862049927341),(1312,1139543212648112304),(1313,1139544862318100653),(1314,508960090381344785),(1315,47832447049742),(1316,1026919682631098536),(1317,123160135016604),(1319,8670987639222433071242),(1320,139104597401773),(1321,68915929865478614002499726),(1322,132506990731433),(1323,932341891634348177),(1324,13356040359),(1325,128108541042822),(1327,9335137998014879834326),(1328,64383048328715367900954771),(1329,1094477525197996179),(1330,16107184218),(1331,10603937855),(1332,1040428282691272873),(1333,927840490828922958),(1334,103366643761299),(1335,8744810635517526139046),(1336,1008923428546789520),(1337,101716369547318),(1338,409861653031788558),(1339,134706416214162),(1340,623989484368605526240795426864),(1341,873796744135131270),(1342,14429241398),(1343,563017031751680062),(1344,4612231017210728341529),(1345,752135226322731030),(1346,7158124910807975280774),(1347,113812541137055),(1348,64987400589595533726965899),(1349,968361341193633882),(1350,62871780211578860045393958),(1351,16913350779),(1352,896276805899272230),(1353,9335151502765642449052),(1354,72543814313632103021019278),(1355,6530642832140206948390),(1356,132503702012077),(1357,4243246591743059877926),(1358,1035941169227751463),(1359,117657945956491),(1360,1035951066040360999),(1361,9298244509316563935374),(1362,1040445877024710791),(1363,1089974476467544234),(1364,1049465171377447046),(1365,129207784546474),(1366,927828394320977935),(1367,10603716655),(1368,702640713217318928),(1369,8855274911783164182555),(1370,1085496717980573866),(1371,1089970077414260850),(1372,1026919682966675591),(1373,68915929865480813361356946),(1374,8412526042313250930856),(1375,837768498281513018),(1376,1139543212648358057),(1377,12482986047),(1378,549472143847800858),(1379,128658296397871),(1380,36876296268389995665547306),(1381,68727329415222),(1382,12483674158),(1383,12483543103),(1384,36876480686282890522845210),(1385,32342344752912631104512026),(1386,846779545692659851),(1387,7158183480145401471146),(1389,85765866643483),(1390,133055739748507),(1391,810742502202261534),(1392,72544035390790774529916958),(1393,16241762427),(1394,1139543762470928564),(1395,103366442475689),(1396,2914864813214439653390),(1397,7490224873471770607772),(1398,9298244509318241452204),(1399,1035924683063902376),(1400,842260551761551502),(1401,7158151948349799022735),(1402,123159127793742),(1403,102816753819818),(1404,101716571013289),(1405,9335142475223274987690),(1407,968370137823658119),(1408,842269349196808334),(1409,648561780674912271),(1410,16913416315),(1411,95667175809040),(1412,3800466176732373311510),(1413,8264857502583775559738),(1414,508960090112909329),(1415,702645111263797276),(1416,83569394008153),(1417,486447588594638895),(1418,72846340947976033335263408),(1419,436897547668676625),(1420,12482764847),(1421,626471413208682846405227020459),(1422,4243215040154167599151),(1423,8264979100320718872634),(1424,702614874425614390),(1425,1139543212648366256),(1426,139104597409979),(1427,68915671597550781978534031),(1428,8892141388229699272872),(1429,4243188036150669795353),(1430,1058470170803527855),(1431,73753441168072177142481074),(1432,963853886832238615),(1433,123155906297919),(1434,131951999451199),(1435,1053944571010342955),(1436,16241369211),(1437,8264843986837359870045),(1438,623994626140594960057253593254),(1439,391856601981771793),(1440,1040445325188653191),(1441,96768768532615),(1442,8892141388779454971934),(1443,76473265980763713637466300),(1444,606663768154312136763654136002),(1445,1067478468093370536),(1446,138549069307934),(1447,8633913992795529773222),(1448,1053944579802652841),(1449,139100771778736),(1450,133051511169054),(1451,69517477865425720410857519),(1452,1008905284121591904),(1453,70729023428980979902242951),(1454,711654509138894875),(1456,72846193360509896266252482),(1457,1139544862318485692),(1458,510079054068609174386283765802),(1459,68915671633582329186009230),(1460,86869673861150),(1461,76473450479740094089068732),(1462,579425458483167335003517681831),(1463,68725986951197),(1464,1053929179525505054),(1465,7896044219949998620695),(1466,1135009371282956318),(1467,16913268865),(1468,963872585039945786),(1469,130305752514731),(1470,96768768655499),(1471,83568857112630),(1472,131957033410728),(1473,5608467799828595417175),(1474,1008923974476701785),(1475,123155503587415),(1476,517963990832963606),(1477,5829855740962542395422),(1478,123159664853081),(1479,7896134288640320413774),(1480,8929233021562488823895),(1481,117657944973335),(1482,1085466478122352670),(1483,127004197142558),(1484,128104850071694),(1485,532372856252041408883350126726),(1486,579425459516324627911827079302),(1488,842269899086880907),(1489,70730536080009972552138919),(1490,52896666536813259746492494),(1491,58639839069350577686372486),(1492,98967925956662),(1493,1139531664621772981),(1494,927828388281180175),(1496,76473598022154291630325941),(1497,70376462598203),(1498,576529478290464848),(1499,66526963761232),(1500,576514084792131672),(1501,134702792351920),(1502,1134990677303369817),(1503,15235178663),(1504,9335151511563211858072),(1505,128657693171867),(1506,103365905588376),(1507,1035926881885814886),(1508,4612231017210392829981),(1509,114912791191690),(1510,1049399193229869094),(1511,8928935786188119097391),(1512,15772459214),(1513,16175112368),(1514,4746653364357731243776642494054534),(1515,873795096478441611),(1516,86867861291024),(1517,126451890642983),(1518,76473450479738993033724076),(1519,8265069165717538734161),(1520,563016481660272696),(1521,1139544861244358813),(1522,68725987016758),(1523,1085495067438088337),(1524,1139544861244530869),(1525,4243161012903638130713),(1526,1026919682966675598),(1527,98967590600824),(1528,8929233055646141317142),(1529,896269658066968598),(1531,87421510336535),(1532,1094476967924981783),(1533,36573806464468972835561497),(1534,391843407305367569),(1535,247725470450499606),(1536,128656685785135),(1537,34155954712645875041427470),(1538,1103501220080320664),(1539,1139531664621740208),(1540,792729753027199111),(1541,86869472370714),(1546,70730757562536047005655178),(1548,932341891634380939),(1551,1008905284121591937),(1552,1085496716705767594),(1553,932341891634348167),(1554,72846340947968886174138544),(1556,770182610516664346),(1558,265742616665235481),(1559,70376127029307),(1560,14361845782),(1561,1049465168827113642),(1562,1085490667579646081),(1563,932341341543014539),(1564,68917073743777711762563266),(1565,7600743184685123510364),(1566,1053968771004096598),(1567,391856601981902879),(1568,4501523500931586908186),(1569,9298086838245400772705),(1570,932341341542989959),(1571,131948845293658),(1572,131951999590430),(1573,126457662529583),(1574,1053965466496622688),(1575,53332354474071),(1576,138546720366646),(1577,138554573062273),(1578,8634085128478770290731),(1579,8264789916150617464863),(1580,68915671611059932532818076),(1581,563016480385097815),(1582,9335061411529963667552),(1583,576514084724998173),(1584,1053965466362183771),(1585,599233708111389552671066538156),(1586,128656685883470),(1587,8634085103187788423230),(1588,1080925489058799642),(1589,8929151952371149709393),(1590,711654513434574991),(1591,1080949679992332315),(1592,4665345431140046061065999055306766),(1594,86869069840414),(1595,837755296758882318),(1596,117653784223767),(1597,7895864064968579342350),(1598,1103507265045233832),(1599,837719562094108699),(1600,123153557487675),(1601,138554572234864),(1602,810742502202245148),(1603,1080962878159519856),(1604,9335119983611940306974),(1605,102265185591326),(1606,9298244509318241558704),(1608,950362888019001491),(1609,1026919682966642856),(1610,1049464069583937707),(1612,139104463233197),(1613,1139513521874501785),(1614,139103456174248),(1615,1053944577990287390),(1616,139100905865336),(1617,15704481912),(1618,128658296496230),(1619,138554170097787),(1620,2914864819260679757841),(1621,8929305058264664997967),(1622,5608355197740800229432),(1623,1135035759562022942),(1624,1080963428250927248),(1625,7600896314764337471503),(1626,1089973375009251358),(1627,9297996781647895527547),(1628,138554706968699),(1629,138553901146214),(1630,9335079424828491792552),(1631,70727916309038398219673631),(1632,15368953979),(1633,8264852966545400717338),(1634,139104395657389),(1635,16241868923),(1636,133051108515864),(1637,12483256374),(1638,927825092632322126),(1639,102262634700827),(1640,837753100084912186),(1641,76169927378906323129999451),(1642,1053939631262097546),(1643,1134992876058189917),(1644,279255614570602510),(1645,72846488427326089177825432),(1646,9298122867041077305433),(1647,9298249007415209754684),(1648,15033442394),(1649,8486186877131357364311),(1650,927820694115704847),(1651,846779545692659869),(1652,3210012717842962784273),(1653,76473487400253688972263598),(1654,76473561164705937755898060),(1655,1008908581582118970),(1656,9298244509318174343337),(1657,1135039612953878697),(1658,8855504605810728960144),(1659,73145768033852542499127324),(1660,1089933788496764957),(1661,1139543212446843053),(1662,599208922918198908310314745880),(1663,71032730677460326423969948),(1664,8855401009271242760281),(1665,7896044216647773003834),(1666,7895909108658951888924),(1667,4612231017210728382493),(1668,927820696128970767),(1669,102264246067216),(1670,103916399558776),(1671,1089975026223218802),(1672,76171182140359338062487722),(1673,8264704347755818401821),(1674,8634040080387332194393),(1675,1035913683047768091),(1676,67705675587508867499802646),(1677,4464630033127280664598),(1678,8486466127797655748697),(1679,9297843626821280489496),(1680,1089999768120082543),(1681,1135035764393869423),(1682,1035951073422860384),(1683,1135033563760001135),(1684,9298167937122211668057),(1685,1053968769125048378),(1686,1053968767111782428),(1687,128658296397914),(1688,8634125679572349976777),(1689,71335294263840300300902575),(1690,508932599234945041),(1691,72846193301955953345216706),(1692,932352336927637648),(1693,1139543762806776013),(1694,272379149696120355717663416337),(1695,126456320450662),(1696,1080990366889271354),(1697,1080990369439408224),(1698,8265105214309727010905),(1699,1080987070233444441),(1700,1053965470590263392),(1701,86871888060443),(1702,3948017612972643278877),(1703,279253415547322393),(1704,131956831354991),(1705,1035907082286850064),(1706,7637740263871517638790),(1707,45943424333390410040934422),(1708,133054732394574),(1709,837749804301860987),(1710,842260551895662712),(1711,8634112134683976319087),(1712,76473487400253688703828142),(1713,8892384612298606108870),(1714,76473450479738993235148974),(1715,1035941176476033082),(1716,1053968767246000158),(1718,70729761217633499822145562),(1719,73450656103665879947215002),(1720,6309142291667310993422),(1721,1080992017096761486),(1722,70375254491216),(1723,101716906541213),(1724,76472970819351584230146242),(1725,7932942221043364503687),(1726,13960339651),(1727,5132046386344455527119172654465218),(1728,16175112400),(1729,56220880265119100404219918),(1730,7158178969948368552070),(1731,510084796982914326715280252970),(1732,128653062004760),(1733,5829819689073430151194),(1734,9335137975472408092825),(1736,128656685858927),(1737,1135035762783256687),(1738,396364601467789337),(1739,132503029923886),(1740,132506519584814),(1741,1085492319867273425),(1742,396364600662482969),(1743,109407313256470),(1744,463901001544753174),(1745,116004383023126),(1747,1085496716772851885),(1748,5829855722268092940312),(1749,7895918115855454847000),(1750,69520835398016121264390166),(1751,15839289450),(1752,510084495378747827149696221318),(1753,405354756144619545),(1754,1053892345885974582),(1755,279249017500778513),(1756,580990743364321294),(1757,71032730677460326759514268),(1758,1089933784067055643),(1759,409857804741091353),(1760,8928737572271593594905),(1761,85216312156182),(1762,1089933785946120214),(1763,114907555831900),(1764,114907555831896),(1765,576527830096527407),(1766,73148867100368275818135599),(1767,576527827814826031),(1768,73147612721771263568625711),(1769,1089972826193207410),(1771,1089933785946120219),(1772,1089939836951601240),(1773,1089999761274945598),(1774,114912589373578),(1775,1089933788496732247),(1776,133056410042454),(1777,391223208147662505839962611737),(1778,5132056293189426508081241330942146),(1779,5132048865549338369752181948137666),(1780,806231754541260942),(1781,579411857440232612752106414135),(1782,279249017500811281),(1783,599219805427561476992711934087),(1784,121509860958363),(1786,1085497266461343889),(1790,78619242389530),(1792,121504625598552),(1793,1085494517749383337),(1794,576522881220706321),(1795,106665178685613),(1797,85215842394137),(1798,576529479163011134),(1799,626454182842562007762509094926),(1801,6936818042705805565974),(1803,9039449585003134386201),(1804,576514084724932637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc1d0c7b10b11 0xdd442682d91042 0x29044fb8daf1252 0x1b3c24b84bf0712) (w 0x193a1bac6d50db6 0x1b1c2f281331952 0x18b4280892906fa 0xf8c14386c1027e)) (q (w 0xe2c14885c9052a 0x166c2ca86d50db6 0xfde2c2885b0db2 0x39c0a381331b15) (w 0x1b2c360813f0c5a 0x161442d82870d8e 0xe2c36c85950db6 0xc4c58986a0883b))) (q (q (w 0x380c0c582f714de 0x35f42818889124e 0x15c420e81a306e2 0x1b4c1fb84b90992) (w 0x1b042e483e306ea 0xe2c1438291052a 0x166c2ca86d50db6 0xdd636c86cf10b6)) (q (w 0x34c21c5c4130235 0xed46b143f7859a 0x9c53d441d8a7e 0x26822dac7c112ea) (w 0x19c636d85c98b32 0x18244d483750861 0x19fe09986cd025a 0x462340c9270345)))) (q (q (q (w 0x113c24146ab853e 0x2e645c046c98a76 0x402391c48309f6 0x4060028003024e) (w 0x26e239dc8991525 0x19fa39fc07d13e2 0x1b3436581271642 0x204a3e1c1330cff)) (q (w 0x10e418847c987fa 0x1632188c43b102a 0xd745db47dd89c6 0x20a625f88448fbf) (w 0xfd43aa8c6f07e1 0x213613c8ac4908b 0x12d626384b514a1 0x56613e827f02b1))) (q (q (w 0x196a13ec23d017d 0x9fe3ec83b118f2 0x213e36b8a470cd1 0x21964e281b31385) (w 0x158409380df0b19 0x1d8426e88550a9e 0xfc242ac7630a76 0x27243b588551126)) (q (w 0x11c5e18325065e 0x1d342ad831301b6 0xa45ea48558ec6 0x118c03e83050246) (w 0x163429e853b01be 0xcac19789c916ee 0x13741928327065a 0x1d342ad853b0ec2))))) (q (q (q (q (w 0x2e82193c8550ec6 0x163406f8463055a 0x12413a88fd16ee 0x1d8426e8855064e) (w 0x1d8c3a6855b0a76 0x7342b884d0864f 0x220c42c858c89a3 0x5840e181c710ab)) (q (w 0xa7c29d876109ba 0x220a438c7630aba 0x2ddc42c84cb0416 0x22a243dc53b02c2) (w 0x1d8c44884d50a8a 0x1d8426e88548a8b 0x281242ac29f0aaa 0x326442c4889853e))) (q (q (w 0x35dc158489b96ee 0x5840b3827b0c76 0x13540fd8764914b 0x118c2c687631122) (w 0x22a443d889a9153 0x23b628d85749153 0x1b9c3b3876b04e2 0x15562ae85550a9e)) (q (w 0x70c2aa81f91151 0x15563b181c90396 0x22a6283889b132d 0x14ac452849b03a5) (w 0xf6c366876b0436 0x226c45484d50eca 0x141c2aa87630ed2 0x1d8c2a2888887b7)))) (q (q (q (w 0x1d8c0b0889b10aa 0x7140e685070aaa 0x118c2c643db87b6 0x59c1418a368937) (w 0x15161ed86e70a0e 0x15140d388910935 0x141c1ed86e71136 0x151626e849a87b7)) (q (w 0x15140d388710dcd 0x14ec3b1876110f6 0x126a2a2c3db0ece 0x15540b0854515de) (w 0x1d8c3b084dd10f6 0xf6e1ed87670a76 0x126e0b084cb1105 0x1d8c1ed855b0e99))) (q (q (w 0x13543f4874c87b7 0x22ea2a2c7690b36 0x5a42a287650996 0x1d8c0b08c5d0e0a) (w 0x15562c58d4e8a8b 0x36723f4c20114d1 0x12a44884855878e 0x145c29285d9164a)) (q (w 0x26d430548718a76 0x15439748898dce 0x126624c87828e5f 0x1d1c44dc3c30861) (w 0x22a605a8de0914b 0x22ee18f81b1096d 0x379a4bcc5950f2d 0x18824d1c7790e32)))))) (q (q (q (q (q (w 0xa9c02649c3985a 0x22be45784ae93e3 0x348426b85a30f21 0x2ada502c7830f62) (w 0x1fd2526c20b041e 0xfa2528c3890322 0x2c9252ecab70aae 0x7c44364ad994ee)) (q (w 0x244c5728b5311b2 0x161c2c584bf050e 0x17c4ac8b05198e 0x35642ab8cab1ab2) (w 0x2bf60a385fa90db 0x2172589c133179d 0xd6413981330fe2 0x2c944f7821311ae))) (q (q (w 0x102420188151346 0x1de418784bf0e2e 0x2f3a4d1c2870e32 0x2c1466389c90812) (w 0x23f24f7c133028e 0x162c0ec819b0116 0x2c1466382870b0e 0x2d5402a813f0117)) (q (w 0x51c2fd81f50266 0x25640e889a30f22 0x13c2590ccc7160a 0x17ec0fa8b211316) (w 0x161c2bf84b9028e 0x25640e889a30f22 0x262e4f78cc7160a 0x12e40a388c10bf5)))) (q (q (q (w 0x1e444c5835713de 0x161c2bf81d11346 0x262e5828959198e 0x1ec423e803f1275) (w 0x4fc0998dbb01f6 0x6bc14388fd14da 0x1f0423e87b09347 0x262c4d186ba93df)) (q (w 0x262e6638b0512b2 0x6bc0f581850f81 0x2c861468ce69347 0x12e425f84f10f21) (w 0x2e7e454878296bf 0x2c142c3857f16bd 0x331c58289c912b2 0x2b46df88dc96bf))) (q (q (w 0x5043228b551992 0xd942fd813b0262 0x161c2c5857f16be 0x1e444c587670eae) (w 0x331c5828959061e 0x332445b8796815b 0x7c4158824d1ba6 0x205c50f8529015a)) (q (w 0x2c14663857f050e 0x2b64c5876712b2 0x191407185550dad 0x374c09d8b551992) (w 0x331c14382b10262 0xd942fd8ae30eae 0x2c141ab83890f22 0x15564ac898b0ece))))) (q (q (q (q (w 0x29a43d848b783e2 0x15fc45b8d7495c7 0x2b41fa898b0ece 0x15fc2aa8d74916f) (w 0x2b41fa898b0ece 0x1d9c2bf8d748aab 0x2d7e05683f51316 0x2d1c196872906a1)) (q (w 0x21b40348a4b081e 0x1de44ac8cc70b0e 0x262c3b387570e32 0x162c00d88b707ea) (w 0x2c142ba83a70336 0x29045b54729815a 0xd425d7c38910db 0x3564098808515d6))) (q (q (w 0xd5c1b2835b0bf6 0x12fc5af810b0f22 0x1d9c4ac8a3711b2 0xa1c2aa80ad1316) (w 0x2166638b0511fa 0x1e441068e050bf5 0xfd43bc8a4d1492 0x2140d58555015a)) (q (w 0x1d9c2bf8cc712b2 0x23a46644bf59316 0x14a43cb814111d3 0x331c36b8b05164a) (w 0x30364c587670afe 0x1b4045806916a9 0xd6c6ac835100a2 0x30342558b5f06ae)))) (q (q (q (w 0x1d9c58284e9042a 0x155445b80ad1316 0x2140d7801b0356 0x58c2c58cc712b2) (w 0x4b4474406997ea 0x2c943cb86690a52 0x1a43c884bf0e52 0xa1c04281af0dae)) (q (w 0x25645828cc70afe 0x1d32034c98b0ece 0x278c0a283f51c0a 0x1d541018abb0bde) (w 0x24446c6884314da 0x1c043a7857f050e 0x25640348557035e 0x10d2036ccc7160a))) (q (q (w 0x1d54099874d1622 0x2145df8dba810b 0x278c08582030bde 0x29b455d820511fa) (w 0xa1c42189110e9e 0x3ea042c1af0e02 0x2140f7803f15e6 0x29b455d89e30216)) (q (w 0xa1c47e89111086 0x2c1466381af00da 0x155c380874f12b2 0x274636406d80d2) (w 0x46c05586ca810b 0x32c4116408b8b16 0x504056cad9097e 0x22c66487cd16a6))))))) (q (q (q (q (q (q (w 0x1b403485571672 0x25646638b0500a2 0x22c0a08cc886b7 0x23f41ad80050f5a) (w 0x155c4ac80851466 0x331c028806d00d2 0x33221adcb55160a 0x1a42ab81370116)) (q (w 0x331c1438aa68117 0x22c1ad4555960a 0x383a045c05116aa 0x1b400d85870242) (w 0x2c1466380510b16 0x654591408b8116 0x28cc0fa8a5d0eaa 0x256409881210bde))) (q (q (w 0x1b400d80690aae 0xa1c0f882b10b16 0x33221adccc7160a 0x2c1466386291b66) (w 0x1ca612680690aae 0x28cc50f810b0109 0x8d41ad8b550e52 0x85c04581f10562)) (q (w 0x2c14663828712b2 0x36c2c581188117 0x331c582828704e6 0x155c383805106b7) (w 0x2c14143827300d2 0x3772045c08b198e 0xa1c66347078086 0x6cc56a48b7960a)))) (q (q (q (w 0x2d4c09882148367 0x29dc0b1816716c6 0x2c141388a6d146e 0x22dc663806d12b2) (w 0x15fc28489e691d3 0x94c39c80b1048e 0x33242c587590a7e 0x1a42ab86cb025a)) (q (w 0x5c454b8b528a13 0x2c142c385090ea2 0x1b2c2c5806d0036 0x1a42ab88e90336) (w 0x31c0914509998e 0x15dc2558a94818f 0x1d6239ccb630aea 0x1ce4474c529195a))) (q (q (w 0x4cc3a68aa70262 0x22dc04589591ab2 0x331c284824d025a 0x1ce60348557160a) (w 0x1424126812d11d1 0x1a42ab81330e9a 0x1d5425c88c08a13 0xd742848b630aea)) (q (w 0x4cc098874d0bde 0x155c4ac85870afe 0x162c036801b00d2 0x142639c8b05116e) (w 0x9fa235c48708d5 0x1d443f3853f078e 0x161c1aa82db08d6 0x22c2c5806d0036))))) (q (q (q (q (w 0x1d543ac85090d96 0x1ca213fc0690aae 0x356402f835b042e 0x2c8c48984ab04fe) (w 0x6c52e8195031a 0x14245aa858b00da 0x2ce43e68cc9050e 0x256466381ab160a)) (q (w 0x356402f835a831b 0x159c1bb84ab04fe 0x1f34664818d046a 0x162c036801b1672) (w 0x6ac582850916aa 0x103a0c6c959198e 0xd14255857913b2 0x35641f4828706a2))) (q (q (w 0x4ec10681470112 0x36dc08d85ef00be 0x6c03485570156 0x2d54045858b00da) (w 0x2d4c4ac81ab0a12 0x22e5828cc7031a 0x33240a087a50bdd 0x1b400d85870116)) (q (w 0x66c2848b550b16 0x331c0c68b5303e2 0x1a42ab86cb160a 0x1b405689588117) (w 0xa1c0458a6d04e2 0x1552036ccc7160a 0x255436540ad8116 0x2d4c03681411992)))) (q (q (q (w 0x22c13a80db015a 0x155c5828cc7050e 0x1a62848b5500d2 0x46a036c79f0b99) (w 0x7ec3f1408b8552 0x63625f8dae815b 0x170c4308d5f09ba 0xd16034858c84ff)) (q (w 0x1d821adc7a30b19 0x2e243a6446b90ea 0x18942a686208a13 0x212c5ef87648aab) (w 0x198c6db85f48aaf 0x1ca60d784b08b9b 0x1d5239cc59d0861 0x50430d47e78256))) (q (q (w 0x22de0288a0a90eb 0x1bdc3248cd90cd9 0x23a663387269183 0x240462a859d0dcd) (w 0x262e6da89b29203 0x26ce0c388cb1491 0x1b2250fcdb70bcd 0x123453484830952)) (q (w 0x47252eca5502ee 0x211a08ec10f13e2 0x26e441d81ad1516 0xbae03e82eb05da) (w 0x1854175896f0165 0x1b94099812d0e9a 0xbae49f82db053e 0x4cc6778d750dcd)))))) (q (q (q (q (q (w 0xd5c2c2829f024e 0x2a7a545c04d1242 0x25f601481ad12fa 0x2cc4318e191a09) (w 0xa44be8a850182 0x1f454385850152 0x134096812705b6 0x15e44498d74952f)) (q (w 0x9ac1028455152a 0xac0f781ed0f82 0x48c42080f7150a 0x1f45438585152e) (w 0xbac4908357127e 0x13409981270262 0x1d942bc8a7885d7 0x81422a8763152a))) (q (q (w 0x7b43e0826b03e2 0xa7c585802b03de 0xd5c49f807d0b0a 0x29e609981311242) (w 0xa45d382ad12cd 0x16d4060896797aa 0x211c014897d150a 0x2a2c09682eb14f2)) (q (w 0x13403e8a87127e 0x25f65438ba685d7 0xc01485b505f1 0x47c03e8a8712fa) (w 0x21f45a18ba492fb 0x25f243ec07d03da 0x1d6a43ec87d055a 0x25f631c86150422)))) (q (q (q (w 0x47c2da89671405 0x2c0608a8700fa 0x25f22dac87d000a 0x1d9a43ec58b07e2) (w 0x1d34193841f883e 0xcbc4e4889310fa 0x2cc3e08bc3064a 0x36c18982ed0056)) (q (w 0x2aec4f18818864f 0x8140d78271177e 0xab41c082d11496 0x6bc3e0882f040a) (w 0xc9c18282f90656 0x48c42080f7150a 0x49c099812d0b6a 0xc9e03e8a870262))) (q (q (w 0xc7c408810111a5 0x33bc6ba45b5853e 0x1bc437383650b0a 0x49c099829f0bce) (w 0x1b9243ec203040a 0x8ce14f80db0466 0x211c0608d030865 0xac50142338466)) (q (w 0x7b414f85b51022 0x1f443e81eb0092 0x259e2f085028b6b 0xd5c1b283530de2) (w 0x4b42f3862f0466 0x4cc3738131024e 0xc9c43e81ed0b6a 0xa7c03e82eb0626))))) (q (q (q (q (w 0x10ca119c04d0b0a 0x4c42c2884b199a 0xbae09681330e4e 0xa1c193c9a10e6d) (w 0x16d614f86e10b0a 0x2a4a193c585064d 0x29c4425c5490a52 0x16d4193851d0a06)) (q (w 0x4c439a8ccd04a6 0x4cc39381270c6a 0xbac102812d0c22 0x18aa119c04d0466) (w 0x4cc35781271342 0x1a22175c585054a 0x14f435e82530846 0xc9e15286a70c0e))) (q (q (w 0xf1415282eb0d7d 0x1a9c30383270166 0xbae15281330d5e 0x1af429482530d11) (w 0x181c175828716c6 0x1a8c09986af0d4e 0x3812193c29f054a 0x161419386b9131e)) (q (w 0x49c31581310bc6 0xc9e15281330d5e 0x83c06e82231375 0x1af2211c20b055a) (w 0x1abc3538607079a 0x10d435c451d8266 0x28dc3f587da8b6b 0x38044f14689850e)))) (q (q (q (w 0x1614344816701ba 0x147409986af0d66 0x1a8c14380170562 0x108c2da4689853e) (w 0x178c00b82b10d12 0xa1c09986af0262 0x16d628e829f0d46 0xa1c2118e1702e5)) (q (w 0x2d4a211c29f0d46 0x181c129842312d6 0x1a8c09986af0d4e 0xc9c35e82a5053e) (w 0x4ac1a14423854a 0x2cc05884230d76 0xc9c175851d0b6a 0x1a9c30381330d5e))) (q (q (w 0x8ce02682a50466 0xbae365812b0dad 0x8ce11987c30099 0x2baa193c0750ce5) (w 0x244447e89e30216 0x61c12c4423850e 0x6bc1588451047a 0x26422dac28703be)) (q (w 0x8ec5df8423096e 0x24445368ad71576 0x381c143810d0b6a 0x29b419345b581be) (w 0x2d1a193cc4503de 0x178e3d0835108aa 0x2f0c4e4832f0b7d 0x2fb411d82730bc6)))))))) (q (q (q (q (q (q (q (w 0x381c0d7899103da 0x228446e45e3850e 0x182436c80bf0a0e 0xac41268451047a) (w 0x264429485e303c2 0x16142da8327035e 0x381c14386cf021a 0xaa4350810f01be)) (q (w 0xa9c362829f0d82 0x8ce11982a70d8e 0xafc1aa423d8b1a 0xcac1a94327857a) (w 0x33a431b432b86aa 0x114631385dd0c02 0x2fba2dacd130ed5 0x1a7a344cc870b36))) (q (q (w 0x1142351cbef0b2a 0x25e43cc445199b2 0x46c2288b728d67 0x17c42ce85fc88a3) (w 0x1af62ca87348d73 0x276a3edc3711b01 0xf0c219487d891e 0x25ae0b38afa91bb)) (q (w 0xeba2dfc5bf099e 0x2d2a4bcc7431a2a 0xf0c2a4497d88ba 0x18e031885c931f) (w 0x26ee2f3855d0bed 0x2cd24edcc610e99 0xd7c1194a79821a 0x27764ee801a86bf)))) (q (q (q (w 0x2ad2343c2d30d0d 0x3c5eb41ab8356 0xd3e152834e9517 0xfda54ac59f1c09) (w 0x2413f43f7860e 0x2a5e14f8cd884ff 0x8ca55acad30465 0x2c5c119433f867e)) (q (w 0x1b65e9806c9577 0x249228ec51d1359 0x35f417b49259b02 0x2b4e41b8b4685ef) (w 0x8ca4a4c9490465 0xaa40ec4ad59612 0x25161b8894495b3 0x45a579c4e51211))) (q (q (w 0xb341984afb854e 0x260e0b289828663 0x36da419c2d51065 0x5b45294b058552) (w 0x159e0b3856682db 0x18a266c5bf0999 0x43c6f140638006 0xefe07c83be8b7f)) (q (w 0x924d0c59d1341 0x2c43240258402 0xcee2c0833a90cb 0x2612529c45f1bc9) (w 0x2abc2e649858516 0xaa615484168b9b 0x37aa19ac1af0669 0x3c13f4417853e))))) (q (q (q (q (w 0x23c62a688f084ff 0x1ee228ec51d0035 0xa945794aaf8b36 0xcc616a833095e7) (w 0x28a2419c2c91065 0x1c41df4a298b2a 0x26160b38984877f 0x2cba154c59d0551)) (q (w 0x18741c188a10a52 0xeac4ac857f12f2 0x314436949798f1a 0x2c5e626876a9623) (w 0x2cd63c6854f0f35 0x25e259cc55b0bad 0x156c3888ca304a6 0x25e66c486b50162))) (q (q (w 0xebc1c18943165d 0x15fc65183c704a6 0x1ad405883ab12b2 0x4b44bc87011b12) (w 0x3dc59c883a9287 0x1dc0ba81e692f3 0x1c3c2ae86dc83cf 0x2cbc16185269673)) (q (w 0x205c43889aa965f 0x36225a3c28704e6 0x22862bf8ca31142 0x2d2e380855b0e21) (w 0x2d4c12687cd1141 0x71c4be80dd03fa 0xa1c48885611392 0x2a3c5a385310a52)))) (q (q (q (w 0xf1c6cf48a192b2 0x10ec6518d89069a 0xeac2058a570292 0x2206085888094af) (w 0x2e1c651854913b5 0x7b452b8881028e 0x2d4c12687cd030e 0x158406e8a4903fa)) (q (w 0x244402288371286 0x25645a385310a52 0x9cc4508bc30216 0x1b62440ca8f050e) (w 0x263c60548a18c96 0x9340a2854513b7 0x5842d981c304b2 0x2d1c29485311102))) (q (q (w 0xa1c488827301b6 0x2a3c4a189590b16 0xa2445e45458f9e 0x2da433242898516) (w 0x15e426580dc8b17 0x16ce44f85b29103 0x15144a1c53d0165 0x1efc1a8454592b2)) (q (w 0x1640ee47bf8f42 0x123e247850494af 0x166c32380e10de9 0x17e2559c10f1566) (w 0x17f25aac5fd0b36 0xe325afc5ff0b2a 0x20dc65e438d8522 0xe1c4784b69850e)))))) (q (q (q (q (q (w 0x190a478c65b0cd6 0x1bd25b9c6470b36 0x190a5c3c6f10b36 0x1d325eac6490b2e) (w 0x21be3b586e710de 0x2f5e3b585530dcd 0x14025efc0ed0e99 0xfec30a4bf5918e)) (q (w 0x10cc6ba83c519ba 0x262433543c58756 0x2b3c40b80de9817 0x161c071833a981b) (w 0x303e10e89a28677 0x28ea608c9e30fc5 0x20640f54c0f981e 0x140464a84fc9827))) (q (q (w 0x32e55584c10196 0x19b2555c5510db5 0x180c32d865d1816 0x3640a080349817) (w 0x28fe51f8572982f 0x22a0d4c1a915dd 0x2c0404c1b8156 0x314c4744c1d800a)) (q (w 0x309e055891691d3 0x193c36586970db5 0x27a4158469781be 0x32c2c449e98af2) (w 0x180c51786669857 0x1974331864f0cd6 0xa7417e837e989b 0xaf427f85030992)))) (q (q (q (w 0x3146485861e85fb 0x2b9e0b087cd15cd 0x31563a685510ed5 0x31763cd8ca10aed) (w 0x22d2630c5310f35 0x2aae65d81711556 0x1e12056c2010159 0x1a2633c73509c6)) (q (w 0x156c3b94c6d8a7a 0x4d40f7455b8e9e 0x31ce0288af2826b 0x12dc3df801b0336) (w 0xc7416984af165a 0x12bc4be84b68f7f 0x24941e9843e92fb 0x3dc0158ba4991f))) (q (q (w 0x2dec27f4ba58f82 0x325603e890d105e 0x1c8e25681df0e45 0x1c8c0f7847d0961) (w 0xa6449f8c9509f2 0x1e62391c07d060a 0x156438c499d933a 0x1e7c3544c958dbe)) (q (w 0x154c36f46a98746 0x155c21945538e42 0x1c0088d5a8f3f 0x1342c6400d801a) (w 0x32a60bc81ee992f 0x279204cc099045d 0x14fc05949e58436 0x51430189e71957))))) (q (q (q (q (w 0x19a43358113033e 0x195440a864f0a76 0x12e44924cad8cc2 0x19b41fa843b1452) (w 0x195440a866b195a 0x94c57086690cc2 0x44c3358cad0c06 0x198432a8815033e)) (q (w 0x28a60a2864f0cd2 0x198c6b484d71911 0x1dbe26b876e95c3 0x101c20188150852) (w 0x26f430d486190c2 0x198c3a8863f0e82 0x102442249bd8b1e 0x269417848458b0e))) (q (q (w 0x269430e42f18642 0x187c30c84dd102a 0x365a4d2c2bd0c36 0xc044f587f5158e) (w 0xbc41b88d81102a 0xbc61d582bd0b1e 0x1cfc07381af0de1 0x211433382e707e2)) (q (w 0x1e8c43086430eaa 0xfd417887d10f3a 0xbc618985870812 0x2116422812f0ccd) (w 0x30f2644c0e307e1 0x205417183010fea 0x30f615e83711b02 0x21cc2c4853d0f61)))) (q (q (q (w 0x13a41788c3d0642 0x21144d24321880e 0x198a422c3210626 0x186c09788739912) (w 0x211426b87510c7e 0xc4c2c3840907ea 0x135c09989bc908b 0xbc43a249a5819e)) (q (w 0x21841718845134a 0xbc620483210f3a 0x190c3aa8a750ccd 0x1442c784090643) (w 0x1e8c17887a100fa 0x1b42422c8610f3a 0x1d0433180e30c96 0x211426b87510c7e))) (q (q (w 0x21843d082e300fa 0xbc4204879d0f46 0x248453a8ae08f43 0x2b1c6978d2d0036) (w 0x205455483590fea 0xd446c083ab00a2 0x10241b889c7187a 0x1e8417882bd0b1e)) (q (w 0x12fc5e883a485e3 0xaf43d082f10efe 0x366c102838885e3 0x312c3bf801b0b12) (w 0xe962c784070806 0x161c3a888730c7d 0x1e842728d968f43 0x25041c483130266))))))) (q (q (q (q (q (q (w 0xfd41d283711326 0xbc42c784070812 0x1e8426b8320874b 0xc142c7840907ea) (w 0x1441a683130f46 0xbc4430836d06a6 0x1792178c3a50f3a 0xbe2190c6d51316)) (q (w 0x39c1f8436d8006 0xfbe07183ee874b 0x21613a808504e1 0x18ba021c0430645) (w 0x20523d0c0e316ba 0x2116204863d0c66 0x1e8656d87a10dc9 0x47619080b50239))) (q (q (w 0x1e5a190c20f1c05 0x27f44c148618b36 0x137c5184873897e 0xb2426782409243) (w 0x31fc36542418596 0x143f88a209317 0x29d4523862c934b 0x271e624858c937b)) (q (w 0x1e224fec13313e1 0x1a1c4934adb853e 0xb0c15f84b68d0f 0x334a61ec1af15c3) (w 0x27f42c64c7f825a 0x249c1da83c89913 0xca619483ae876b 0xf264ac82230a89)))) (q (q (q (w 0x1b322ccc5990ac9 0xac1b64cad9986 0xdb603e81ef1372 0x2bcc06281e10035) (w 0x32ee028819b0956 0x25d265ec4e70ced 0x13942364cc38fca 0x28742c4446d82e2)) (q (w 0xa0451c4a1d897e 0x331e18f842c9473 0x144e295821b0a25 0x2eda5b5cb6b0fe9) (w 0x22bc3334cc98786 0x33661e183ac915f 0x339e2fc80550ccd 0x1d043c288dd0ec1))) (q (q (w 0x4ac08b865c8e83 0x340e08b866891bb 0x2832477c02111dd 0x344e3c3875b09ca) (w 0x1b9a68acd830cc9 0x15443124c819902 0xc7c3e24d2d8c2a 0xc7c47284b28f8b)) (q (w 0x23962ce878c8967 0x63e0018075031d 0x34c626b853f0c7d 0x18b431b85130c71) (w 0x2efc09a45138c5e 0x9c44e68a6d1032 0x34442584d59835e 0x14ac2a6850e9a23))))) (q (q (q (q (w 0x356468884410c72 0x34c431b8513035e 0x135431586350c82 0x18cc33784db09b2) (w 0x143e2b0864709d2 0x144e1438c911229 0x2e9c1df81ad139d 0x140469981b48c57)) (q (w 0x308418e84c11b4e 0x338c3b041b586d2 0x19be58c8acc8c6f 0x118c44988cf160d) (w 0x161409981270262 0x273e119856101be 0x31fa58cc2ad0171 0x8cc19c85850262))) (q (q (w 0x182a610c56101be 0x4040914c7f888e 0x28e43d841018186 0x24341028bed1826) (w 0x2b8c58c4c13835e 0x203c4cf8a63164e 0x1c403b81211476 0x2b8e5e88133035e)) (q (w 0x5e40d98a6d02bd 0x1f0460982ad17da 0x2f443828ae3121a 0xce406f81af0266) (w 0xa7c61089990466 0x6ce4e7856101be 0x1b9c3178cd10541 0xa7c0998127025a)))) (q (q (q (w 0x1d8a150c56101be 0x13a42ab81b311b6 0x4cc11983390262 0x101446dc56101be) (w 0x8cc093889303e2 0x26662b080df0266 0x2b8e3b183cd0f19 0x197c057802f01a1)) (q (w 0x244072810702b2 0x7dc21083ed0ad6 0x1b34342870311b6 0x12ec20285f10c76) (w 0x15442298ae3062e 0x4c40d982330b0a 0x37c09981271126 0x163c49e402f8ac2))) (q (q (w 0xce409884e90aae 0x158406f81330466 0x1d8c52285f681a3 0x6cc068c0d103ef) (w 0x4cc09388930262 0x239a2fbc56101be 0xbc571824d0976 0x6cc2c285510bee)) (q (w 0x37c09981271126 0x185a017c9990ac2 0x224c09685851aea 0x4c42748557024e) (w 0x37c09982330672 0x2bc06944e98ac2 0x39408381590cbe 0xfb42b581830122)))))) (q (q (q (q (q (w 0x1a1438188db0842 0x10142f8863b0d9a 0x16142a883170976 0x49c44981310466) (w 0xbc2b080df0266 0x6cc0fb845309d2 0x4cc09881271126 0x6cc068856101be)) (q (w 0x4cc09388930262 0x2cba017c56101be 0x259411f80f7072a 0x2c6455e88491ade) (w 0xb7c18a4091840a 0x33cc5cc876100a2 0x1d7c11983390122 0x1c142968e070756))) (q (q (w 0x24610280df0266 0x2441698a7117e9 0x4c411983391c0e 0x81406f81330e0a) (w 0xc5c0938893083e 0x1d9411981b30ec6 0x37c15081331842 0x2464e7802f0ac2)) (q (w 0x212413c80650ad1 0x1d9404880b3002e 0x273c2c285511842 0x37c09981271126) (w 0x212017c02f0ac2 0x129c44f812d026e 0x2bb40d389730506 0x2c640ed8abc80cb)))) (q (q (q (w 0x214253409197a6 0x4dc09681a70506 0x191c29e8cf6815f 0x169c4de8a750166) (w 0x2e64424805104f2 0x224c0578091032a 0x194017812d026e 0x14fc20540af8ac2)) (q (w 0x230c60580db022e 0x1632068c195113e 0x3441cc40d393ea 0x2bc12c8965005e) (w 0x1941428849032a 0x158466940d18ac2 0x2bc068814881cb 0x305407280d281a3))) (q (q (w 0x15445bb80d11742 0x2bc2b08065005e 0x20144c48cfc815f 0x185c43b895481a3) (w 0x14ec068865d0d9a 0x4ec2428b771186 0x93405781410262 0x227c2b08065032a)) (q (w 0x2532068c0af0282 0x2c645cc8b77010e 0x224c068884904f2 0x158403280af0276) (w 0x1da2032cbd30aa2 0x2be366861711ea 0x1752068c0b51955 0x94c4d340d380ea))))) (q (q (q (q (w 0x41e017858c81cb 0x6bc68888191399 0x60e07b85c482b3 0x6ce3ab802f0f31) (w 0x17ec3ab83fd1529 0x49c09887670c8a 0x7de36b89f113fa 0x1d5c4868ab50f15)) (q (w 0x27f43b380db0242 0x49c322829f0de6 0xa9435d8205021a 0xa0e0fb87910dae) (w 0x1bcc14188390365 0x2c456a41b3853e 0x943a38b8d0f06 0x21242278ab7002e))) (q (q (w 0x259413481af034e 0x1d9c09686210366 0xce414f86f313fa 0x1e4408686d70466) (w 0x100446741b383ee 0x17ec0d988fd0f32 0x49c09887670c8a 0x8cc2c286d713fa)) (q (w 0x1e44086829f0de6 0x1b5a0d9c28303ee 0x6ce0d986bb054a 0xff40fbc9950f2d) (w 0x1d5c099812d0ece 0x1632134c1270c8a 0xa8603482838366 0x6cc08d8907173d)))) (q (q (q (w 0xc560558b0485bf 0x7d402a82df0dad 0x9a42fd86690d76 0x6cc046834485bf) (w 0x242c1298796872b 0xe6636b81450c42 0x33c48584710291 0xeae0d9811a819f)) (q (w 0x224c3cb85430b91 0xac45a982790f32 0x1a41108a4d049a 0xfb63228767011a) (w 0xfb442888a90931 0x2340678621026e 0x293403483990ece 0x1b5c0d982df0f22))) (q (q (w 0x9a43348221042e 0x370431040cf8d76 0x4ec32282df8dae 0x9a433480cf0282) (w 0x17ec1098dcc819f 0x2ac0d9811b00aa 0x1aec13486690562 0x8b411a869b0dae)) (q (w 0x2bf43b340cf819e 0x33c08d808d00aa 0x1aec0d980ab00d2 0x33e13486690dae) (w 0x23221ccc3c30b91 0xeac05a858d09ca 0x15404686d70366 0x50403486690bf6))))))))) (q (q (q (q (q (q (q (q (w 0xfb617785c48757 0x18840a283ab0ecd 0x33e13486bb019e 0x6cc0a08ded0bf5) (w 0x7d460142698d76 0x4dc6de86448757 0x4b4334426984d2 0x136c150426984d2)) (q (w 0x17ea20fc6bb0f22 0x4cc0a38669062a 0x1b5c20f808d0ece 0xc5635d82690c42) (w 0x1e5c4c481470ecd 0x13843c584bf0f32 0x18841098df50542 0x9a416f441f8eae))) (q (q (w 0x60c13942df8c8a 0x1e2c3c189c5154a 0x6cc2c684e109ca 0x4cc3b38cf91b8e) (w 0x33c03482df0cd2 0x7da16fc6450d76 0xb7c143899d1626 0x1aec1348315083e)) (q (w 0xb7e02a87ee83ef 0x6cc0fb81270cd2 0x107c2fd86210dae 0x374435d8269062a) (w 0x7de35d81b300d2 0x20541ac885d1bcd 0x4fc3f882130876 0x37438b830f097e)))) (q (q (q (w 0xa1c41c8c990266 0x7dc04687670d66 0x1c643bc80cf062a 0x4cc09f8bce819f) (w 0x2343b3814703ef 0x7dc35d42698d76 0x327456941f7828e 0x11bc27e8a5506de)) (q (w 0x1e443c18d61097e 0x138426d84e50f16 0x163406786bb0e32 0x1ccc13480690366) (w 0xfec44d8796819f 0x9a43ab80cf0f32 0x1e0a067c1f70ece 0x1d1c15084e50a7e))) (q (q (w 0x373c13486bb019e 0x6cc03482690d76 0x2a7c487883e819f 0xc4dc853f08fa) (w 0x33c03881b1097a 0x28142c641f7825a 0x1a42e287c102f2 0x6cc4cf80f70242)) (q (w 0x212a134c08d019e 0x2e443cb889904a6 0x135c39988c9060a 0x1d9c31080cf09b2) (w 0x28343ab43158f22 0x247452c8315083f 0x1b5c067812d03de 0x4c413486f3011a))))) (q (q (q (q (w 0x7dc09381330ece 0x136420f431584f2 0x1bcc18a807d0e66 0x7dc13c80cf04d2) (w 0x1e440998767011a 0x1bcc046841e83ef 0x4cc3b381f7035e 0x1cec18241f7819e)) (q (w 0x94c2a482db0a52 0x2c45c8879710c6 0x136426b87331192 0x4cc36b876703ee) (w 0x4b43108131024e 0x7de3c88279019e 0x36c4cf8dc50de5 0x9e406780b50c96))) (q (q (w 0x135c46486690dae 0xa820fbc1f70f22 0x7dc3c887970b36 0x2cb42118a3684d3) (w 0x223c2fd42a1835e 0x1ccc20d8a270f22 0x23ba18ac08d019e 0x1d1c5c883151b92)) (q (w 0x33c03b80c3004e 0xc5605b808d0856 0x29ec41c8dd90f31 0x3043a38b910e32) (w 0x171407b842b016e 0x1de431540b7862a 0x33c07c80030e32 0x22e406740b7816e)))) (q (q (q (w 0x10b419d8732862b 0x19142c687d707fa 0x3d403487570f82 0xc544878047007e) (w 0x19a404680cf0366 0x14fc0664047816e 0x6cc2c6833b9a42 0x25640058003011a)) (q (w 0x1032023c0b7008e 0x2de24681770402 0x2e9a032c20500c9 0x13543c880b71a1e) (w 0x1e2c22788851a42 0x171404b8719019e 0x2340d9858d008e 0x13ec3c8440d92b2))) (q (q (w 0x348426a88ef0906 0xa43c5844f110a 0x10b60678b43004e 0x2340d9840d0b1a) (w 0x843e0440d92b2 0x25c4ba4021804e 0x84013c5c514f6 0x33c38c8047081a)) (q (w 0x8438c8026808f 0x9e18a8021819e 0x9c01f89ef121d 0x340a010c0cf0042) (w 0x2a40d980db01f2 0x14fc0978a9e804f 0x11c3b38d210676 0x1aca023c00b0042)))))) (q (q (q (q (q (w 0x9c023828311fa 0x844ac80cf035a 0x11e4ac8282804f 0x163418ac8390d65) (w 0x9c53d85c5012e 0x844ac88850e32 0x84023433b8366 0x29ec2e28097062a)) (q (w 0x343a18ac719004e 0x348426a8791016e 0x25c5d3833b062a 0x33c38c80270b8a) (w 0x9e010878b089e 0x11c01380210859 0x21843c840218042 0x840678b43040a))) (q (q (w 0x2dc3c84021804e 0x1e2c4428ab709aa 0x33c0d781a7089e 0x9ec47b80ce804f) (w 0x32e4322866901c2 0x1e42023c6f30f32 0x1e0c26b8097840a 0xc563598283019e)) (q (w 0xc5436b88a912e1 0x19143348cb9008e 0x14454b40478de6 0x19143348047062b) (w 0x39c3ab40478de6 0xd5c4b383528677 0x7b43b3899d1aea 0x1f435982050266)))) (q (q (q (w 0x10363c88047019e 0xc4c3ab899d0749 0x1914067807d06a2 0xec025814a874b) (w 0x42456283f1037e 0xce40e887570077 0x17ec4ce80cf0676 0xa0c26a83a50112)) (q (w 0x1e64322827b0d66 0x66c19d8ac48097 0x1f4206804b03d6 0x191413d8cb9019e) (w 0x12e02387990de6 0x10046ba813118d5 0x11a044c6450ece 0x11c02580890266))) (q (q (w 0x25b2023c6b30f32 0x464334404b835e 0x33c0d9805100fa 0x6cc45481168113) (w 0x19a44aa86208213 0x1b5c09381370297 0x6fe2b0825b008e 0x1b5c18281090cd1)) (q (w 0x1cf44428d2108f2 0xa0e06783890a06 0x92429f80b10e8d 0x7b4096816f0c42) (w 0x6cc08480890cd2 0x3484424824d0dae 0x1de4067886d110a 0x2b1410282790506))))) (q (q (q (q (w 0x6fc3cc825b019e 0x52a1d2c9970507 0x33c4248dd30266 0x326436b808d0ece) (w 0xe940df8799109a 0x5840c58b4e8297 0x52e034814a8317 0x265a1d2c3f51529)) (q (w 0x13544ac87970b36 0xfc60a587910f16 0x52c13480691589 0x9a60df879907e2) (w 0x1e443c184d7083d 0x270c33443f18296 0x4fc09981450c8a 0xfc404687670dae))) (q (q (w 0x25644cf8cb887e3 0x107e6eb86f2881b 0x33c0d780271a41 0xd5402482f8804f) (w 0x20bc028884e885b 0xd4a229c0cf03d6 0x12da238c1ed0bc2 0x1d5a23cc93f0fae)) (q (w 0x7bc23c83130f92 0x25a23cc0cf00fa 0x33c23c873309b2 0x135404b4479872a) (w 0x33c23c80978f16 0x49c3224479872a 0x9a40cd84790933 0x11e610280ce84d3)))) (q (q (q (w 0x1e0c42385a90305 0x1e4426c84d70e66 0x21041ca81af08f2 0xbe2253c0cf0042) (w 0x1f442380f707da 0x210425388851a42 0xfb61ca80cf0042 0x1bcc134833b0931)) (q (w 0x7dc562426987da 0xcec0df82830f32 0x6bc37981270c8a 0xe54417819b0b0e) (w 0x52a0dfc269019e 0x20bc0fbc19b0676 0x211a141c645019e 0x33c0108ba10306))) (q (q (w 0x60e23885028043 0x8437981270505 0x348426a8b410f22 0xe5406781bf0f16) (w 0x11dc591402184d2 0x33c0fb81e8837f 0x1e44093864504d2 0xe54010873309b2)) (q (w 0x7dc0df804683ef 0x1e444428269024e 0x1ccc271878309b2 0x11e010825b072a) (w 0x210c0d78a690171 0x138c3c180470de6 0x1de40108733110a 0x9a41ca80cf0e32))))))) (q (q (q (q (q (q (w 0x1bcc6eb814a8043 0xfec45240478336 0x1e643ab853f0f2e 0x11c01382211402) (w 0x1e440108669011a 0x2d042e2878b09aa 0x33c1ca88851a42 0x22a46ef8862804f)) (q (w 0xd5436b874705b6 0x9c03a80490a7e 0x22140108669019e 0x2322013c3951a42) (w 0x221426e802708a6 0x107a013c3950f16 0x192c08d8051121a 0x6cc46486d7016a))) (q (q (w 0x9c0108669019e 0x3b41f8404788c2 0x7ac024c19b0eae 0x11c0108669019e) (w 0x8c52d8072811b 0x1ce41e890d165a 0x32ec1a38c330a05 0x52c02484b68297)) (q (w 0x1b5c03986f3011a 0x8433480cf0366 0x1e4427187330f62 0xe54023878309ae) (w 0xfc43794027804e 0x33c0f5890d0336 0x348427187330112 0xe5401380db0f06)))) (q (q (q (w 0x19a408486d6808f 0x9c06d80498042 0x11e23c8027808e 0x1e4426b80490f05) (w 0x107a023c395008e 0x19a406781c9133e 0x11c06d80270042 0x8dc0fe8ab68093)) (q (w 0x33c0d7899f04ee 0x12402380db004e 0x22617285b88093 0x843348049083d) (w 0x33c1ca8097008e 0x36fc3344021804e 0x191401087670266 0x1d9c0a28621027e))) (q (q (w 0xa82010c7570042 0x379a013c133050e 0x7841808b6106a6 0xe242d187f51446) (w 0x13dc6194047859e 0x8601086d68093 0x68c52983a70a69 0x347c4ea408d86e2)) (q (w 0x183c1da4097870a 0x8f2067c6110c32 0x187c2cd861d09ba 0x183c30c86110fa6) (w 0x426636861b0c46 0x424312854f14fd 0x186c30e84dd0466 0x82084c53f0c46))))) (q (q (q (q (w 0x33c084414b8a7a 0x1864307861101fe 0x25c01040cf879e 0x14f4311860f0c32) (w 0x186c1e783d3077a 0xcc42608c8e812f 0x249c04b861f11ae 0x14fc1e786190c1e)) (q (w 0x3fe4fe8608812f 0x33e06784df0b1a 0x2564311861f0b36 0x42604b861d0a7a) (w 0x42446b853f1afd 0x42630c860f079e 0x25c30e854f019d 0x188c08486250b2a))) (q (q (w 0x32345e28aec812f 0x137470640cf840a 0x188c2ca861b0c3a 0x1632084c0ff0c4a) (w 0x18942ca853d0aaa 0x6ce30489fd0c46 0xfd4010892d0e51 0x18440d1853d089a)) (q (w 0x161c27284e30036 0x42430489fd0366 0x188c2ca861b012e 0x4fc30041098c4a) (w 0x843118615076e 0x42430586250a7a 0x25a451641098a7e 0x235c308898d0c3a)))) (q (q (q (w 0x14f430a881507ea 0x25c5b084090c02 0x6ce084860f0c32 0x7c43038ad90c05) (w 0x11c02881330336 0xd4c25f84b11482 0xbc40d982e31ac6 0x42446b8b61102a)) (q (w 0x1ec404b860f0c32 0x89430540478a7a 0x38c07684b90c02 0x110c18b8119093e) (w 0x185403485890c3a 0xb4c29e87b10042 0x15c086861b09c6 0x10fc1be85db0c06))) (q (q (w 0x11c20181a30c22 0x14fc09980970212 0x3fc636858c808f 0x166c07f8dda812f) (w 0x14fc30d84d70a7a 0x426023861f0c46 0xa8430380550755 0x43c30480ff050e)) (q (w 0x14fc30d853d089a 0x3fe08480470c3e 0x3fc0ac872f0c0d 0x14fc226861b0212) (w 0x28b4023861f0c12 0x25a07fc1470bb6 0x186c26b86230b36 0x11e023861f0a7e)))))) (q (q (q (q (q (w 0x12fc511894b07c1 0x6c1038be6812f 0x42626f84e10c22 0x188a0d9c53b0041) (w 0x166c31141bf8b3a 0x89610281f78c3e 0x237c12c81a30049 0x15042f68817047e)) (q (w 0x113c311859b0c3e 0x11c11282b11086 0x183c30c81bf0c2e 0x14fc0124225850e) (w 0x261412c80bf016e 0x210c6ed40bf889e 0xa1c30482a70c1e 0x2ad430a423d844a))) (q (q (w 0x36c4f881270c02 0x135411d82730b1a 0xa1c30e817312b2 0x3fc30b861f0c12) (w 0x12c1d2881684d3 0x89407f861704d2 0x2da410185db0c3e 0x9a610281f903fa)) (q (w 0x7ba141ca950bb5 0x4cc0138085177e 0xfd408582830c2e 0x6bc0258271102e) (w 0x187c1018287133e 0x8140fc81fd16d2 0x18241128c888507 0x187c30e84d512b2)))) (q (q (q (w 0x1852141c2050506 0xd945db433b9712 0x188c1418617171a 0x80c30f85db04d2) (w 0x25dc3084269840a 0x185430288cd156a 0x210c30e814901ee 0x10ac30080db0c1e)) (q (w 0x2d0401b83368507 0x184430d84f50916 0x8f426f84dd0212 0x1874098810d0c06) (w 0x183c421898504fa 0x205c085804f02c6 0x6b448988cb047e 0xa1c13482b1154e))) (q (q (w 0x11c2f68540806f 0x2f0c01b82830c2e 0x232c11f88170216 0x2a9c0d682250c32) (w 0x183c421898504fa 0xde14382690562 0x2fc30d84dd0941 0x256425c819b006e)) (q (w 0x210c4898aa70c3a 0x183c01082690562 0x1f9441c4037850e 0x1f2a027c12100ee) (w 0x29743bf881d0232 0x2c541ab83cb05fa 0x14bc12c81950a06 0x2cc2058b47047e))))) (q (q (q (q (w 0xac441b853d021a 0x2b5c13680db00a2 0x452084c2871086 0x89620580db00a2) (w 0x8944338c49192d 0x42456b826d0a8a 0x42629e82871086 0x896143851b1321)) (q (w 0x36a4112810d084d 0x93429e80b3042e 0x91a112c2870562 0x85c112864f009a) (w 0x93402881091072 0xa1c1588e071086 0x2d1a084c53d0816 0x61c1368b690a62))) (q (q (w 0x89614388371366 0x8940f6804f0211 0xac47038ad7035a 0x15c363404f850e) (w 0x15c39a41098bca 0x1f34027423d8bfa 0xa1c15885611c0e 0x48408a865484d3)) (q (w 0x2c411281ed00a2 0xac42b087cd0c1e 0x9a436280b3050e 0x28e43f1411581b6) (w 0x1c12141c27115f2 0x73c09986fb1612 0x1c3410b890b0caa 0x4540f6853b1072)))) (q (q (q (w 0x2e0c0588283044a 0x20dc2b087cd0c1e 0x2414382b1049a 0x2cc3628013001e) (w 0x192c32a411584d2 0x227c6b7812d01b6 0x9a408a86c502c2 0xa1c41b80b30562)) (q (w 0x28e42988b1a822b 0x8140fe81f916d2 0xd4a08ac287022a 0x2a4c19c8899174a) (w 0x2cb415083230242 0x267c085890f004e 0x24ea112c817050e 0x9c44cf803f177e))) (q (q (w 0x1792134c287035e 0x4844d24283886a 0x9a40aa81790f82 0x29b461e82250f62) (w 0x267c0d7810b04e2 0x45414388171322 0x2cca134c2050406 0x16341198a79080a)) (q (w 0x218c3ec874c85fb 0x2a1401680b105b6 0x292c16480390f86 0x3dc01b8b8d081e) (w 0x42c17e812d023e 0x2cc08a802107ea 0x17c44a4876485fb 0xb6c0588863068a)))))))) (q (q (q (q (q (q (w 0xe4542802d0f86 0x47c07b8037171a 0x21640598115025a 0x27c41418b32866f) (w 0x351a141c58d14f2 0xb3419b828313d2 0x272412084b9099e 0x4542ab885905fa)) (q (w 0x14cc157820303e2 0x77c0f081ad0a8a 0xa1c11d827312da 0x9a402582050b26) (w 0x472120c1fd16d2 0x1cd43358759047a 0x299208ec0b3078e 0x841a28c490536))) (q (q (w 0x4244e0423d8b26 0x27c40268a3514ce 0xdc205811d047a 0x90409f8133028a) (w 0x81410180b3022a 0x8ec13980db0096 0xa1c0fe8b6904d2 0x20dc19385e28097)) (q (w 0x7840ef804b050e 0x7f45b4826912da 0x12040f6404b840a 0x48403781488213) (w 0x205c5e1810b0212 0x150405f88cb047e 0x2a9c0d785610f9a 0xa1c08a804b0562)))) (q (q (q (w 0x2da42f689628213 0xdc40ca8d7d0a82 0x9f441b810913d6 0x12c1588aa7035e) (w 0x2452084c287022a 0x20dc09985ed0026 0x1c1208ec817050e 0x215a11ec71d0e72)) (q (w 0x2374498424192b6 0x4341208021068a 0x9065c680b30816 0x3dc0f681791509) (w 0x2e3411e82410242 0x205c1fa810b023a 0x2594465823f01b6 0x1f3401b81ad017e))) (q (q (w 0x2a9c0d7827d0ac2 0xa1c08a804b0562 0xde08a85410212 0x45401b81a712d5) (w 0x12e0df8616806f 0xa1c4b58167129d 0x196c58285ee8213 0xa1c0e18bc4822b)) (q (w 0x1ad44aa858a823b 0x45c4e342419b12 0x36c4d6840b0482 0x4744a380371116) (w 0x272467a8bc48483 0x12d2134c161050e 0x9a4085824115d6 0x4744a38271028e))))) (q (q (q (q (w 0x9060848037050e 0x514120889f1531 0x276c65642418266 0xa0e209811884d3) (w 0x4b412082690165 0x254432e4269849a 0x20e410b898f0d9a 0x904059826901b6)) (q (w 0x32b2134c24d025a 0x21644a380db1136 0x205c52187f307ea 0xa1c05982690a52) (w 0x36da134c12d0482 0x1b6433585fd016a 0x1a9c00d80b304d2 0x9a60a0812d006e))) (q (q (w 0x35d2141c64b0505 0x2164141865d0f6e 0x251c4e480db07ea 0x2d4c66281c30396) (w 0x1a9c096814104d2 0x90612080370166 0x9c45a981cb11d9 0xa1c0848241023a)) (q (w 0x59c0b0824104b2 0xa944568b0c8213 0x476231888d160e 0x72e2f88b050cb9) (w 0x28dc5538cb116a5 0x354c47a4241850e 0x22c02a85db0bfa 0x19ac5fd866284d3)))) (q (q (q (w 0x9a4141c6030c9e 0x102c141838b04d3 0x2cc09989dd135a 0x2d1c2a042af806e) (w 0xaba17ec23f046a 0x21641a242af828e 0x14c41118b46866f 0x4c44d68337068f)) (q (w 0xabc17e8b531962 0x2ba17ec0370f46 0x146c2a040af9542 0xac41268950866f) (w 0x9a61418269041a 0x1b5430485bf0d95 0x2da4143821704d2 0xabc057810905fa))) (q (q (w 0xdc00d82830816 0x102c1418e130166 0x2cc01b801b050e 0x12ac52589c884d3) (w 0xd4c1aa832b0702 0x9cc06e82710242 0xa0e0988287024e 0xa0c7008337102d)) (q (w 0x2bc42c8b8d0212 0x2cc15780370036 0x2bc5c68bf304d2 0x2cc15780370036) (w 0x187c05886d48507 0x176c4eb861a85fb 0x275c2f2437d8c46 0xdf405886d90da2)))))) (q (q (q (w 0x6c057828305fa 0x4c405982af006e 0x9a4098879f04d2 0x2e34059801b015e) (w 0x2be01b82af10b2 0x8cc231841b1119 0xabc5c68037015e 0x4c455d8b06815f)) (q (w 0x1852134c10d08c6 0x2e3430081bf18be 0xa0e2058127055e 0x49c3168c5f0d95) (w 0x2e3414180b110b6 0xa0e20580b3055e 0x2cc14180ef0d99 0x168436640ef855e))) (q (q (w 0x9a400d87691542 0xdc1578b8d015e 0x159c5b440ef81de 0x84c13082b1032a) (w 0xfd42174269850e 0x140c28d8357102e 0xac45d7819501ba 0x15041a38b69041e)) (w 0x42401b8287106e 0x3bc1578b8d015e 0x15f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,8412553066109837049979),(8,1026919682631073939),(10,44131105699797614385815567),(11,118209916428351),(13,11677450286),(16,1982578),(18,72846304045474638944657577),(19,76473487373227143070179503),(23,8389353535),(24,4888635183947949998675866315522182),(27,139102583742639),(29,166075409194569132504813759595213142310929),(30,586846450401634976841080094856),(33,121509860958351),(35,123709487775768),(36,8892398124748231794858),(37,123155503915032),(38,10603716638),(39,76473524082046262001918104),(41,316950433269082905423695798354),(48,842269899086766219),(49,7674777888649368551563),(50,72846414716917036459466843),(52,1982587),(54,1085489020795371696),(57,596758131813975853199575613615),(66,6936818038314202529935),(68,1085494517682487497),(69,25840603807758),(70,606663768154294118517122392258),(72,72844680506794728377090201),(75,9335137998014410047640),(76,133053390676119),(77,7600770212331275804806),(81,132503500611645),(86,8892357563211104788655),(87,1139537163924758680),(89,1753174),(91,8892371099300633370793),(92,8412566580757278351528),(94,3210012722792375926809),(95,42041744289247808973284253565822820504),(98,72846488553454369823391887),(99,6936818032266620067982),(101,72846451628441024945823924),(103,9298244509318241443992),(104,126997284249623),(105,7637740256724490698872),(110,8633923006042299809964),(111,16912728127),(114,806210857444040729),(126,102265185861787),(127,1013428126208950296),(128,968376185137512583),(131,576529479968342107),(132,139102583742637),(134,16174530623),(137,138549069357086),(138,711647912001921046),(139,34086941048854),(140,34086941048846),(141,34086941016078),(142,72543814101932680071864367),(148,14563532854),(149,4243188036150737166358),(154,62569069307998211073687698),(165,1761394),(166,11289920815357093109778),(167,2596457951153568316700270065582106),(168,873790146729820294),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,9298240006267967332527),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,8412526041763293757582),(185,9335151511563211866289),(189,95668787273862),(190,313095504809186272934324138565507451306119),(191,126455112851590),(192,72846488503903778604712080),(193,8892267506061763010702),(197,8634125667475641458857),(198,1139543212648063082),(199,1035941726299480203),(201,1135040160829710414),(206,129206173704365),(207,1134993975368638494),(209,1085491220020134095),(210,14905523218638552064018),(212,8671005639326553186472),(213,1085496717980688557),(217,1892466),(218,8892389103253648261258),(219,70730646913613845308473515),(220,1053937981860438154),(221,1053944578930204810),(222,1053944579064422538),(223,83571541549080),(224,309521584070648515997811310680),(229,8264852992934283698198),(231,932341339932188702),(233,549472143847866410),(237,1085470876437438617),(241,70126220951338424833982641),(243,6494042137350383067271),(249,76473487395749536770449580),(251,131951596937240),(264,4612122915424226746393),(268,1008893734148317239),(270,129207784038539),(271,76171182131329593450250374),(274,5132053817611911465143420799279248),(275,599233708775341703043404251162),(276,3948013091778883608607),(277,133053390684339),(278,133052988022930),(279,133053390676114),(281,639039),(286,123158389293144),(288,76473487395723697307598992),(295,4501523500931586908202),(296,842270998598623371),(304,132506722099345),(305,5829873755908324417586),(306,481918149437243418),(307,549471593488007194),(308,76473450353616762185285777),(318,76473487395749536770498732),(319,1139537162649354351),(324,1139535512979595432),(329,101166815223965),(332,8892380109248801398926),(333,4243161012903637934105),(334,8892357580805304238225),(335,516155),(336,626470808561476735689945374878),(337,50031738740750),(340,36574249289928777163726879),(354,14794739153262386675778),(366,8929070911222122234002),(367,2287643988960093610001),(368,12027736546106405347334),(373,8928661029223628455958),(376,1139537164663234671),(377,963883583378350214),(378,72846340956976084891861126),(379,8486466158589753508040),(380,1053956125546889354),(382,1080947480969535511),(385,7416487435122425118868),(386,936862535235526815),(390,537330963343554408828233695367),(391,1139543212648267963),(392,626467785988668796628127727752),(394,78619041062941),(396,391845605254864921),(397,68727060914238),(400,132506654998697),(401,121509860958346),(402,128656552321162),(403,13893132430),(404,289712729057111709144249196566),(405,113813212414094),(408,132506587996365),(409,7489941093911238008861),(410,626470808745773039090908127403),(411,134705611194547),(413,5608328160749201588246),(414,495439944778072134),(415,3948040130969706045454),(416,463918595744325646),(417,11677679679),(418,133049497796670),(419,139104529899701),(423,463901001410535466),(428,132506990485703),(429,8855473078960982540350),(431,10603864127),(432,8671005645373866885254),(433,1139543762806735053),(435,3947959048583220944913),(437,76171219020333936612565192),(438,8634112168221564289183),(442,1056822),(443,139104060121269),(444,9335142488417951441051),(445,9335137971074227364009),(452,1139543212648169648),(454,139104530170037),(456,8892272009660182266008),(459,133055135768722),(460,563016480385064989),(464,76473487400253688972427468),(470,48384350765126),(471,48384350765078),(472,48384350666774),(473,47834259308566),(475,4612231017210325721117),(476,189339183993120170386785055957319537195957355554242704),(479,8412557569709665673355),(482,9297843630668228780112),(484,128655411290235),(485,8892357580805304344770),(488,8412692696941886718105),(491,47757034504805478029271062),(492,837719562094108694),(493,128657894252640),(494,73753109108664451861070002),(495,123159866687640),(497,98967590600758),(500,98967590600794),(503,4501419935184130924573),(505,4501523517975896342554),(507,128658498511049),(514,62128917282895),(517,117658348617751),(518,9298248987625275998331),(520,138553499295900),(521,783705503623798799),(522,138553297805468),(523,70728986503934645111316535),(524,76169927396920721639481431),(525,62128917250127),(526,8892384605152250298575),(528,481935743771074586),(529,9334966834837874622622),(530,436899197137412125),(531,391847254522273806),(532,1080980472493310064),(534,1053956125547126926),(536,70375254491224),(537,70375254458448),(538,62128917250065),(539,4464621025928092524561),(542,8486515703133926711498),(546,4612203964823819771933),(547,544999333096251417),(548,851243555451494426),(549,4243237584543737667631),(550,1859799),(551,16242262243),(552,35560621806668984940479581299235086350),(554,130307833077937),(555,50031738740758),(561,123156980039743),(563,76171219020333936612573384),(564,4464630027627574779929),(565,8634112177563386011744),(566,463924642386993199),(568,8597119600882410184846),(575,41875550232383128860478830525384286350),(580,1139544312226742453),(583,8892393607402762928297),(584,932332544376094855),(585,128108541313192),(586,131957033337000),(589,1139543212312363181),(590,576527829694210110),(592,36876480744838482845556778),(594,121510599245976),(601,1062978718636040331),(614,8929305125893824938171),(615,1080994218401956012),(616,130307833176253),(617,9298240006267967209642),(629,1085485721589465289),(630,576527829693874223),(631,544997684567400496),(644,8264659311761491157014),(645,968387730009702535),(647,5755947164180303822876),(649,9335002863634692161692),(652,76171182131347188388061326),(654,11677671470),(656,4464630029828476837910),(657,129207784521837),(662,623994626214584608231733461167),(667,138554908754100),(668,134706416484532),(674,15704932475),(676,544999333096521784),(681,138551552852091),(683,1080987069696835665),(685,15705350267),(689,139104463184045),(691,9335137971623983227054),(705,15772459210),(709,128653464657950),(710,70376932360254),(712,16913399937),(713,131957100494959),(716,4612235521360850067548),(721,1139543212648317098),(722,4501442453182267760666),(723,1008910232930467870),(724,1040445325121503367),(727,3318037),(728,132506990485680),(729,102816283992216),(730,9298167872246662971421),(731,3186995),(733,80273610948675),(734,132506990739625),(736,711649014735487006),(737,1035908187906162790),(740,68725987016733),(741,1080944184179867760),(742,8486213921819200970774),(743,124807925784691),(744,702641815480746012),(745,138548934877277),(746,80273610948728),(747,1053922586415644778),(748,15705358563),(758,626470506182456906985476997296),(761,810742502202146832),(777,4178656755611262944001057986052230),(788,1139513522478481561),(795,8486511163792654278743),(805,47832447049754),(806,8633760840166997958711),(815,14351864145614343323654),(823,12483674175),(824,1134960438317334557),(825,80273610948662),(827,563016481593212990),(828,414381198463688735),(829,963857739552661584),(830,927821796849270862),(831,15033688118),(832,596756016009297069663049056450),(833,9298248963432396005392),(835,596758131887771846591286796482),(836,1080962878159519873),(837,564559297458018821956389093522),(839,68725987041368),(841,36573806509518714615291935),(843,1134993974898729014),(844,8634008563437687357575),(845,133053592002706),(846,4612194984014454849553),(847,1135006073687965820),(849,1135006073687965825),(851,11678195775),(852,72846340947973834647601346),(853,32437673607182),(856,16912441398),(858,15704481846),(859,128656685785142),(860,123154967044112),(862,113258355728462),(868,1053969871657287846),(881,1008923976758140986),(899,14027415695),(907,626470506330030859573341421744),(913,72846451641941377930354847),(916,1062978719843836079),(926,72846414644858892733243558),(927,7637848359060278337670),(928,8486511197879259676752),(942,3800308533151081578543),(951,126459206049903),(955,4243188036150669828125),(958,9298248983227028275317),(959,128658297176175),(960,131956831428710),(964,837755296758882326),(974,131956832059503),(976,837756402578743323),(977,131956831797359),(978,33247747651866065744683025),(979,4058747620858488348719),(980,1035951069798907993),(981,1080987066072694873),(982,6420237140058287759494),(983,8264979067335235330075),(984,16242229475),(985,1035930175721955355),(986,8855473062466563088465),(987,8855148803293056737310),(988,576527830096863294),(989,15839617219),(990,119311374639250),(991,39050697325183003579601805043099484215),(992,1058448728514674830),(993,1302582),(994,1062978718568669323),(995,1080949679992873053),(996,436899196600541213),(997,8486430102296889712670),(999,15704998011),(1000,131957100691567),(1001,5132046386344455527119172654457026),(1002,15503130710),(1005,132506520920271),(1006,576527829425578046),(1007,544988887132004369),(1008,517946396499173398),(1009,1026919683100868776),(1010,8965991420966902775942),(1011,72539792432471194164977686),(1012,1085494515534741673),(1013,1085492866602901675),(1014,1062978716488294539),(1016,86871888846983),(1018,1139543212648366288),(1019,1085497268139466959),(1020,1139543212648317130),(1021,132505983885488),(1022,1139513522008596634),(1023,963850593868234838),(1024,9298086833846011830353),(1025,436866208030179342),(1027,279252865791533070),(1028,16912957563),(1029,80273610948698),(1030,1134987379708313724),(1031,1008886590141939808),(1032,837749804301860922),(1033,414381198463688733),(1034,9335079445721964413122),(1035,139104597278907),(1037,4501523521823851372599),(1039,67705712395414326200385558),(1040,1139544862318485724),(1041,16980418780),(1042,963857192078991494),(1043,123159664336950),(1044,9335137998013403193519),(1045,265742617940377622),(1046,1135006074023149614),(1047,932341891634380959),(1048,563016481593065532),(1049,9335137998014946844841),(1050,544965794837291033),(1051,16980418748),(1052,139100771729562),(1053,842260551895662682),(1054,1058448728581857446),(1055,788217356300238987),(1056,842269348257251467),(1057,8670843516337842946223),(1058,1139534415615557660),(1059,932341340804694166),(1060,132503769120943),(1064,252231819058208790),(1065,9335137992517120303182),(1066,544983388365709337),(1067,123155906568222),(1068,16107962497),(1069,15033442358),(1070,62871780463815627174445190),(1071,1035945575462789254),(1073,436897548205604886),(1074,8929282580402863816843),(1075,1080992564033478686),(1076,1035941174596984862),(1077,1053955573106466846),(1079,9298167921729317224544),(1080,139104530227387),(1081,626471111014333120970506125481),(1082,126453568815128),(1083,1008892084880662555),(1084,126458870636646),(1085,133605696577665),(1086,40047740033817425005720157930313351337),(1087,4058499894839288782865),(1088,626470506293101322287468396718),(1089,1085497268004847784),(1091,594267439737468380210417491995),(1092,67706708771832171680366650),(1094,131953073193023),(1096,1053965469784858720),(1097,138553498763357),(1098,129206173802669),(1099,37783396492999086157029405),(1101,576527279267217495),(1102,1040445877024571527),(1103,12416557208),(1104,65976536391706),(1105,517946946456313882),(1107,409860005374976025),(1109,76171219020309195453202601),(1111,39881606799414288670293910963219726366),(1112,517946396499173414),(1113,118761685803158),(1114,126449877377063),(1115,85771504017439),(1116,1089973925906169995),(1117,1058470171138973835),(1118,124806650757288),(1119,968387732895285383),(1120,76169189536171569313202190),(1121,76171219020333934464827560),(1122,131949046661206),(1123,1135037413930401964),(1124,7651246166),(1125,102816753819802),(1128,8053899350),(1129,932336942758183047),(1130,16308437078),(1131,8892357587952331268290),(1132,1139540460647653546),(1135,134706416525492),(1136,5132029055486136986701179913887948),(1137,806178421851078678),(1138,128651518361697),(1140,76171182126842490523484222),(1141,132506722107567),(1143,114363102060679),(1144,5829734140473397100574),(1145,70375925309487),(1146,4464503913093844484121),(1148,8633913992245169733770),(1149,806178421918326806),(1150,139100771664026),(1151,9298244482926741102748),(1152,8634085135078860529707),(1153,355818457503318033),(1154,76473450479740094625972418),(1155,463901001410535438),(1156,33249260347934903093248014),(1157,252231819058208793),(1158,1058448728581857422),(1159,129207784136843),(1160,139100771729578),(1161,1139543762470928569),(1163,43433863667734),(1164,139104060407989),(1165,103915594293390),(1166,96218677321870),(1167,7969961829222340280455),(1168,8633886968998272032847),(1169,851247403742150698),(1170,1085497268005109960),(1171,8412728726839155589314),(1172,1085497267669557417),(1173,1026919682631073959),(1175,71032804631086303169601739),(1176,128656685785178),(1177,33248374904215516744073233),(1178,4243233079294842822703),(1179,4280162589091381600311),(1180,833200019615399958),(1184,1085491219147604166),(1185,1990742),(1186,72846451628440476129616079),(1192,391843957598208031),(1193,127005338452137),(1194,30238650351641),(1195,131953878589552),(1196,16242262139),(1197,391847254522282009),(1198,4501442453732627988506),(1199,69518990574998207399870495),(1200,32437673607190),(1202,132503299317935),(1206,134702725243050),(1207,436896997308817433),(1208,32437673631766),(1209,102816686661805),(1210,1058448728716075162),(1211,576519582283063358),(1212,70729060245896936257798267),(1213,8486430085806564032559),(1214,1058470170803470504),(1215,409875398537764893),(1216,130307229155533),(1217,626470506330017341628304867497),(1218,1139543759182569645),(1219,355818457503285265),(1220,563016480385097753),(1221,102258205515803),(1222,76473487400253687496032457),(1224,9335151511563211866284),(1225,1053956675907190982),(1227,70376932360251),(1229,711654513434615946),(1231,1058449279075868826),(1232,563016480385073181),(1233,1058448728514699406),(1236,53332287078425),(1237,9003105606939358675099),(1238,11678236735),(1239,1094506661450473502),(1240,544997684231815238),(1242,576514084456497177),(1243,1040418383730794526),(1244,1035924132972314758),(1245,1053944577050763280),(1247,576529479162880062),(1252,139104060407995),(1253,391847256132935694),(1256,4501275802401184669725),(1257,102816485294234),(1260,1139540462392533173),(1263,576523981604741182),(1264,1058472918575866025),(1265,139102986346675),(1266,4612203982416274448413),(1267,4722911482202070376473),(1269,1085495068646301872),(1270,8855364980475297538140),(1272,10603716663),(1273,102265252167696),(1274,1053965471932342368),(1275,9335137998015349260457),(1276,1085496717980852429),(1277,1139540463198052540),(1278,15100010551),(1279,7158129430352400441490),(1280,1139513522210095258),(1281,8634008580482332352650),(1283,1103515515208163498),(1284,113813011087375),(1285,85765866643470),(1287,409871000759820319),(1288,396364601467985990),(1289,6936818042707483484191),(1290,4464634536726706446361),(1291,562999986703556637),(1292,1139543212648267957),(1293,132502896558222),(1294,9335137998015014084814),(1295,56220363553628550863249430),(1296,1089973925570625682),(1298,409875398806396959),(1299,576514084523597841),(1300,8929237563101039280158),(1301,698125016411553834),(1303,4464621029226963197977),(1304,1053941280395296874),(1305,129205167038618),(1307,1089974476467503274),(1308,133603213615274),(1309,8670987641421523443850),(1310,626470506330048875623198916802),(1311,139104597278893),(1312,1139543212648112304),(1315,47832447049742),(1316,1026919682631098536),(1317,123160135016604),(1319,8670987639222433071242),(1320,1139543212648169641),(1322,132506990731433),(1323,33248374904214966652682257),(1327,9335137998014879834326),(1328,64383048328715367900954771),(1329,1094477525197996179),(1330,16107184218),(1332,1040428282691272873),(1333,927840490828922958),(1334,103366643761299),(1335,8744810635517526139046),(1336,1008923428546789520),(1337,101716369547318),(1338,409861653031788558),(1339,134706416214162),(1340,10604118079),(1341,873796744135131270),(1342,14429241398),(1344,4612231017210728341529),(1345,752135226322731030),(1347,113812541137055),(1348,64987400589595533726965899),(1349,96768768565387),(1350,62871780211578860045393958),(1351,16913350779),(1352,896276805899272230),(1353,9335151502765642449052),(1355,32437673631758),(1356,132503702012077),(1357,4243246591743059877926),(1358,1035941169227751463),(1359,117657945956491),(1360,1035951066040360999),(1361,9298244509316563935374),(1362,1040445877024710791),(1363,1089974476467544234),(1364,1049465171377447046),(1365,1135033558189334567),(1366,927828394320977935),(1367,549505682576826430),(1368,702640713217318928),(1369,8855274910681839951899),(1372,1026919682966675591),(1374,8412526042313250930856),(1375,837768498281513018),(1376,1139543212648358057),(1377,12482986047),(1379,128658296397871),(1380,36876296268389995665547306),(1381,68727329415222),(1382,12483674158),(1383,12483543103),(1384,36876480686282890522845210),(1385,9335115465721481019580),(1387,7158183480145401471146),(1388,4058499894839557218318),(1389,837755296557555734),(1390,133055739748507),(1391,810742502202261534),(1392,15772180650),(1394,1139543762470928564),(1395,6936818041063719772284),(1396,2914864813214439653390),(1397,7490224873471770607772),(1398,9298244509318241452204),(1399,1035924683063902376),(1400,842260551761551502),(1401,463901001343385614),(1402,123159127793742),(1403,102816753819818),(1404,101716571013289),(1405,30238650351638),(1407,968370137823658119),(1408,842269349196808334),(1409,648561780674912271),(1410,25840603807761),(1411,95667175809040),(1412,3800466176732373311510),(1413,8264857502583775559738),(1415,702645111263797276),(1416,138554169581622),(1419,1135035763991208032),(1420,1026924631440089256),(1422,4243215040154167599151),(1423,8264979100320718872634),(1424,1139513521471742109),(1425,1139543212648366256),(1426,139104597409979),(1428,8892141388229699272872),(1429,4243188036150669795353),(1431,9003105611336935686322),(1432,963853886832238615),(1434,138554169581688),(1435,1053944571010342955),(1436,128655343706179),(1437,8264843986837359870045),(1438,623994626140594960057253593254),(1439,391856601981771793),(1440,1040445325188653191),(1441,96768768532615),(1442,8892141388779454971934),(1444,606663768154312136763654136002),(1445,15705071739),(1446,138549069307934),(1447,8633913992795529773222),(1448,1053944579802652841),(1449,139100771778736),(1450,131951060066320),(1451,69517477865425720410857519),(1452,1008905284121591904),(1453,70729023428980979902242951),(1454,711654509138894875),(1455,138548129832976),(1457,1139544862318485692),(1458,510079054068609174386283765802),(1459,68915671633582329186009230),(1460,1139513522142937256),(1461,76473450479742294387392700),(1462,579425458483167335003517681831),(1463,68725986951197),(1464,1053929179525505054),(1465,131951865372700),(1466,1135009371282956318),(1467,16913268865),(1468,963872585039945786),(1469,130305752514731),(1470,96768768655499),(1471,83568857112630),(1472,131957033410728),(1474,1008923974476701785),(1475,131953878638650),(1476,517963990832963606),(1477,5829855740962542395422),(1478,123159664853081),(1479,7896134288640320413774),(1481,117657944973335),(1482,1085466478122352670),(1483,127004197142558),(1484,128104850071694),(1485,532372856252041408883350126726),(1486,579425459516324627911827079302),(1488,842269899086880907),(1489,70730536080009972552138919),(1490,4766859013517517274544288597885006),(1492,98967925956662),(1493,1139531664621772981),(1494,927828388281180175),(1495,9335137998015148032176),(1496,76473598022154291630325941),(1497,70376462598203),(1498,576529478290464848),(1499,66526963761232),(1500,576514084792131672),(1501,134702792351920),(1502,1134990677303369817),(1504,9335151511563211858072),(1507,1035926881885814886),(1508,4612231017210392829981),(1509,114912791191690),(1510,1049399193229869094),(1513,16175112368),(1514,1135039057962737692),(1515,1135030263882932320),(1516,86867861291024),(1517,126451890642983),(1518,76473450479738993033724076),(1519,1008859097048801307),(1520,563016481660272696),(1521,1139544861244358813),(1522,68725987016758),(1523,1085495067438088337),(1524,1139544861244530869),(1525,4243161012903638130713),(1526,1026919682966675598),(1527,98967590600824),(1528,8929233055646141317142),(1531,87421510336535),(1532,1094476967924981783),(1533,36573806464468972835561497),(1534,391843407305367569),(1535,247725470450499606),(1536,128656685785135),(1538,1103501220080320664),(1539,1139531664621740208),(1540,792729753027199111),(1542,134155183833151),(1543,8670987641421523443881),(1544,9335079442970366541992),(1545,76170997641389552667320462),(1546,70730757562536047005655178),(1547,534850550051423518200377278598),(1548,932341891634380939),(1549,247723820109209614),(1550,927828394523099279),(1551,1008905284121591937),(1553,932341891634348167),(1554,72846340947968886174138544),(1555,355814610286403609),(1556,770182610516664346),(1557,76473450479740095229968564),(1558,265742616665235481),(1559,70376127029307),(1560,14361845782),(1561,1049465168827113642),(1562,1085490667579646081),(1563,932341341543014539),(1564,68917073743777711762563266),(1565,7600743184685123510364),(1566,129205704024239),(1567,391856601981902879),(1568,4501523500931586908186),(1569,9298086838245400772705),(1570,932341341542989959),(1571,131948845293658),(1572,131951999590430),(1573,126457662529583),(1574,8855473106450786746398),(1575,53332354474071),(1576,72541157491510106468532255),(1577,138554573062273),(1578,138553498493024),(1579,8264789916150617464863),(1580,68915671611059932532818076),(1581,563016480385097815),(1582,1098999266632761464),(1583,576514084724998173),(1584,1103515511516266616),(1585,599233708111389552671066538156),(1586,128656685883470),(1587,126457662603375),(1588,1080925489058799642),(1590,1761403),(1591,1080949679992332315),(1592,4665345431140046061065999055306766),(1593,644071375254183978),(1594,86869069840414),(1595,837755296758882318),(1596,117653784223767),(1597,7895864064968579342350),(1598,1103507265045233832),(1599,56220658967277997423804471),(1600,123157785567328),(1601,138554572234864),(1602,810742502202245148),(1603,1080962878159519856),(1605,102265185591326),(1606,9298244509318241558704),(1609,1026919682966642856),(1610,133053994713211),(1612,139104463233197),(1613,1139513521874501785),(1614,139103456174248),(1615,1053944577990287390),(1616,139100905865336),(1617,15704481912),(1618,128658296496230),(1619,138554170097787),(1620,1040427732599685255),(1621,1892438),(1623,1135035759562022942),(1624,1080963428250927248),(1625,7600896314764337471503),(1626,1089973375009251358),(1627,9297996781647895527547),(1630,4612231017209520439343),(1631,70727916309038398219673631),(1632,15368953979),(1633,601709890642776143012215996550),(1634,139104395657389),(1635,1058459725174530187),(1636,66526963753040),(1637,12483256374),(1638,927825092632322126),(1639,102262634700827),(1640,837753100084912186),(1642,1053939631262097546),(1643,1134992876058189917),(1644,544988887064920134),(1645,72846488427326089177825432),(1646,9298122867041077305433),(1647,9298249007415209754684),(1648,15033442394),(1650,927820694115704847),(1651,8855148803294063091727),(1652,3210012717842962784273),(1653,76473487400253688972263598),(1654,76473561164705937755898060),(1655,1008908581582118970),(1656,9298244509318174343337),(1657,1135039612953878697),(1661,1139543212446843053),(1663,71032730677460326423969948),(1664,8855401009271242760281),(1666,7895909108658951888924),(1667,4612231017210728382493),(1668,927820696128970767),(1669,102264246067216),(1670,103916399558776),(1672,9298240006267967348906),(1673,9298194911440975388719),(1674,70729023347846359231479822),(1675,1035913683047768091),(1676,67705675587508867499802646),(1677,4464630033127280664598),(1678,8486466127797655748697),(1681,1135035764393869423),(1682,1035951073422860384),(1683,1135033563760001135),(1684,9298167937122211668057),(1685,1053968769125048378),(1686,138548666654744),(1687,128658296397914),(1690,508932599234945041),(1691,72846193301955953345216706),(1692,932352336927637648),(1693,1139543762806776013),(1694,272379149696120355717663416337),(1695,126456320450662),(1696,1080990366889271354),(1697,1080990369439408224),(1698,8265105214309727010905),(1699,1080987070233444441),(1700,1053965470590263392),(1701,86871888060443),(1702,3948017612972643278877),(1703,279253415547322393),(1704,131956831354991),(1705,1035907082286850064),(1706,7637740263871517638790),(1707,45943424333390410040934422),(1709,837749804301860987),(1710,842260551895662712),(1711,8634112134683976319087),(1713,8892384612298606108870),(1714,76473450479738993235148974),(1715,1035941176476033082),(1716,1053968767246000158),(1718,70729761217633499822145562),(1719,73450656103665879947215002),(1720,6309142291667310993422),(1721,1080992017096761486),(1722,70375254491216),(1723,101716906541213),(1724,76472970819351584230146242),(1725,7932942221043364503687),(1726,13960339651),(1728,16175112400),(1730,7158178969948368552070),(1731,510084796982914326715280252970),(1736,128656685858927),(1737,1135035762783256687),(1738,396364601467789337),(1740,132506519584814),(1743,109407313256470),(1744,463901001544753174),(1745,116004383023126),(1749,7895918115855454847000),(1750,69520835398016121264390166),(1752,510084495378747827149696221318),(1755,279249017500778513),(1756,580990743364321294),(1757,71032730677460326759514268),(1759,409857804741091353),(1761,85216312156182),(1764,114907555831896),(1765,576527830096527407),(1767,576527827814826031),(1773,1089999761274945598),(1779,5132048865549338369752181948137666),(1780,806231754541260942),(1782,279249017500811281),(1783,599219805427561476992711934087),(1784,121509860958363),(1786,1085497266461343889),(1790,78619242389530),(1792,121504625598552),(1795,106665178685613),(1797,85215842394137),(1804,576514084724932637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc5bf853b05d5 0x7cc06e40ef815e 0x4cc582864e83e7 0x1b3401b85e50d42) (w 0x3bc366814701de 0x4cc62f86cc81df 0x49c365862d06ea 0x2cc5bf80ef0816)) (q (w 0xa0e47d80dc81df 0x93414142af93ee 0x12a46cf84828507 0xa0c29d8aa71226) (w 0x8341588187032a 0x108a141c9ad050e 0x380460842eb8956 0x36c43b883906fb))) (q (q (w 0x2e341438837022e 0x103a1c2c10910b2 0xbac4e489d9065a 0xa0c4d6838485d7) (w 0x2bc0778b8d0816 0x4c408480b3006e 0x8468c81470276 0x102c1418b69068e)) (q (w 0x3bc0a38131171a 0x4240598037015e 0x84c2b382b0870b 0x102c1418b69070a) (w 0x2cc0a38131171a 0x2bc0848037050e 0x33a42f7428381de 0x152214dc33b0536)))) (q (q (q (w 0x4ac3ac82530652 0x2fc46ab812b0686 0x2e3407780370166 0x1b22194c3470042) (w 0xabc231886305b6 0x27dc158824d030e 0xca45b4820f091a 0x42401b82870166)) (q (w 0xabe5c680af01de 0xca60df8dc90641 0xcee41b837d01b9 0x36c0348ad10c29) (w 0x2d8c1fa823b04e6 0xd1c010833b061e 0x185c0df832916d2 0x2cc5c682af0162))) (q (q (w 0x2bc0848037050e 0x2346f341bf81de 0x12fc1878b630f76 0x14ec1438837012e) (w 0x1d62046c0af037e 0xecc1c38615078e 0x7401840978762 0x7621d88150622)) (q (w 0x1b2400e800902f5 0x2c9427b809705b6 0x2d4c608823b094a 0x20dc05981630ace) (w 0x84099840b0506 0x3740df80af0a76 0xa1c01b8109011a 0x14ec04680dd18c6))))) (q (q (q (q (w 0x2bc0848037050e 0x7cc29d80ae803b 0x42400e8287006e 0x23616d80968063) (w 0x64457284a90906 0x846588215030a 0x25c49c82b0812f 0xc429d8241050e)) (q (w 0x2bc08480b3042e 0x3bc4fe801d0506 0x284c099840b006e 0xc607780b3050e) (w 0xc430183d70cd5 0x4cc205853b0042 0x2eda018c0af0166 0x25e335865d0f6e))) (q (q (w 0x6fe21a8ab10861 0xabe3b282fd0fcd 0x841578283037d 0x740188b8d10b2) (w 0x118c6e542fd8166 0x49c15782fd0d5e 0xdc0598069012e 0xc442c8b8d0506)) (q (w 0x2bc29d8021003a 0x14ec14d8020803b 0x2e4c5c680af0166 0xdc07782a70036) (w 0x761418031003a 0xc625f82eb095d 0x4dc0c287f102f5 0x424314812d16a6)))) (q (q (q (w 0x305a04bc01d006e 0x1fc441283030d52 0x236427b8483057a 0x37413689e30472) (w 0x2da41a385410062 0x2d4c09b8837041e 0x18a404b812d028a 0x7401b82870212)) (q (w 0xbcc1c083508063 0x120c26284ab0f5a 0x2be2a081f3146e 0x66c2558ad9115d) (w 0x155c5568cff01df 0x131403f838106a6 0x26420bdc01b121e 0x217c0bd80dd066e))) (q (q (w 0x2164057853b0f46 0x155c55680ee815f 0xd5429c853b1896 0x24c2558a930606) (w 0x243c03f815b14da 0xb1c16682cf099e 0x1a9c00d8859015e 0x64465881f1104a)) (q (w 0x2d4c09b87f1042a 0x25c0968141028a 0xdc14381090c52 0x29da018c031003a) (w 0xb62049c09d0a36 0x12bc3dd832d1496 0x15d41d3809301ba 0x4dc41b80311392)))))) (q (q (q (q (q (w 0xdc1438109028a 0x2b6442b4031803a 0x2a40e58d750b02 0x2ab4184835701b2) (w 0x66c52f8b6b0fea 0x90c65882eb1a6e 0x2b941fa83a712da 0x4dc41b89c90aea)) (q (w 0x2d4c0f886a70036 0x18a40968141028a 0x7401b82870212 0x12fc2548240812f) (w 0x1ec4237847b012e 0xc41618871089e 0xc600e80370282 0x1a204bcd530495))) (q (q (w 0x16341a786630a76 0x199c32e84db0b3e 0x2be47e819b0c9e 0x842fe82a90229) (w 0x179405a80970a76 0x66c00d84db1a6a 0x25e41c821711fa 0x25c36a8ce71395)) (q (w 0x6c0578c570036 0xe8c60b409783e2 0xc2078a4b019a 0x2c945b184c919aa) (w 0x304411d82210472 0x20e404b820f0fd6 0x504096803111fa 0x4dc3148b53028a)))) (q (q (q (w 0xdc084801d0d4e 0xc60598287106e 0x17943698d3d0d81 0x26ea04bc66f159a) (w 0x2c1435c40af97fa 0x2bc2c640cd959a 0x25c05a866f019a 0x255204bcacd03e2)) (q (w 0x4fc099866516ba 0x2be47287630da6 0x51430e40ef8ea6 0x23943b186ef01de) (w 0x18744aa866481df 0x23f406d81450266 0x42647287630da6 0x4243c785950f19))) (q (q (w 0x2402077c19b01de 0x165438e410983a2 0x1af439b41158e42 0x17fc2cb85f882f7) (w 0x1b6c2cb86d48397 0x8562c28db683e7 0x90633685970ccd 0x90e20580ab01fd)) (q (w 0xa0e36a859b0db1 0x312414182430429 0x5140a3813316aa 0xb7c328429b90b2) (w 0x51c099860b0bce 0xa6c59b8109028a 0xa6e07781a10b0a 0x16140848147143d))))) (q (q (q (q (w 0x188a154c0ef0342 0x514166c6250b2a 0x51407f42eb96ee 0x16146e188fc81ff) (w 0x66c1548b7705e7 0xbf40a38b5e85fb 0x66c154821505e6 0xc0c00f8034842b)) (q (w 0xf4200fc3bb01b2 0x52400f83bd047a 0x8e41fa810b0992 0x2da4608837911b2) (w 0x2d4c10782130a7a 0x20dc47e89111532 0x1d7443c401f850e 0x7c1268aa70a76))) (q (q (w 0x2ddc1438911042e 0x2a4087858501fe 0x85405a80b30156 0x7e0cd829b06ea) (w 0x7c08481450c15 0x6841ba82150156 0x14f4553401f81de 0x3fe0188287006b)) (q (w 0xfd42758d6d0cb5 0x14f460884231452 0x2a645a9820f172a 0x244447e80db01fe) (w 0x194433081130062 0x3bc0d0829b0266 0xeea07fc01f0336 0xe8c0b884431522)))) (q (q (q (w 0xde429f8a9310f2 0x304429e823b0042 0x1604107820b16d2 0x2c84077829b06ea) (w 0xc414388371222 0x66c5bb88fd023e 0x3fc00f88570212 0x7c01a8b52803f)) (q (w 0x66c5bb82870062 0x1d6a00fc0ff0212 0x2e2401040359656 0x3fe242893481df) (w 0x12a084c8e50ec5 0x16040eb41a1825a 0x21e20ebc1f10b0a 0x216c0eb81710a7e))) (q (q (w 0x68442b4215803e 0x2cc42d80b50162 0x2646f441a1842a 0x764028853b045e) (w 0x2662c2858117b6 0x215a10ac5850495 0x8540e880cd0132 0x26600f821710b6)) (q (w 0x1674066881f10ad 0x7442c280310132 0x216c10981f1042e 0x21e429f81a116ee) (w 0x216c0d0821502e2 0x24cc33e4099842e 0x4c15f85e91282 0x160400482bd001e))))))) (q (q (q (q (q (q (w 0x7c46dc40cd8b0a 0x1441a98aac8343 0x16142c081d9042b 0x2fa4099821303e2) (w 0x249c1748d7883b3 0x91c0b8840b0cc6 0x193c0a28585048a 0x19ac30182530266)) (q (w 0x4cc0a282170c9e 0x17746df85ee845f 0x68420980550bb6 0x4fc0a2821303a2) (w 0x2fa411781d88473 0x7c410980cd02d6 0x4cc11c8b950472 0x76622f8c7c819b))) (q (q (w 0x33420384c90af9 0x82c0ec8099003e 0x165436c40cd841e 0x2c14055822f8db6) (w 0xbac089823996be 0x84c04c80cd0266 0x33605580468133 0x8ee2c285810f49)) (q (w 0x2d5211ec1471961 0x16142c081470f4a 0x2640f8801f1892 0x26604c88590266) (w 0x140214dcab304cd 0x3fc43c42a995a6 0x8ac4c28c6281ff 0x2f402542e9846a)))) (q (q (q (w 0x93442d8585025a 0x254442b40bd8166 0xba429e80b3017a 0x93410b81d110b6) (w 0x314205ec0990562 0xa0c5aa823b03ea 0x514126801f1892 0x36aa0fac1470266)) (q (w 0x242c638423b8a7a 0x201a179c5850b02 0x193c09f862d0b0a 0x8ec17982fd8266) (w 0x9640ca89eb155a 0x51c17481f50a76 0x8d405e81450266 0x7c0e882b1049a))) (q (q (w 0x8ba05ec099042e 0x4cc08982eb1216 0x264158824d16ee 0x2e1a04cc217017a) (w 0xbaa05ecc491416 0x44a0fac1470472 0x19420fac1f50266 0x9e410b857f03a6)) (q (w 0x264143801f0266 0x192c059423983ea 0x1e8429e83750477 0xa5c11581330472) (w 0x26411b81f5050e 0x1b9c2ce86f4846f 0x15fc14381d30473 0x8dc5bb8279042e))))) (q (q (q (q (w 0x93a04cc01f0132 0x7c41a742378afe 0x16142c08908849f 0x90e1218b0485d3) (w 0xd420fac1f516ed 0x250437d42eb86e2 0xdd2179c2bd057e 0xbd40f885cd069e)) (q (w 0xb8c17383010816 0x264c0a3813311c2 0x51440a8403003e 0x195a173c1f5080e) (w 0x51c0998aad1836 0xbd60a286110d8e 0x7d442982f305ce 0xb9e0fa88531b02))) (q (q (w 0xbfc10a808b1a29 0x15dc4938c050816 0x7c415684c901ba 0x27ac09984fd19f6) (w 0x5141b881470346 0x7d4411809903a2 0x85617382f305ea 0x68c411853f0fa5)) (q (w 0x1c23a885c85ff 0x28fc1488541091a 0x30141ce8b2f0aee 0x4cc18582ff07c2) (w 0x5141b881470346 0xb9c411821505ea 0x7d404c81d105e6 0xa442998576842b)))) (q (q (q (w 0x132c2648c1f05b2 0x72460f42e79046 0xbd62bc85011232 0xe34281844f03c5) (w 0xb9c60f848b05ca 0x35f419082f50996 0xb96484887883c7 0x7c2c2858103c6)) (q (w 0x85457a81f510b6 0xbfe48c8c1e85eb 0x7c2c2858105c9 0x215c35c805510b6) (w 0x295417f42e5842a 0x38409b863885ff 0x1aac177803301da 0x5bc12684830332))) (q (q (w 0x8e410d8bff12a2 0x14fc0598031016a 0xbfc22a84f505ce 0x216c010844f1932) (w 0x74469c82e506de 0x215c35c805505ea 0x14ec10a8af503ea 0x35dc662403385ca)) (q (w 0x353a0ccc16702c2 0x50409d804b0f42 0x9a442b885b0b0a 0x7441098df50996) (w 0x7d410a8af50066 0xbd40288a8c8067 0xc84242887902e2 0x2bd442d85810a06)))))) (q (q (q (q (q (w 0x2a6a134c20f042a 0x167438e42e58b02 0x14bc2b942f58e0a 0x21e455082e50042) (w 0xb96242848d09ea 0x2cc5c683831b29 0x8429e82ff965e 0xa1c2b782390896)) (q (w 0x7d442d81090132 0xc0e25c82150096 0x8e4297844b0041 0x21e418180dd0aee) (w 0x4b40b0809903a2 0x167417284ff0972 0xda441182f505b2 0x424019826906de))) (q (q (w 0x83c10a8af503ea 0x2e34058850885cb 0x14fc01083038166 0x216c2ce82e50a76) (w 0x854019812d0096 0x23445c4875885cb 0x248c158430988c2 0x2e3405883088617)) (q (w 0x14ec010853f11a2 0x4b4025885b08c2 0x86c20b830a8613 0xbfa185c20f0afe) (w 0xc2c010853d0a5e 0x37217fc04b10b6 0xbfc11c830b850e 0xb64172830910f2)))) (q (q (q (w 0x4b4134836906de 0x26400f81d102c2 0x208c10a82f515ea 0x82019c03303ea) (w 0x132c2258c1f18c2 0x158462e85790972 0x8e408488791942 0x2640198ca11102)) (q (w 0x9a60fa821503a2 0x78c2bc836f05cd 0x7d417a8ca104d2 0x9a6019821515ea) (w 0xdbc22581e310f1 0xe3425c82e70042 0x4241ed8c1f1232 0x85457a81f505ea))) (q (q (w 0x78e134859d0066 0x216c0258b8d17d5 0xa4460f42698166 0x78c11c42e5852a) (w 0x74401982e51102 0xce0fa82150132 0x2c7412681d70561 0x7c29f887902e2)) (q (w 0x7d410a885b05ca 0x75c1348ce083af 0xf720ebc215025a 0x307c0f1c5311b46) (w 0x2cc5c6887b0162 0x216c04c853b0a7a 0x7d4096804b05ea 0x16cc06e4269842a))))) (q (q (q (q (w 0x840eb823905cf 0x2640e8812d04d2 0x75e0fa821505ca 0x216c670821b0451) (w 0x8e464c80dc8453 0x2640e885070452 0x75c42b82e50212 0xc2114c21503ea)) (q (w 0x50404b42698a7a 0x2cc60f82550562 0xb942c0853d10f6 0x2e340f1409784d2) (w 0x25c60f80b30816 0x74443d853b0a7a 0x75c42b82f50132 0x8a4010821503ea))) (q (q (w 0x6541cf8c24812f 0x13442b682b107ba 0xf720ebc20f02ca 0x14041e583a7073e) (w 0xbd429e853b03ae 0x3fa0ebc20f02ca 0x3fe42d85bd14aa 0x2cc5c68beb19c1)) (q (w 0x112c02588790a7e 0xac406e82570472 0x42407f84b909a2 0x84107816110b6) (w 0x2bd4019809703ae 0x74404c81f5042a 0x25e25088788067 0x3fe28085b115a5)))) (q (q (q (w 0x75e14e8a570d71 0xe9c15881950a0a 0x16142c085790aea 0x5c4107816505ea) (w 0x78e42d8a5510f2 0xbd42c2858103ad 0x216a0ebc85b02e2 0x17c42b4215846e)) (q (w 0x2cc53883410262 0x140429e835703ae 0x59419c82150042 0x9e452a8879041e) (w 0xcc0f182870472 0x1ae20ebc1f5003e 0x17c02c88570262 0x16042bf84a283c7))) (q (q (w 0x85418b8ce0842b 0x8a60848033003e 0x2b220ebc1d70972 0x68211bc5810afe) (w 0x68601981e3003e 0x32642ba8bbb183d 0x250a12ac50705ca 0x50442b86b9167e)) (q (w 0x307c662889f025a 0x68412a80210912 0x75c17282290972 0x68601981f510b6) (w 0x75e158814504b1 0x4cc56f42298912 0x82c2f987a504ab 0x122411481f10426)))))))) (q (q (q (q (q (q (q (w 0x2afa114c5850b02 0x95e51885f306ce 0x102c045853b1b59 0xe0c0a28133155a) (w 0x14c429e80b3165e 0x7c4109826904ae 0x68411484cb0132 0x7d400f80330672)) (q (w 0x102c48b8dac8117 0xe0c2f681450266 0x14f40598b2f0582 0xce404c8531071a) (w 0x7d441b81a10066 0x22e0d0808b03ae 0x7d2114c1d70341 0x353436f4257980e))) (q (q (w 0x1c0431981b91222 0x2640e8800f0e22 0x187214ec03303ea 0xcc5ae8421015e) (w 0x2bc5ab8752815f 0x32cc17440af8972 0x2bc06e86c10dda 0x102414e85ed028a)) (q (w 0x7c0e8825707ea 0x117401983390132 0x68409981f50996 0x2be04580210452) (w 0x7c2c2858116c9 0x7c409980330672 0x2be0d080af0426 0xddc15881331b0d)))) (q (q (q (w 0x16044fd85750a72 0xcc19c801f0b0a 0x2bc0fa81a1028e 0x274412a408b8116) (w 0xa446428abf0afe 0x9e41438297052a 0x6840fa801f0116 0x205446b848e8117)) (q (w 0xfd420184d1053a 0x83c0b281610342 0x2be0fa82970116 0x7c37782370dc9) (w 0x282c33242298066 0x8545058b70846f 0x1645ec4237846e 0x8dc12ac42b00be))) (q (q (w 0xcc00f81330452 0x12e414b82870342 0x2be0fa80af0ae6 0x198a114c17106e9) (w 0x22d411486ed141e 0x7c2c2858103ba 0x15bc099825514aa 0x7d40458287015e)) (q (w 0x1142057c0330342 0xbf2023cc27008e 0x7d60d0803300be 0x2640b080dd008d) (w 0x514099805f03a2 0x2bc0fa813f028e 0x161401981a10116 0x12e45b88214808f))))) (q (q (q (q (w 0x31c4099866514aa 0x4cc023864f0066 0x16142c081a10116 0x4cc0198255003e) (w 0x165c37840338342 0x9045ea88c1152e 0x314c2c28133027e 0x22e0738a64808f)) (q (w 0x2be0e580550481 0x2bea06ec1330c9d 0x51c62488870816 0xa0c42c8133028a) (w 0x14f409f8781069e 0x2164141801f0a76 0x686010803304d2 0x86c00f857f0535))) (q (q (w 0xcc14181a1170e 0x2dcc045826683eb 0x2e1c10d801f0afe 0x74404c81610616) (w 0x4fc01982830342 0x1a2200fc03310b2 0x7d2045c2950522 0x4fc0998c4905ce)) (q (w 0x216400f808b028a 0x7e019809903a2 0x51c09980af008d 0x90c00f803318a6) (w 0x51c09981cb0482 0x7c62981f3028a 0x8d4158401f8066 0x2d7c16f81128067)))) (q (q (q (w 0x8bc16681470266 0x229c53240478b0a 0xac411f8b630506 0x1c5a04cc291003e) (w 0xa0a057cb870dbe 0x232c2b380db12aa 0x74404c80af16a6 0x266148801f02d6)) (q (w 0x4cc62486550e2d 0x1c5c2cd861e815f 0x2bc04c860f0c46 0x266148816b003e) (w 0x263424583590771 0x20540ec88d7147a 0x1eec24489fb0812 0x12fc50c8b630426))) (q (q (w 0x7c0b5816703a2 0x8f402380990522 0x266023809903a2 0x4542cd818d0e29) (w 0x12c2057c4970e3a 0x14fc01841159ae2 0x2d5443f8c48831b 0x7c4104813302e2)) (q (w 0x158c29d82b10f02 0x1604141808b0d12 0x68600f809904b2 0x74445e8b6917b9) (w 0xa545d741cb803e 0x6840e581690416 0x44a0d0c099003e 0xb341178133184e)))))) (q (q (q (q (q (w 0x82c280837102f6 0x7c04c86a30986 0x312204cc1a10b22 0x4cc0598b730632) (w 0x6345c3853f027e 0x2640238ac103ee 0xb7c62441a1803e 0xa0c0a3813316aa)) (q (w 0xa1c67541cb8b0a 0x83c4198baf10e6 0x72c0fb41f382ca 0x26402381a103e6) (w 0x51400f81d1015e 0x2660708116808f 0x1fe20d0c2131be9 0x2dac16c832d08de))) (q (q (w 0x15e45b183a705ea 0x2b0417284bf106e 0x11c5bb801f10b2 0x86c0c682388397) (w 0x14a442d857f0a22 0x307c244802116c6 0xb9441b8baf0416 0x7c5bb84bf1582)) (q (w 0x4520f9c04710b2 0x2bd40f181f30882 0x12240e5848b1692 0x7c410583a7183e) (w 0x20dc2bc8baf16c6 0xbd42c28ac105ca 0x216400f8b77097e 0x93c5d74115808e)))) (q (q (q (w 0x45443c885b106e 0x2ddc42c85a30336 0x35920e5c01f008e 0x7c0e881cb050e) (w 0x72e0238b7710b2 0x78e31d859d0c8d 0x160464e8bcd0b79 0x216400f8b77097e)) (q (w 0x11c42d887902e2 0x7ce08a81cb0882 0x7cc5d784891869 0x4540e584590f62) (w 0x11c42c8b77097e 0xbd407f401f803e 0x7c00d8859040a 0x2c407740478b0a))) (q (q (w 0x216c0598b8d165e 0xe7c670853f0096 0x2f4c5d782f505b2 0x8fc4b284c9040a) (w 0x132c60f81db1092 0x21642c2801f0036 0x19e411c40ef808e 0x49c08588571402)) (q (w 0x4246708a4b062e 0x25941028bd3175e 0x21642c2801f0036 0x140c1b78af507ea) (w 0x307c10280ef0916 0x7c00d80470996 0x8fc2bb88590b0a 0x11c2658c1f1092))))) (q (q (q (q (w 0x21642c2801f0036 0x6c5b68a6e81df 0x247a07fc585003e 0x6c102817f1686) (w 0x8208ac585003e 0x66c07f82690942 0x15fc077887915de 0x2f4c5d781090b02)) (q (w 0x161400f801b040a 0x216402384cb0972 0x8405f809681df 0x2b9c57c82690336) (w 0x12e4077816306f6 0x2f4c5d78109008e 0x15fc42c82051092 0x161400f801b0b02))) (q (q (w 0x30746f740478ac2 0x10fc26683710102 0x14e446f883d05a6 0x4cc1348b6716fa) (w 0x20dc4e4813f028e 0x205c11f81d7030e 0x7c00d82b1008e 0x30b45b940978b0a)) (q (w 0xa0c0fb8b871892 0xac409981d706f6 0x7c00d813f028a 0x2eac04b80470b0a) (w 0xfdc6d840978562 0x124c08a80450fe2 0x14fc28988cb15ee 0x7c00d8195006e)))) (q (q (q (w 0x3fa022c2350b0a 0x2af4022873d08ee 0x2ebc2818501032a 0x4fc0a3813317a6) (w 0x10e41588145113e 0x161400f801b0876 0x2992022c047012e 0x7dc6248b731b7e)) (q (w 0x51409f80450506 0x20e2022c0470266 0x9c0b981d91c16 0xdc29f853d0f62) (w 0x7dc14181331892 0x11c0fc81fd028a 0x7c00d8045040a 0x30b462440278b0a))) (q (q (w 0x4fc5b980978266 0x2e1c0a281f70506 0x6c0228205004e 0x9e0238585003e) (w 0x7aa022c0cd1661 0xf643654047862a 0x1fec42c40bf8c9e 0x1f442b40cd880e)) (q (w 0x8e442c8a0b0302 0xa5c2c2801f0036 0x3be0288027050e 0x4cc20189830179) (w 0x144143829701de 0x160c1488295157a 0x6c2b887bb019a 0x3360138585003e))))))) (q (q (q (q (q (q (w 0x10c1c4807d0179 0x161400f801b0e0e 0x1440138287052e 0x2e645914043819a) (w 0xa4414a8c1f10b2 0x161400f801b004e 0x7dc4538c48817b 0xe241ba8b8714ca)) (q (w 0x2f40a281330876 0x10e01382870086 0x2f411c88b710ad 0x4c40a38287052e) (w 0x82021c0270086 0x24dc25780cd8a2e 0xa1c11c8ce10e0e 0x216425f885b004e))) (q (q (w 0x3be42c88210a52 0xd8c3d880c506fd 0x3fe52084bf0712 0x3fc29e80ef0165) (w 0x21641c48ac1010e 0x10c4118abd017a 0x161400f801b052a 0xe8205ec0270522)) (q (w 0x12fc560892910e6 0x10c4118abd1066 0x2bc0138291052a 0x161400f801b017a) (w 0x2be50385728087 0xa5c5b9809706e9 0x10c0fb8287170e 0x10e01380bd028a)))) (q (q (q (w 0x22a04bc19b03a5 0x10c05ec20503fa 0x9c2c2801f0036 0x7c05e801a8087) (w 0x9a05ec0270b0a 0x30740f540ef8892 0x3fe2c2801f0036 0x27ac624845714c9)) (q (w 0x6ec20580ff0316 0xa1c14a800b0726 0x5140a38043004e 0x161400f801b0266) (w 0x2d6c0a840ff817a 0x6c0db81e9186e 0xa1c14a8585003e 0x284208ac043004e))) (q (q (w 0x180c32b87cb078e 0xa5c6a5823b0cd6 0x4cc0598145004e 0x14ec08a853b0706) (w 0x14f407f80bd0582 0x6c594808a81ff 0xa4414a8585003e 0x2f407f808b804e)) (q (w 0x3124022809881ff 0x4cc013829716e6 0x20aa04cc585028a 0x29bc293816f042e) (w 0x14f427f840b0ade 0x3fc09980990316 0x9c143853b0bb2 0x6c04581450086))))) (q (q (q (q (w 0x22e05e8585003e 0x8410d813304c5 0xa5c13c857f0116 0xfac670408b804e) (w 0x110c077849f0a2a 0x4242c0857f0436 0x29bc0bb88790972 0xa1c42c818b09fe)) (q (w 0x7c00d80bd0086 0x22c01382e50b0a 0x78c0738ce08133 0x39e01382970116) (w 0x20ac10b8da30a4d 0x4b40258b8d0162 0x29bc5d1816f0ade 0xa1c172818b09fe))) (q (q (w 0x9c14a80bd0522 0x8429e80b30086 0x6c04588590132 0x215a025c585003e) (w 0x2cc073804b0c96 0x22c04c80210a7a 0x11408d404b86ea 0x194402bc0570117)) (q (w 0x179c4f581330dc2 0x8e40a381450316 0x1b0455f81fd170e 0xa4414380430096) (w 0x7c00d8027052a 0x14404540278b0a 0x27ac09984710226 0x2ddc0a2822f06e2)))) (q (q (q (w 0x6c0138591040a 0x44a00fc585003e 0x51c0998b5f00ae 0x16145bb8145045e) (w 0x7e013801f02f6 0x9e463832f1281 0x2c0a021c01f0b19 0x10b2025c6c71752)) (q (w 0x15e176807b035e 0x8cc3c689590939 0x22e00f853d0672 0x1a427c87b90f25) (w 0x113429e808b0e52 0x1e1438e805713fe 0xd4c00283390466 0x15e00f82ed00f6))) (q (q (w 0x1400181010205 0x37f202bc05700f6 0x26e433583390466 0x3dc06d8461000a) (w 0x26645087488117 0x19ac04587850a7e 0x19aa045c0db01ee 0x16a46ae853f0132)) (q (w 0x36c450409981b6 0x63c2ea80570e92 0x46c33540998132 0xce4119805100fa) (w 0x2f454181ee817b 0x85c36c83390466 0x9c2073cd0d04de 0x343419c823311c6)))))) (q (q (q (q (q (w 0x7ba077c16f0db2 0x22c0778c4501a6 0x2f448e40d381ce 0x1e1426b8344817b) (w 0x1e4c53183390466 0x175404581e90402 0x7c48e8c3700f6 0x1b6405a87d481cf)) (q (w 0x1f433580bd01ce 0x13744ef40bd923a 0xf443df87590f1a 0x2ac3a4862301b2) (w 0x8cc38e877b016a 0x92c00f80950672 0x1c7413b821714f6 0x19ac57c83390466))) (q (q (w 0x6240b7802100fa 0x298c0bb87b10f0a 0x247403d85d50116 0x2f605e86d9186e) (w 0x14fc06980b50e91 0x211c0e4866b15de 0x274c53d8bef0db2 0x2c0458a6d04ee)) (q (w 0x22e05e871d000a 0x246c60c807b02b9 0x274c13a8bef0392 0x36604580bd0e3a) (w 0x26606c808b0131 0x188c0978e190ed1 0x1b641ab80d30162 0x191c1a987590e92)))) (q (q (q (w 0x7bc2d480570056 0x19ac0e78d5d01e2 0x22c05e80d90132 0x1c743454057803e) (w 0x1dec4e9827714c6 0x261c05a88d48117 0xefc4f8866b0e6a 0x17f436c877b13a6)) (q (w 0xc0bf818500c2 0x7a2030c0570116 0x1dec55c8d0d02ea 0x1843f2827513a6) (w 0x1a6c030c71d04ee 0x1752045c275000a 0x1632045c08b14da 0x1a400f805718ce))) (q (q (w 0x335c61d409980c2 0xa14143812d0ed2 0x2644f881310266 0x7c02b86d90116) (w 0x41a030c0611172 0x18413b408b803e 0x9d41458bee80c3 0xbc4df409993a6)) (q (w 0x141205ec01f0eb2 0x1fb43948bcb08e6 0x13646c88793112a 0x7240e681e9017a) (w 0x2f602b873504ea 0x34e3cd85510eb1 0x2645f780bd0f35 0x2660d789d300c2))))) (q (q (q (q (w 0x6bc04c89e100c1 0x1b64153890280c3 0x19ac030873501b6 0x19c0d780570bfa) (w 0xfc04e85d500ee 0x464335403f80c2 0x19e03080db00a2 0x19c04cc0771ab9)) (q (w 0xa1c06f406780c2 0xfc138809900ce 0x1b6201fc1af00c2 0xcfc3ac406193e2) (w 0x14436c89fd0ed2 0x18403585fd0f1a 0x25dc3ac4067807e 0x19e39a80670f1a))) (q (q (w 0x19a035ca630041 0x238201fc01f007e 0x7c4df4067880e 0x27600f814e8133) (w 0x189205ec01f1b9d 0x18d206cc61d0a9e 0x184436386e1185a 0x7c4cb40e78cae)) (q (w 0xfa41048ce481df 0x16410685e681ff 0xa1c14a86e1157e 0x8241068b688203) (w 0x1644f94103955a 0x28da083c6e11966 0x4260188c930a7a 0x17c42fc8a2f1a11)))) (q (q (q (w 0x14fc02c85db0bea 0x342202cc20f0062 0x1cc467283fd086e 0x1c9c30886350bd6) (w 0x4cc084820f00b2 0x12c0938131025a 0x40441b81070206 0x5600a867c80b3)) (q (w 0x3fa080c2a50085 0x29ac34f84e7137e 0x96c02c804b054a 0x7c5d9404b803e) (w 0x195402f86fa80b3 0x40e00f897a81ff 0x82083cb8b0cd5 0x141c29c41098446))) (q (q (w 0x4563f280208227 0x820a7c507089d 0x149401041518a3e 0x5ee283822c82e7) (w 0x10ca0bfc507072d 0x7c2184185803e 0x62600f854a830f 0x13c20c5c01f0a8d)) (q (w 0x7c2b241cb803e 0x74e00f856a839b 0x15020ebc01f1ae9 0x141c29b41d98a0e) (w 0x7ae283822a83c7 0x1ec20f9c01f09e5 0x141c46f41f58a0e 0x82600f897683ef))))))))) (q (q (q (q (q (q (q (q (w 0x277a106c01f13cd 0x7c5dc4215803e 0x8a628388b88447 0x82115c50715b9) (w 0x141c16e422d9356 0x8d62838682845f 0x1df211bc01f185d 0x141c57242398a0e)) (q (w 0x9065fc8020847b 0x82121c01f11e5 0x7c20c424f935e 0x95e00f89ec84ab) (w 0x3262131c50719bd 0x7c62142698a0e 0x14e00f805284df 0x82141c5071969))) (q (q (w 0x141c34d429b9ade 0x64e2838192853b 0x2a9a153c5071a75 0x141c51b42c18a0e) (w 0xb4e5978020859b 0x26d216ec01f1111 0x7c3ee42df803e 0x89e283822685cb)) (q (w 0x2192173c5070669 0x7c44d42e98a0e 0xbf600f83c485eb 0x2882034c50700d1) (w 0x141c6ed42ff8a0e 0x141c4ac4309803e 0xc3e00f886e8617 0xd12188c8730041)))) (q (q (q (w 0x325218cc01f0a0e 0x141c15043298a0e 0xcb600f8d128543 0x82197c01f1769) (w 0x7c3a043359472 0xcee00f8dca866f 0x13b219fc01f06b5 0x330c0104341803e)) (q (w 0xd1600f8a268687 0x9f21a3c5070819 0x13c010427d8a0e 0x8962838224809f) (w 0x8200fc01f037d 0x2bc01041bf8912 0x10a43b782d88043 0x1f443ce897d063a))) (q (q (w 0xb664498186815f 0xc7615880170085 0xd3e3a6802f0ed5 0xd66021835184de) (w 0xd6e00182ed1405 0x164c3bf81791435 0x8ac03683ba86c7 0x2af45a9823f102e)) (q (w 0x8145e988c3009e 0x5d40bc812d15fe 0x24061802b1c0e 0x9ac636831c8057) (w 0x24002836313fe 0x1b603b8aff06b6 0x224c0218257069d 0x77c13880931782))))) (q (q (q (q (w 0x31b4015806d055a 0x4b457f835b06c6 0xae03b8d7b0266 0xeec01c82cf02fd) (w 0x26c2016c005005a 0x1d843b2876908d6 0x1b62ab81d70073 0x12e401c81cb0f8d)) (q (w 0xd6403683f50af2 0x52c186802d05b6 0x7c40fe85570a7e 0x7bc0f68a1b04d6) (w 0x31b41ad83630056 0x4b40998aff1af6 0xae03b80c30262 0x113428c80930449))) (q (q (w 0xab410282710296 0x4c401581af121a 0x562015caff00ee 0x5540ab82051222) (w 0x6bc07b80f913fe 0x7d41a1402d987a 0x116445e83bf13c2 0xb44e98c3d1c0e)) (q (w 0x20bc51d4039835e 0x56422e8205077e 0x23f44e980390e52 0xb601581af005a) (w 0x1b616583e51165 0x1f40a5826f04c5 0x9e405c8c8d1732 0x4cc093820517a6)))) (q (q (q (w 0x24e016812d0262 0xdfa0bfc1611155 0x4b406741cb80fa 0x1946c941df805a) (w 0x305402182259262 0x5fc14d834703be 0x4cc0498849002e 0x8145d08bd3005a)) (q (w 0x24e0898a92802f 0x654423850314e2 0x4c452480c10266 0x2d4c24d88cb045e) (w 0x14fc09388fd050e 0x8145e980170296 0x20e4173814a802f 0x30600b88fd050e))) (q (q (w 0x1b6a089c79d0085 0xc220cac6cb005e 0x63c5cd41df8fa2 0xac543807d108e) (w 0x8bc1a881de845f 0x4c40608017005a 0x4cc29f814b025a 0x22e26f808a802f)) (q (w 0x54c16581330125 0x1b2049c287059a 0xb1c099812d023e 0x22c406809302be) (w 0x175c4bc80f11076 0x3e46aa867d005a 0x52c00b80f70056 0x1c40d889b8802f)))))) (q (q (q (q (q (w 0x137c37740038006 0x13245d8402b8dc2 0xb60b585790aee 0x99a036cc4f0e99) (w 0x934051407181da 0x163c270801a8117 0x6c01786ac8127 0x311c3a940a38d7e)) (q (w 0x1b4c26a86d48183 0x6c60a28044823f 0x8520efc3f5030d 0x1b32094c6cb0252) (w 0xef41fa8439030e 0x95e1fe8186845f 0x1f0c131c03101bd 0x1b32137c29f0d82))) (q (q (w 0x4c409985e5068a 0xa6e11983bd135a 0x2d4c0f884ef14f9 0x27240fb84b9047e) (w 0x5c06f8a79181a 0x1b64137822f0536 0x4a6094829f0d82 0x2b3a0fbc4011791)) (q (w 0xc4c3e4422f84c6 0x98e4fa8042847f 0x3ba137c8910085 0x10ec20740ef9ab6) (w 0xaa214dc2c90a02 0x331412c81451496 0x15e42ba83a70536 0x82c265816102ce)))) (q (q (q (w 0x25fc3284167852a 0x966059862f0dca 0x2bba0b3c19902cd 0x2eba0ccc161034e) (w 0x5c0184295840a 0xa7c4f886ed0537 0x27c402142a98da2 0x1b6c5f286cc8593)) (q (w 0xb3e5cc816c8597 0x1c92173c34f11d1 0xc3615784d90446 0xc3468084d9171d) (w 0xc3605980690086 0x652015c8b10055 0x14ac1064195854a 0x61a1a2c769063b))) (q (q (w 0x20040eb4347971a 0x19dc3ac43518ed6 0xd6e0588b890eb6 0x18443128cbd0c45) (w 0x1cd40c9820c86c7 0xd8c165835b09ce 0xb2e07c82288327 0x23a21adc0771951)) (q (w 0x31a186c893061a 0x31e07b8a6d03ca 0x29aa1b1c4d50085 0xc5c33e43679242) (w 0x3dc41d83f30bae 0x2e0218bc30b01b6 0xbbc24184fb0322 0x2345014191954a))))) (q (q (q (q (w 0x2bc407b81230152 0x642046c2cb00fa 0x2346aa8b4102f2 0x562046c2cb029e) (w 0xd6c39f847d0e46 0x23403e81af0f82 0x4b454f408d8166 0x1a743b942cb9082)) (q (w 0x2fb42f98c8702b2 0xa044168a6b117a 0x81410181fd03e2 0x31c1ad821e86df) (w 0x31e0d78c3d0f82 0x31c2c9830b06b1 0xc5e18b8122818f 0xdbc099812d018d))) (q (q (w 0xc40468203040a 0xbf417340c78596 0x243405981330aae 0xd66046812d0262) (w 0xd3c0c4812b0eb1 0x21241128319049a 0x2f4c5768b19090a 0xd640488133171a)) (q (w 0x5dc0bc83170152 0x23406381ed121a 0x24605982cb0062 0x267c67888cb1579) (w 0x8145e988490242 0x2e44f08cf2818f 0x2e61028bd3018e 0x8ca063c039029d)))) (q (q (q (w 0xc3417382af0836 0x49c099812d170a 0x2e40638159007e 0x234059809100ee) (w 0x30f4421403f8062 0x164c0128366811b 0xc401f80a2804b 0x1b9c3ef85e68123)) (q (w 0x1caa05cc1330262 0x116427180af0fee 0x117422d82d705a2 0x5940b48bc70e12) (w 0x27f436740c782d6 0x89610a874e8243 0x2f4c0f8804b15d1 0x66c0b4816502d6))) (q (q (w 0x6a025c72b0036 0x1f6c102872b09ce 0x18f409c8618855f 0x1d3c37583b7041a) (w 0x8e436780b30e52 0x6cc29f801b0ee6 0x116406384db09aa 0x59434f877b08ba)) (q (w 0x10a165c16b02d2 0x5a40b2869f1982 0x12a165c2cb02d6 0x153c3b984b10e52) (w 0x1a7c22e8459196e 0x1f6c0b5816902ca 0x10a025c2cb0eea 0xb2c3ba8bd3055e))))))) (q (q (q (q (q (q (w 0xbc3a7404b8096 0x5ac34f804b005f 0x1d3a025c16902ca 0xabe3b981210412) (w 0x1cac3ed83630ee9 0x1a40908773055e 0x204c5b486ea855f 0xabc165c97d0626)) (q (w 0x5a40b2845902d6 0x208c1fa82d1108a 0xb2a157c04b0e9e 0xfd4168884508b2) (w 0x5a4025874f1046 0x10a025c16b02ca 0x6cc063804b0ab6 0x33b2025c121055e))) (q (q (w 0x208c025845d08be 0x3662063c2d505ae 0xb4422c80af09ca 0x5a45e3870905ae) (w 0x10a090c16b02ca 0x1a3c3a742af8a9e 0x1a7c112814b1a8a 0x5ac0b48165018e)) (q (w 0x1d3a112c04b0ebe 0x14fc6a281c107f6 0x11643ba80af0366 0x1d7c38482d705a2) (w 0x5a40b2869f0096 0x2eda057c77b02d6 0x5940b4816b1a8a 0x116c05784fd06ae)))) (q (q (q (w 0x12c3af877b08ba 0x2be09082248097 0x894057853f0095 0xbc34f404b818e) (w 0x5a40b2816b16d2 0xbe025829f0dd6 0x10a025c2430035 0x34a43cd40af995e)) (q (w 0x1d5426b8750818f 0x59640480428243 0x32e4fc802f0195 0x20520b4c1950325) (w 0xbc008416b805e 0x1e01780068023 0x1f8a0c9c02f1209 0xbc1e541c1805e))) (q (q (w 0x90e0178a48844b 0x24ba165c02f1289 0xbc3f542d1805e 0x5b6017816c85ab) (w 0x24aa16bc02f18b1 0xbc006430d805e 0xc5e0178686801b 0x30aa056c02f0159)) (q (w 0xbc5b54359805e 0xd9e0178c3886b7 0x304a1b7c02f1631 0xbc5d74375805e) (w 0x19e017806686ef 0x1a0214ac02f0529 0xbc1674379805e 0x3524102826e805f))))) (q (q (q (q (w 0x1d8a137c6e7053e 0x322025c29f0096 0x2c545883f1512 0x20bc0f681bb16b6) (w 0x227c13180c980fa 0x1b9c025829f025a 0x98a167c26f1a92 0x12c131c29f105e)) (q (w 0xdee6a486e704de 0x2fdc0b782190491 0x6ec5458b7d0082 0x12c366829f06f6) (w 0x98a020c26f0dce 0xb3c1588041038a 0x1b9c6a4826f0096 0x12e6a480428083))) (q (q (w 0x13540e2c6e7053e 0x8663b180410eca 0xce4119831b0ed5 0x1d92131c7630eca) (w 0xc410c426f86c6 0xc2c020826e859f 0x1d8c167814b002e 0x1d32137c3390466)) (q (w 0xd8e02082cf80ca 0x98e137876b04c6 0x98c3b5836305cd 0x98c14d821884c7) (w 0x98e58b80428433 0x10a137c2c90d99 0x3843a68893013a 0x1b344f88262813b)))) (q (q (q (w 0x1d8c3b084dd0432 0x98c5a9804a84c7 0x27c43b1876109ba 0x12e10282190d9a) (w 0x246c37383150c75 0x86432e89730526 0x66c13242639092 0xa3c31d80e1008e)) (q (w 0x33cc1b78b590dce 0x81410c865d0ec6 0x98c025884904f2 0x29540bb8a6e808f) (w 0x11c1488b5316b2 0x814424804b04c6 0x2ac5ef8afa808f 0x12e5ac81db0c2e))) (q (q (w 0x86432e86e716a2 0x1b340b380470556 0x98c29f803684c7 0x994167876a84cb) (w 0x197402586cc851f 0x9940bf82ab0432 0xa3c3738047040a 0x18ec13d809c8097)) (q (w 0x1b9c025889f026e 0x9943b58b17051e 0x197436689f10ec6 0x230a025c0470432) (w 0x98c4418aef038e 0x12c023820516a2 0x71e0bf88c2813b 0x71c3148309009d)))))) (q (q (q (q (q (w 0x1d8426e809d0332 0x1c1410280470096 0x1b3410c89f10ec6 0x1b344f8831a808f) (w 0x1dac3b187650432 0xc240a5404b808e 0x1b344f8804b006e 0x11c3b284d50432)) (q (w 0x1354137404b8ec6 0x12c6a487630eca 0x10a023c219008e 0x139463a404b809a) (w 0x180c16f8658809b 0x2d4618404f8f6e 0x10a131c6fd013b 0x137c24b82659672))) (q (q (w 0xa3e131865284df 0x206a131c53f04c5 0xa4e15c82bb00d2 0xf0c306812f0e05) (w 0xae415a83ad078e 0x194c29f86fd0e36 0x1374157426384c6 0xae415a8cd88557)) (q (w 0x4bc42a860c855f 0xad438d82af0e06 0xabc04e8652855f 0xa4c04ec14b0dfa) (w 0x1ca402488ea855f 0x6bc131809d03ea 0x1b72164c2af0dba 0x138c19e42938526)))) (q (q (q (w 0x1ca427c80730df2 0x7d438582b7056a 0x274164829306ae 0x11b4352407384c6) (w 0x1c2c15d82b500e6 0x1e9c352407384c6 0x183410886308527 0x49c38186fd0e3e)) (q (w 0x27f400b829b025a 0x52c01b421193e2 0xb942a7830b0e3e 0x1c3c131870b0422) (w 0xa7c137403780e6 0x1cc38780370dba 0x1ec6048006806f 0x1c7c08a80ad02ce))) (q (q (w 0x153c2a2830b0792 0x63c039870f0566 0x10c13180370df2 0x1c2c039870f09ba) (w 0x99401b823304c6 0x1c3c26e80370466 0xa4c131870b00e6 0x1c2c039870f09ba)) (q (w 0xde15d82b504c6 0x402039c9b10e35 0x1a401b871309b6 0x1ca04ec09d0d4a) (w 0x1c4c38582bb056a 0x84404e4073806e 0x1c7c0c680728203 0x6cc2ac86dd0a9a))))) (q (q (q (q (w 0x40436e421180e6 0x14fc1474101853e 0x145410b897501ee 0xae415d80730366) (w 0x84402184d50e1e 0x1b7401b87130202 0x11fa131c09d055e 0xc7c61b87c10512)) (q (w 0x1d412887c51176 0x85c13882630b76 0x6bc0d985a90a2a 0x1c3c37c82af0dba) (w 0xaec02184d509b2 0x40401b87130572 0x1b0c108809d00e6 0x1ce018876a806f))) (q (q (w 0x268c58089d302d9 0xe3c5304075835e 0x4060b081a8813b 0x6a621585d306a1) (w 0x9da108c1d1067d 0xdbc0f38613022a 0x23461e81af0262 0x45611983391742)) (q (w 0x334437a80b90465 0x1b9c14f810d025a 0x2e60868133053e 0x5c0e8809103b1) (w 0x95410c416182c2 0x8cc19c8161022a 0x4cc098829b040a 0x2e400b80b3024e)))) (q (q (q (w 0xfc0d94115821a 0x5c0e8889f038e 0x4541b78849011a 0x81409680b90536) (w 0x654051403f821a 0x181c1528608811b 0x26a45db40a38d4e 0x2c1c1ae82a50db2)) (q (w 0x8cc09984630262 0x28e01f810d0146 0xd74051851d0309 0x4cc2318131160e) (w 0xfe086803f0466 0xfc16081a704f9 0x28e00b80df050e 0x101205cc52b1429))) (q (q (w 0x49c09986e7163e 0xa7c3788acf1586 0x232086c03f0466 0x1472046c0df002e) (w 0x2c1c2318435023a 0x223435381310266 0x7ca06fc03f135a 0x121c0518b5303e2)) (q (w 0x163c0fa82a90542 0xd7c53c808d050e 0x43406f801700c2 0x155c16e40618a7e) (w 0x8cc19c81310266 0xa7c01880b3007e 0x8bc0968061045e 0xbf41a7408d80c2)))))))) (q (q (q (q (q (q (w 0x4c409681330aae 0x18411780b3011a 0x18601f82330672 0x2dbc66e408d8366) (w 0x49c09681851a0a 0xce409985570536 0x5c098803f0466 0xdd403b80388147)) (q (w 0x86201cc29b02b2 0x4cc04680390146 0x52c1174039807e 0x43406f80610072) (w 0xfe50e8a188073 0x10a030c03905c9 0x2363bf80438072 0x198a04cc0390131))) (q (q (w 0xd62051c78712be 0xe418c403f807e 0x14406d807481bf 0x91a086ca470c96) (w 0xe453a41158072 0x5862728042823b 0x10a089c0390225 0x94c3f041958fa2)) (q (w 0x1d943d58186838f 0x49c3b281e78f8e 0x2fea0f9c12d0266 0xe419f42198072) (w 0x4fc6378116845f 0x8ce01c81f30cce 0x199c11981430089 0x240c2fc414383e6)))) (q (q (q (w 0x4fc63787310286 0x50e01c81f30cce 0xd840f580fd0139 0xeec1d483490a66) (w 0x10fc1b3838f014e 0x1400983d50a7e 0x2741788214813b 0x2a40348755045e)) (q (w 0x1d1402281430a7e 0x7cc3338233016a 0x85204ec039027e 0x852053c0390f46) (w 0x1bc40ac80fd8fa2 0x7d43aa879513ca 0x27407e41438072 0x190c3aa80a70286))) (q (q (w 0x2d43a2853f027e 0xe40f986670466 0x31a4462409d8daa 0x7cc333813f18de) (w 0x7e4080409d813a 0x255c636801c814f 0xe408b401d9906 0x40601c81dc81fb)) (q (w 0x46208bc0390235 0xe412441198072 0x50e01c82448237 0x256a0eec0390495) (w 0xe410441eb8072 0x82601b82c483f3 0x2119c0370cbd 0xe410a4001806e))))) (q (q (q (q (w 0x6e01c801a806f 0x23d210ac039084d 0xe455742458072 0x92601c8788848f) (w 0xc6a125c0391bd9 0xe418442518072 0x98e01c8c7684ab 0xd02132c0390675)) (q (w 0xe4287426f8072 0x2f601c80bc84fb 0x2ba081c0390205 0xe415540af8072) (w 0x59601c81648513 0x10a01cc0390421 0x85c08a42118b26 0xa3e08787a0822b))) (q (q (w 0x1d2149c4dd0085 0x943bf429b974a 0xa7e0498042804b 0x10a150cac70085) (w 0x2d408f42a589aa 0x135432042a990ce 0xabe65380428557 0x10a0bfc17f11fd)) (q (w 0x12cc0da42838506 0x2c220dac3690982 0x1894058874b19ba 0xce40d442b38e96) (w 0x20e15981250106 0x1d2c0418b3f0cd9 0x38c07e40838db6 0x6a60288118824b)))) (q (q (q (w 0x10a159c8690085 0x312c06f42b59ace 0xfe4286895c856f 0x8240d2814d01d6) (w 0x16b42d785b70466 0x23c1cd80a50b56 0x35c06a82fb0032 0x111c0c4811b0462)) (q (w 0x661e680ab1216 0x23e33e84d90b95 0x1952052cd730905 0x28ac05480b50246) (w 0x86c0cd816f03ba 0x13dc25740d582a6 0x29424188f903da 0x35415f82bd058e))) (q (q (w 0x6cc0a9832902ae 0x202052c8110ce6 0x94c307812d0282 0x14ac5f080818e3a) (w 0x1fe427a880d1afa 0xafc257871d090a 0x23c02140d582ae 0x73c038880a811f)) (q (w 0x204410d8329011e 0x2504664880e80e3 0x23c040818a811f 0x59c1ab880d0a56) (w 0x1c406a81bb0e7a 0x78424184850e3a 0x55c0cd80a503ca 0x1c60a982bf057a)))))) (q (q (q (q (w 0x32aa040ca4f0379 0xafc0ab808100e2 0x6cc0a986c502a6 0x206179871480e3) (w 0x1c2047c0ff0201 0x137c0404071831a 0x2d468d408189aa 0x14fc0d987ff0e3a)) (q (w 0x202c3398153101e 0x285c09c85d0814b 0x1c741c3831d0c1e 0x20340a9853f0ffe) (w 0x19cc052880b00e2 0x148c38840a58366 0x154415f8053039a 0xc74097860e80a7))) (q (q (w 0x203429f87ff0e3a 0xfec02940d58ce6 0xe1c29580d5101e 0x55c29f87ff0e3a) (w 0x29432a880d1016 0x14e03881530366 0x23a038c54d0085 0x6c339817109ca)) (q (w 0x4c400a408f8672 0x66c19c808f15e6 0x14c2e181530ce6 0x31cc19340158036) (w 0x14c2e186730336 0x54c00a86fb0036 0x23e0778810802b 0x2a1c2e0814b18f5)))) (w 0x282400a81530df6 0x54c37d82bf057a 0x14b 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1769933346462318598),(1,1058472368014614667),(3,98967590600839),(6,837768498281513083),(8,98967590600851),(10,783720353205665926),(11,118210050777247),(12,164713282907300581937537245383196120678425),(13,1425454),(14,131951596888176),(15,702640714291093592),(16,9335115480016474161266),(18,579424250590500499239879409775),(19,623994626325274096917018099884),(21,579418204927974892459042201638),(22,76473450412170705508991157),(23,1049437680969285774),(24,16980295867),(25,103366241181872),(26,76166901946219207275765785),(27,7718420571),(28,131956831371311),(29,166075409194569132504813759595213142310929),(30,586846450401634976841080094856),(31,1139543212648317134),(32,8892384608998594437216),(33,999534),(34,1013393482733314071),(35,128657894269024),(36,8892398124748231794858),(37,86869606776862),(38,711631420736790558),(39,72543445094993611843182622),(41,1040425531965784198),(43,932347938948333688),(44,7718420539),(48,8188125263),(49,7674777888649368551563),(50,72846414716917036459466843),(51,76473192207307015183794383),(52,1007731),(53,842266599142613106),(54,123151342837847),(56,8389550190),(57,1008923976825536608),(58,1058448728514576526),(64,123708145262699),(65,76170222400688170847559697),(66,6936818038314202529935),(68,1085494517682487497),(69,132502895697977),(70,128658297176186),(71,837749804301860974),(72,69823362131476081516896302),(73,11677851755),(75,770182610516664370),(76,8389509211),(77,7600770212331275804806),(78,131956496031856),(81,76170812849650054277324850),(82,6309444074629558583374),(83,129208052736173),(86,1085466478256726191),(87,1135035759561916446),(89,1753174),(91,8892371099300633370793),(92,37783396492990288788643865),(94,8187928623),(95,102265185026070),(96,131957099716698),(98,72846488553454369823391887),(99,1135030265761988697),(100,4746596410652631726754747424956568),(101,1085496717980836020),(102,16443531378),(103,9298244509318241443992),(104,126997284249623),(105,16912441464),(108,1135035759159369752),(110,15099936798),(111,942190),(114,806210857444040729),(115,7600896314770915000398),(126,2080587798),(128,495421800352890894),(129,126457662619695),(131,711652310518538270),(132,102816485367922),(134,8670811983986913894431),(137,131956832059514),(138,98410049232918),(139,2080555022),(140,2080587790),(142,50029859676174),(143,131957099716662),(144,131956831281242),(146,50029859676182),(148,14563565622),(149,4243188036150737166358),(154,62569069307998211073687698),(161,30790016974886),(165,1761394),(167,15705333875),(168,134705409581170),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,9298240006267967332527),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(176,8188125231),(178,16912957550),(179,16980517037),(180,623989487246473246522462625839),(181,1139534415615557826),(182,810744151738220686),(185,15235178610),(189,98968060182643),(190,313095504809186272934324138565507451306119),(191,76171219020309745208991900),(192,72846488503903778604712080),(193,8892267506061763010702),(194,6510280784),(195,6510313560),(196,66527433523256),(198,16980435131),(199,1035941726299480203),(200,69823804943408592342737031),(201,9335137998014409965762),(202,131957100691578),(204,1035930730445004973),(206,129206173704365),(207,1134993975368638494),(208,132506990534801),(209,1085491220020134095),(212,9596821530),(213,1085496717980688557),(216,123698749366295),(217,1892466),(218,1085496716705767610),(219,70730646913613845308473515),(220,1053937981860438154),(223,1139540460714762354),(224,98968060395688),(226,1053965470590156896),(227,4464630012234143309846),(229,554660311501097625746096128143),(233,563017030879117372),(235,6510313552),(236,15436791923),(237,1085470876437438617),(239,14831853656),(241,138554908246131),(243,8855446047469224198241),(245,47830836396057),(249,16107430000),(250,15436898419),(251,4612231017210728374301),(252,7181393999),(262,544999332425162777),(264,131957100494970),(266,47830836387854),(268,4464575984431777832985),(270,129207784038539),(271,76171182131329593450250374),(273,53332488708184),(274,1085484072456282306),(275,579418203894988751729802330138),(276,842269347921617011),(277,121510196109427),(278,9003029042994028437618),(279,131956831797370),(282,9297807598024261525520),(283,7382851643),(284,9297969755651815940211),(285,117651435413530),(286,1139540460714754163),(287,914284056777547805),(288,837732206746263575),(289,98967590625448),(290,544983387358937113),(291,67078330392679),(292,102265050619926),(293,25840603840529),(295,1080950779638833182),(296,8389533803),(298,15704416366),(299,53332421574685),(300,7896044219950267056183),(304,132506722099345),(305,102265050619918),(306,8188207151),(307,549471593488007194),(308,139104395567219),(311,8188157999),(318,702630269064978460),(319,1139537162649354351),(321,837756399827927070),(324,8389484647),(327,102265050619931),(329,8188158055),(330,1139543212648005807),(332,8892380109248801398926),(333,581891969423525057926897156174),(334,103915862507635),(335,11677941867),(336,128658296487983),(337,50031738740750),(338,8188207211),(339,1139543211977056371),(340,8855491084562257862679),(341,1053928082295873564),(343,138554170097774),(345,1035941174597074974),(346,1035941176476123194),(347,126457662562351),(357,8892389113150259781839),(358,846779546363838579),(360,8670983143871089336523),(361,9003065067944904376434),(362,132503232192683),(363,6899893026069574566044),(364,1135030261869453400),(368,12027736546106405347334),(372,8670811975195317854323),(373,1085491219147604110),(376,1139537164663234671),(377,132506252238926),(378,66526963794007),(379,8486466158589753508040),(380,1053956125546889354),(383,842266599142604915),(385,67707741789493153193451545),(386,936862535235526815),(389,15704481907),(390,98967590600871),(391,1135030263882825824),(392,626470506330017337229587062898),(395,72846451646454874437771458),(398,4612231017210057252889),(400,132506654998697),(401,121509860958346),(402,128656552321162),(405,113813212414094),(406,1135033558256541743),(407,68725987041360),(408,132506587996365),(409,7489941093911238008861),(410,102816485294194),(411,1035951073959657552),(417,581890458266250536891381235826),(418,67704458102404400716111897),(419,1008923974476505180),(429,9335137998015416565948),(437,76171219020333936612565192),(438,8634112168221564289183),(439,103916399616168),(442,9298217485518434066574),(443,1139543212648005808),(444,72846082657524706488975554),(452,1139543212648169648),(456,8892272009660182266008),(460,563016480385064989),(471,48384350765078),(472,48384350666774),(473,47834259308566),(475,4612231017210325721117),(495,123159866687640),(497,98967590600758),(503,4501419935184130924573),(517,117658348617751),(520,138553499295900),(522,138553297805468),(526,8892384605152250298575),(529,9334966834837874622622),(530,436899197137412125),(538,62128917250065),(542,8486515703133926711498),(546,4612203964823819771933),(550,1859799),(555,50031738740758),(563,76171219020333936612573384),(564,4464630027627574779929),(584,932332544376094855),(585,128108541313192),(586,131957033337000),(617,9298240006267967209642),(645,968387730009702535),(656,4464630029828476837910),(662,623994626214584608231733461167),(674,15704932475),(676,544999333096521784),(681,138551552852091),(709,128653464657950),(713,131957100494959),(716,4612235521360850067548),(721,1139543212648317098),(722,4501442453182267760666),(723,1008910232930467870),(724,1040445325121503367),(730,9298167872246662971421),(736,711649014735487006),(737,1035908187906162790),(740,68725987016733),(741,1080944184179867760),(743,124807925784691),(745,138548934877277),(747,1053922586415644778),(748,15705358563),(777,4178656755611262944001057986052230),(788,1139513522478481561),(795,8486511163792654278743),(805,47832447049754),(806,8633760840166997958711),(824,1134960438317334557),(828,414381198463688735),(829,963857739552661584),(831,15033688118),(841,36573806509518714615291935),(843,1134993974898729014),(844,8634008563437687357575),(847,1135006073687965820),(856,16912441398),(858,15704481846),(859,128656685785142),(868,1053969871657287846),(881,1008923976758140986),(899,14027415695),(916,1062978719843836079),(926,72846414644858892733243558),(955,4243188036150669828125),(959,128658297176175),(974,131956832059503),(977,131956831797359),(980,1035951069798907993),(983,8264979067335235330075),(985,1035930175721955355),(986,8855473062466563088465),(990,119311374639250),(992,1058448728514674830),(993,1302582),(999,15704998011),(1000,131957100691567),(1008,517946396499173398),(1011,72539792432471194164977686),(1012,1085494515534741673),(1016,86871888846983),(1018,1139543212648366288),(1020,1139543212648317130),(1021,132505983885488),(1022,1139513522008596634),(1025,436866208030179342),(1028,16912957563),(1032,837749804301860922),(1040,1139544862318485724),(1043,123159664336950),(1044,9335137998013403193519),(1047,932341891634380959),(1048,563016481593065532),(1049,9335137998014946844841),(1050,544965794837291033),(1052,139100771729562),(1057,8670843516337842946223),(1059,932341340804694166),(1060,132503769120943),(1064,252231819058208790),(1066,544983388365709337),(1075,1080992564033478686),(1076,1035941174596984862),(1077,1053955573106466846),(1082,126453568815128),(1086,40047740033817425005720157930313351337),(1097,138553498763357),(1099,37783396492999086157029405),(1102,1040445877024571527),(1105,517946946456313882),(1113,118761685803158),(1114,126449877377063),(1118,124806650757288),(1119,968387732895285383),(1121,76171219020333934464827560),(1123,1135037413930401964),(1124,7651246166),(1125,102816753819802),(1129,932336942758183047),(1132,1139540460647653546),(1143,114363102060679),(1144,5829734140473397100574),(1150,139100771664026),(1151,9298244482926741102748),(1155,463901001410535438),(1159,129207784136843),(1160,139100771729578),(1163,43433863667734),(1166,96218677321870),(1170,1085497268005109960),(1184,1085491219147604166),(1193,127005338452137),(1195,131953878589552),(1200,32437673607190),(1202,132503299317935),(1206,134702725243050),(1207,436896997308817433),(1208,32437673631766),(1210,1058448728716075162),(1215,409875398537764893),(1216,130307229155533),(1220,563016480385097753),(1221,102258205515803),(1225,1053956675907190982),(1229,711654513434615946),(1231,1058449279075868826),(1232,563016480385073181),(1233,1058448728514699406),(1236,53332287078425),(1243,1040418383730794526),(1244,1035924132972314758),(1257,102816485294234),(1269,1085495068646301872),(1276,1085496717980852429),(1279,7158129430352400441490),(1280,1139513522210095258),(1281,8634008580482332352650),(1290,4464634536726706446361),(1291,562999986703556637),(1292,1139543212648267957),(1293,132502896558222),(1298,409875398806396959),(1305,129205167038618),(1309,8670987641421523443850),(1312,1139543212648112304),(1315,47832447049742),(1317,123160135016604),(1320,1139543212648169641),(1322,132506990731433),(1332,1040428282691272873),(1334,103366643761299),(1337,101716369547318),(1344,4612231017210728341529),(1347,113812541137055),(1351,16913350779),(1358,1035941169227751463),(1361,9298244509316563935374),(1364,1049465171377447046),(1365,1135033558189334567),(1366,927828394320977935),(1376,1139543212648358057),(1379,128658296397871),(1381,68727329415222),(1387,7158183480145401471146),(1389,837755296557555734),(1391,810742502202261534),(1392,15772180650),(1397,7490224873471770607772),(1398,9298244509318241452204),(1399,1035924683063902376),(1408,842269349196808334),(1413,8264857502583775559738),(1415,702645111263797276),(1416,138554169581622),(1425,1139543212648366256),(1434,138554169581688),(1437,8264843986837359870045),(1438,623994626140594960057253593254),(1442,8892141388779454971934),(1445,15705071739),(1446,138549069307934),(1447,8633913992795529773222),(1449,139100771778736),(1457,1139544862318485692),(1466,1135009371282956318),(1468,963872585039945786),(1469,130305752514731),(1472,131957033410728),(1476,517963990832963606),(1478,123159664853081),(1483,127004197142558),(1484,128104850071694),(1486,579425459516324627911827079302),(1494,927828388281180175),(1502,1134990677303369817),(1507,1035926881885814886),(1515,1135030263882932320),(1516,86867861291024),(1518,76473450479738993033724076),(1521,1139544861244358813),(1523,1085495067438088337),(1536,128656685785135),(1543,8670987641421523443881),(1550,927828394523099279),(1553,932341891634348167),(1556,770182610516664346),(1561,1049465168827113642),(1566,129205704024239),(1567,391856601981902879),(1568,4501523500931586908186),(1573,126457662529583),(1574,8855473106450786746398),(1578,138553498493024),(1581,563016480385097815),(1586,128656685883470),(1587,126457662603375),(1590,1761403),(1591,1080949679992332315),(1596,117653784223767),(1599,56220658967277997423804471),(1600,123157785567328),(1605,102265185591326),(1613,1139513521874501785),(1614,139103456174248),(1615,1053944577990287390),(1617,15704481912),(1618,128658296496230),(1621,1892438),(1631,70727916309038398219673631),(1635,1058459725174530187),(1637,12483256374),(1638,927825092632322126),(1639,102262634700827),(1640,837753100084912186),(1645,72846488427326089177825432),(1651,8855148803294063091727),(1655,1008908581582118970),(1657,1135039612953878697),(1667,4612231017210728382493),(1669,102264246067216),(1672,9298240006267967348906),(1675,1035913683047768091),(1678,8486466127797655748697),(1681,1135035764393869423),(1682,1035951073422860384),(1683,1135033563760001135),(1685,1053968769125048378),(1686,138548666654744),(1687,128658296397914),(1695,126456320450662),(1696,1080990366889271354),(1697,1080990369439408224),(1699,1080987070233444441),(1700,1053965470590263392),(1701,86871888060443),(1704,131956831354991),(1709,837749804301860987),(1711,8634112134683976319087),(1713,8892384612298606108870),(1714,76473450479738993235148974),(1715,1035941176476033082),(1716,1053968767246000158),(1730,7158178969948368552070),(1736,128656685858927),(1737,1135035762783256687),(1744,463901001544753174),(1757,71032730677460326759514268),(1784,121509860958363),(1786,1085497266461343889),(1795,106665178685613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5402882a30e01 0xaf46af81af1022 0x2a1c2e08053057e 0x35600a81530df6) (w 0x18406a80df0149 0x2d2a029c0530b86 0x540298d5b187a 0x86c41a401582a6)) (q (w 0x9340b7814280a7 0x9e40cd82b103d2 0x29610d88a304ce 0x10a06acc7f0de9) (w 0x14fc3b040d7969a 0x151402140eb89ae 0x3fe29f82b681df 0x46e324827d0c85))) (q (q (w 0x6a091c7cf0085 0x241c00d412f82c2 0x81c00d414380a2 0x5c60188a8e829b) (w 0x1d4a0c5c0650035 0x1bba032c78f00ca 0x10ac3c78065088a 0x190409686650da6)) (q (w 0x3840524065826e 0xc2c09686650dde 0x6c09b8641040a 0x95429f87d1158e) (w 0x1940b38c9b0da6 0x2b1c3e8801b040a 0x1960a582550a7e 0x1943a18137197d)))) (q (q (q (w 0x1d4c09686650da6 0x3860b887ce80cb 0x38208ac1150a89 0x5c602180e198da) (w 0x6964bf8a250031 0x620ddc0ab022d 0x19940dec0ab08ae 0x94c3b88691024e)) (q (w 0x19430e878d0da6 0x1d4a0e6c7530c82 0x7343c683cd04ae 0x452032c0650c3a) (w 0x381c00d411584a6 0x69e0d3801a839b 0x6a0e7cb010035 0x43400d41dd9346))) (q (q (w 0x1b920f6c917021b 0x81e09586cb0fc2 0x9a41bb829107c5 0x194408280188413) (w 0x1b0433a86e904b2 0x8c612980be8033 0x2154119c4650489 0x6422b8b970cc6)) (q (w 0x6605980bf0462 0x7aa03ac0750035 0x4fc32786c11a96 0x8c609586e4817f) (w 0x1d3212bc5c90c59 0x13543c642598f5e 0x30213ecd470786 0xa8e13e82a91712))))) (q (q (q (q (w 0x10a15bcd250085 0x7ec0cc42b99a82 0x1b5426b86d08333 0xaae155864283f7) (w 0xaee3ca84d50f1d 0x1b52160ca8f0085 0x1872128c6d304a2 0x14fc37142c58272)) (q (w 0xb261e18caa858f 0xb3e37a82f50dcd 0xb763c684d50f25 0xb7e36882930da5) (w 0x95202cc0590dcd 0x20c2ff42e58fa2 0xb9e09080428107 0x10a17dc0ed1a5d))) (q (q (w 0x20cc18842fd9a56 0xc460a5823a8613 0x12fc3fa83011249 0x2a8c1b582ea8603) (w 0xff401d42eb86e2 0xc662718634862b 0x1bda17bc31305ed 0x70c1bb4313865e)) (q (w 0x70e6b285a317ba 0x3522023c0470035 0x8dc032431b80ca 0x19343c641c5838a) (w 0x102c09b862c846f 0x1b2c1c38b89084a 0x10ac08786c1104e 0x94c103431f8166)))) (q (q (q (w 0x3b41e181370c2a 0x2d44b08ccf051e 0x8c2103c0b3063e 0xc7c05a8207058e) (w 0x1d6a103c42b0166 0x8c63ac86151502 0x81e0d9853f040d 0x1822163c29103b5)) (q (w 0x14fc05980bf028a 0x71c30a40bf8d9a 0x2d44b886390272 0x32ac51287590e9a) (w 0x71e0878207017e 0x2f8a18fc1390491 0xa3c29486f7052e 0x182c0f5820d063a))) (q (q (w 0x14fc05980b5063e 0x2fc0e386f50dce 0x2fe0d9810f040e 0x2920e3c13f051d) (w 0x157418d41eb840a 0x1960328762840f 0xc6e10380bf0329 0xb9e05f80ed05cd)) (q (w 0x29410187b503ad 0x350c09b863f07fa 0x354402984d70c36 0x8fc321420383f6) (w 0x99c0cd8137096e 0x187c0fa81210436 0x80c0fd8d5100a6 0xc6c17381211a86)))))) (q (q (q (q (q (w 0x7ec18880bf0086 0x14e05f82e70086 0x2cc2f7806d0869 0x255c147814b0276) (w 0x964029855f0ab2 0x48618886ca80db 0x14c2ac855f00da 0x1b605f822f00a7)) (q (w 0x40608888b50201 0x97c0808da11a7d 0x2ca080c55f04ba 0x66e05a81118296) (w 0x40407e806d0ab2 0x2fc02987a30036 0x14e0368ccb00da 0x1b602180bf05f5))) (q (q (w 0xb7c0298205014a 0x2d446440a5817e 0x1b402184dd01fa 0x2fc16f80a500ca) (w 0xdcc037818280db 0x194036829e80df 0x29614b829480db 0x3b414781370462)) (q (w 0x25ba080c06d00a6 0x1d6409b86150466 0x52c059828f0f66 0x2fc07680430202) (w 0x3b40f5805281db 0x1b1a076c0ed0622 0x3b44c5406180c2 0xfc27186968203)))) (q (q (q (w 0x7d4368810f0d8e 0x22c2a44203817e 0x30a4577408b9062 0x29cc31688ff04f6) (w 0x22c4d48609026e 0x81436d83fb1596 0x2e62045c6d9017e 0x12fc1048b23018a)) (q (w 0x1b2c101808b040a 0x3b403680a700a6 0x22e05f81f50202 0x102c09b86710c59) (w 0x6a401740c5821e 0x21240628b230522 0x814087840b14e6 0x209c07e80bf014e))) (q (q (w 0x3b4080808b0296 0x1eca045c05300da 0x316021801b09ca 0x139430d81370145) (w 0x2ac10d810f0086 0x14c0fa81c30036 0x3f405f806d0116 0x1b605f808b018a)) (q (w 0x3f404580bf0189 0x1b42036c06d0336 0x1b400d80a382c2 0x964036c0bf0116) (w 0x1b40f586cc8117 0x1d84097808b00a6 0x1b32062c0bf00da 0x314045806d0622))))) (q (q (q (q (w 0x2024052828e80db 0x14e0368053040e 0x482045c14b18f1 0x1b42af855900a6) (w 0x34fc6d08cca80a7 0x974045801b017e 0x22a062c55f0ab2 0x31407e855f0ab2)) (q (w 0x682029c06d00a6 0x14c17e406d897e 0x2fc15c40c5817e 0x4dc13140ed80a6) (w 0x14c36080ab0c16 0xd5c67781d68203 0x4dc08080510306 0x1b9c36080ab0c16))) (q (q (w 0x139400d8d67040a 0x3b405f86ed0086 0x294189410180a6 0x60c1ab86e50492) (w 0x814080811700a2 0x10c2728d670036 0x14c37380bf0dda 0x1a4062c0c501da)) (q (w 0xb3a076c0530482 0x2cc37183af07ce 0x3b403486e50296 0x6c4029c053018a) (w 0x622076c6c1018b 0x5143058b7904a6 0x1bd424386c10296 0x1bc402180690dda)))) (q (q (q (w 0x40602980bf1a82 0x2fc06281fb0085 0x4860e38052818b 0x31608080c512c2) (w 0x14c0cdc1c701f9 0x157c045819a8343 0x14c08080c50ab2 0x31607681a08117)) (q (w 0x9ec4f58c291865 0xbc400d86db040a 0x1b44316804309ca 0x114090813f06f2) (w 0x31405f810f0816 0x22c19c82f3028a 0x27e409080fd00a6 0x3b604580bf03ea))) (q (q (w 0x1ec5bd8aa91281 0x27ac0c18cdb1866 0xdc405f810f040a 0xccc196410180a6) (w 0xbcc0d18193087a 0xbdc33c41218672 0x4841fa82f1082a 0x6c27287510c7e)) (q (w 0x10c0a5813f0202 0x3b40da8145018a 0x22c0298371017e 0x31405f82b4818b) (w 0x3b409c8ada81db 0x18fa080c0530362 0x39c02184e312e2 0x43c0d88101027e))))))) (q (q (q (q (q (q (w 0x3b406280bf00a6 0x1b44062806081cf 0x1a4030c0bf01ce 0x3415681be818b) (w 0x12fc0b383090712 0x22c02983711012 0x32073c0c500c2 0xfc1848c9d037e)) (q (w 0x39c40484bf02ce 0x314030808b00a6 0xafc3fc8552801b 0x22c030800d0586) (w 0x60c0f28c32801b 0x2fc102873d13d6 0x14e0298371001a 0x2b1c030c00d0245))) (q (q (w 0x3405f80530036 0x1dfc03040538116 0x3600680bf00a6 0x1b6a029c2f50cd5) (w 0x3414140618132 0x266185808c8117 0x197205fcc8b0085 0x2b82020c00d0082)) (q (w 0x4c004800f002a 0x4dc09d804e802b 0x2cc1c384250c4e 0x198c00686510a7e) (w 0x199c32d808b09ae 0x7a027c00d0cba 0x1852045c53f0f52 0x7a062c75908d2)))) (q (q (q (w 0x4b426b808b171a 0x79c06f81270262 0x1ea200fc127025a 0x88c31c408b8a7e) (w 0x7e00f804e81cf 0x1d9402c80eb0605 0x13c00f812d0c2e 0x13e5c68184803f)) (q (w 0x10c006812d1915 0x345cb8c4c80b3 0x7c0a5804e81d7 0xd9468540ed80b2) (w 0x3ac09880ed003a 0x7600f804300b2 0x7cc26b87b5066d 0x93c09881b30296))) (q (q (w 0x7600f800d003a 0x91a02cc00d017d 0x1d943b087691902 0x7600f801d0366) (w 0x2b7c1e181df1431 0x7e29f8ac10166 0x189c6a582790629 0x177c00d80a5052a)) (q (w 0xce403684e50cb6 0x161c24b88690cc6 0x740b3866b003e 0x7e02c800d0ca2) (w 0x19ac0cf81071429 0x3400f81370c06 0x189c1db865a80db 0x1944036866b0cda))))) (q (q (q (q (w 0x196a036c00d003e 0x4dc301840b0032 0xe643134019801a 0x52c059866b0032) (w 0x7c336805900da 0x32c0e54019801a 0xe245208b23005e 0x70c14a82050522)) (q (w 0xbe03e802e803f 0x11344108b8d03bd 0x59c00f81f5019a 0x64098812d003a) (w 0x20ba036c16500b3 0x9ec00d8205012e 0x2ef4587821b09ca 0x4b400e8cd10f52))) (q (q (w 0x35204bc587024e 0x29637b86f50a56 0x25c065c5d3030d 0x64093805900da) (w 0x7dc18c863e812f 0x29404b8d2718ce 0x16400c8127025a 0x4b41a3406d80da)) (q (w 0x224c00c806d0296 0x16602c8019024e 0x1892036c07d1435 0x292c1ad4035806a) (w 0x7c64e846f0af2 0x25e0b384bf1582 0x49c096808b0195 0x1ddc062408b88c2)))) (q (q (q (w 0x22c0598b8d01ce 0x174c0d9812d014a 0x4c40938059012e 0x10a00cc01d0032) (w 0x1660068c9f1ad2 0x814417408b8032 0x81403e8182814b 0x32e00c8254818b)) (q (w 0x212413c8d171881 0x24c69582050192 0x19418580cb09ba 0x22c093812d0032) (w 0x452065c01d02ce 0x182c37a80430162 0x29404981c50032 0x32c0a580b3036e))) (q (q (w 0x7400c806502ce 0x124a052c08b025a 0x1f4067817f1546 0x29415740b1840a) (w 0x2c404940cb8032 0x4b409380a50196 0x64032801d0116 0x640708019011a)) (q (w 0x29612280b28117 0x8145a7816f0a7e 0x4dc30180430126 0x19ac045801900ca) (w 0x2c600e8167001a 0x5dc18682c70291 0x21ac1028b4f00de 0x3405880430126)))))) (q (q (q (q (q (w 0x59c045801900ca 0x32401540b1803a 0xc341488849049a 0x8145a7816f02ee) (w 0x4b40d980430126 0x22c00c80650162 0x5c2015c01d02ce 0x172431340b18032)) (q (w 0x180c4c4865a8193 0x19ac16480c9026e 0x22c070802b0cda 0x13a064c00d0032) (w 0x4b4062853f06ae 0x6403280b10126 0x13e045801d0192 0x364c66689a11b21))) (q (q (w 0x2c426f804f0c6a 0xac064812d024e 0x6600c806501c2 0x2c8c640802f025d) (w 0xcc415682910302 0x7d4066882116c6 0x4c40b384bf003e 0x1d84020800d0cba)) (q (w 0x1b9c1db874c803f 0x292015c76b0c76 0x1b40b7802b0296 0x1da418784e50036) (w 0x7c09687610c2e 0xadc006865d024e 0x10200fc01f17ae 0x16d4006865d012e)))) (q (q (q (w 0x18ec00f81b30436 0x19743738131024e 0x66006801d0032 0x199c33184d7017d) (w 0x7600c8133001a 0xd4c0f882050285 0x198c1b883010712 0x32740df401f801a)) (q (w 0xfc0fa830915be 0x12fc0b3800d003e 0x6400e80590266 0x23a00ec0190266) (w 0x24007801304fe 0x139401d4009803a 0x352c1ff827b0096 0x196c09f8bd90c4e))) (q (q (w 0x125c00c842b0672 0x2dd433686630ca2 0x2dd4159800d0012 0x640998009001a) (w 0x19b41448664801f 0x3c099800d0cc6 0x1f82004c0090032 0x180c12986510816)) (q (w 0x51429f800d0cd6 0x340048019172e 0x3e0d7801a8013 0x6a009c07b0035) (w 0x5d400d401d82f2 0xae03b801a803f 0x6a017c1d100fd 0x80400d403b83d2))))) (q (q (q (q (w 0x106102801a807f 0x6a025c1d10371 0x6b400d404f83de 0x1b60e887a280b3) (w 0x6a03bc1fd0035 0x1f400d407b83ca 0x1fe0f0801a80fb 0x5f2045c1ff0035)) (q (w 0x247400d408f83a2 0x25e14c801a8127 0x6a052c9b90035 0x8a400d40b19406) (w 0x316543801a817f 0x6a064ca690035 0x2cf400d40cb95ae 0x33e5a2801a819b))) (q (q (w 0x6a06ac9ff0035 0x1f0400d40e79476 0x3b6423801a81d7 0x6a080c3050035) (w 0x259400d41079732 0x456619801a821f 0x6a090c16d0035 0x267c00d41239b76)) (q (w 0x4e64ba801a825f 0x6a0a1c1db0035 0x1ca400d41658c26 0x5b6421801a82cf) (w 0x6a0b7caef0035 0x20a400d41758a5a 0x5e63f4801a82ef 0x18a0bec5a90035)))) (q (q (q (w 0x303c00d406383a2 0x4d609a801a82ff 0x6a056c0ad0035 0x2dc00d41818536) (w 0x60e1b7801a816f 0x6a0c3c36d0035 0x63c00d41938686 0x5660ac801a831f)) (q (w 0x6a0cdc3750035 0x12400d41a19846 0x15e02b801a8093 0x6a0d6cd850035) (w 0x66400d4025804a 0x6be663801a8333 0x6a001c0030035 0x254c00d4017802e))) (q (q (w 0x29e053801a8363 0x193a00dc06f0035 0x6600c800d0cfe 0x22037c0410075) (w 0x1c42004c0190266 0x2406e41b5802a 0x2ca004c019001a 0x199a006c14b05ea)) (q (w 0x6a00cc66309ae 0x23c4336401b829a 0xd601a876a81bb 0x1c420a6c2650f29) (w 0x94436d40818102 0x6e65ce82f8836f 0x1b2a0dfc1610cc5 0x20c3c3406180c2)))))))) (q (q (q (q (q (q (q (w 0x70e12d80088107 0x716004814b0061 0x220e3c2210011 0xa0400441098212) (w 0x3e00780088397 0x2207cc0f90011 0x3d400441d184da 0x3c6078800881eb)) (q (w 0x2207bc0f70011 0x3cc00441d7850a 0x76e138800881e7 0x220efc2750011) (w 0xa3400441e184e6 0x79e13b800883cb 0x220d3c1a70011 0xa1c004405980b2))) (q (q (w 0x7ae145800883d3 0x220f7c26b0011 0x25b400441f18c52 0x7ee519800883ef) (w 0x22035c06b0011 0x2fc00441fd94da 0x7fe47e8008817f 0x2c2a100cb530011)) (q (w 0x32c00441c38386 0x33606680088197 0x22073c0e70011 0x73c00440eb81d6) (w 0x80e4658008839f 0x22102caeb0011 0x280400442078b4e 0x86e48880088413)))) (q (q (q (w 0x22110c2d70011 0x48c0044229859a 0x4be09780088247 0x2209cc1390011) (w 0x594004422f91b2 0x59e0b3800882cb 0x220b6c16d0011 0x5dc004417582ea)) (q (w 0x7760ee800882ef 0x220e6c1cd0011 0xbfc004423185d2 0x6ae0d580088467) (w 0x2211fc4230011 0x214004417f82fe 0x6060c08008810b 0x22120c3350011))) (q (q (w 0x60c00442479072 0x62e0c580088307 0x220c9c1930011 0x564004418f831e) (w 0x66e0cd800882b3 0x22018c0310011 0x15c004424993a6 0x6b60d6800880af)) (q (w 0x220ccc1990011 0x2440044017802e 0x6360c680088123 0x22039c0730011) (w 0x434004407580ea 0x93e3fe8008821b 0x482004c1ed0011 0x4860e780938126))))) (q (q (q (q (w 0x33e04981a9019d 0x20e3b580830e6d 0x6820e7c00f03fd 0xb920d0c0130d32) (w 0x5640ca41cf839e 0x73e03481f5039e 0x3c0f6c0e10329 0x7ac00f830c84a3)) (q (w 0x77c0f38155026a 0x63c128806b0492 0x44e089801f839e 0x31b465286930165) (w 0x1ad42c58ca318ca 0x44e007801f0226 0x1c9c3b181f90e99 0x44e00f800f0226))) (q (q (w 0x10c070817302fd 0x8840f3801f0f3a 0x77c0f5824903ca 0xb0200fc1cf0226) (w 0x482089c00f0fa2 0x9240f381550026 0x63c089806b80d6 0x562089c01f039e)) (q (w 0x10c547812182e6 0x79c089879d003e 0x3ba00fc1cf04a2 0x3c089c1d10fa2) (w 0x8fc11441cf803e 0x7d40ac84b703d2 0x8fe0e7819503f3 0x1dc0b68119040d)))) (q (q (q (w 0x24c26988bd00a2 0x36c12081c5014e 0x65411f81cf003e 0x66c0d48b4c839f) (w 0x1a406d81c501c2 0x39a00fc01f039e 0x43408841cf921e 0x4460d4819a821b)) (q (w 0x1ad42c58c6d0475 0xdc32d41a98086 0x73c05f80e6806f 0x24c3838a50817f) (w 0x12fc0bb822f117a 0x140a049c00f0b46 0x124020819b0e0e 0x24c0fa84b1096e))) (q (q (w 0x200a073c00f0332 0x66c0a5805118f2 0x1ac06d81990126 0x432117c00f031e) (w 0x32086c01f01ce 0x8bc08686db07f6 0x7c0cc809301ce 0x5b2006c00f00ae)) (q (w 0x7c0068041040e 0x43606d8110801b 0x3c0c780e700d6 0x3432e81990126) (w 0x37c409c400d803e 0x5dc0fa81730042 0x8600785a3097e 0x4e2049c1f5017d)))))) (q (q (q (q (q (w 0x5fc043817302ca 0x4540b785030046 0x3c020806f0336 0x7c00680930042) (w 0x1d440de861a801b 0x198c3c2868d0eda 0x52414981050da2 0x194100824d03e2)) (q (w 0x664020804701c2 0x7c00d801f001a 0x66408a8aec8043 0x34bc0c58d228047) (w 0x84547801f0086 0x3404c801f801a 0x7c3bf82c1038a 0x5c0ec400d801a))) (q (q (w 0xac03a401f801a 0x19ea010c0030326 0xd5c0078057002e 0xc03e81810202) (w 0x1ca037c00d0672 0x1f4037819b0ac2 0x15ea037c00d002e 0x22f4263819d0646)) (q (w 0x32740ed810902a2 0x55c01581dd0336 0x3dc06a806f039e 0x3400780030042) (w 0x1043e84003803e 0x7442a281a10086 0x1f40dc802901da 0x63c0c380b1002e)))) (q (q (q (w 0xc046800d0006 0x762001c00301c2 0x362b8843f05a2 0x2b400fc11513d5) (w 0x924383800d02b2 0x4e409784b702ce 0x7d4007809300ea 0x1a40018195001b)) (q (w 0x264c171816a8043 0xae1b882a706f2 0xc00681d90042 0xc0068069011a) (w 0x231c20e898080df 0x1fc06685011552 0xbac6b1801300f6 0xc006802106e2))) (q (q (w 0x5ea037c06f034e 0x232019c29d0066 0xc006806900de 0x8e020802280df) (w 0x34037802103fe 0x424104400d8006 0x1be43e89ea8043 0x1bc3bf800f02e1)) (q (w 0x3c0108243007e 0xc128814b034e 0x1bc0464021801a 0xfe54780031186) (w 0xfc03f82eb0119 0x9440a58021151e 0x34001800f034e 0x5fc10e806a8043))))) (q (q (q (q (w 0x9240f581c102e6 0x48403a81df03ce 0x1be006802103ce 0x7b2035c18f00d5) (w 0x940b8406f80de 0x5bc0a5817302fe 0x1ac0378199015a 0x34010824903ce)) (q (w 0x8600782e4801b 0x9600982ed06a5 0x68c03f87fb08cd 0x358c20e82eb05c6) (w 0x841b881d90056 0xc2c046800f0006 0x266c1dd4021801e 0x294115810b0696))) (q (q (w 0x76401283170596 0x59c0fc83710092 0x63c0fa8003096e 0xc01581d8804b) (w 0x3401282e50046 0x24c04640218042 0x714010c0690042 0x96006810d0047)) (q (w 0x8c012801901ad 0x64020801e8033 0x3200cc003001e 0xfa012c0190226) (w 0x52c0e282eb00fe 0x8400181a7004a 0x1f440d440258032 0xae00c800d01b6)))) (q (q (q (w 0x8b404f87bd0345 0x33c08481f705a6 0xac0cc801f0296 0xc00c85d9004a) (w 0x66010800d01b6 0x51c03b8c1d01a9 0x66c0538241117a 0x73c011800f0006)) (q (w 0x7e00c8021001a 0x6400f877f0351 0xa006c00d01b6 0x3ba001c00d0266) (w 0xa8c021400d8272 0x14fc0598545008e 0xaaa00cc0030272 0x46a00fc24f024a))) (q (q (w 0xaec50b8521058a 0x30426a8387003e 0x3416e88670552 0x4e4001853f0166) (w 0x1252006c019013a 0xd4c2418307020e 0x6b400e82ef0026 0x4e4001814f001a)) (q (w 0x3ba006c0030366 0x79c09c800d0b26 0x58c5c086c8801b 0x741778013113a) (w 0x3c00181ad02f6 0x7e00782548033 0x19413e84d50fcd 0x8dc4284021808e))))))) (q (q (q (q (q (q (w 0x8404e814509aa 0x47c43382a90032 0x85c29f80b3003e 0x8440078003001a) (w 0xc0d9800f0616 0x8cc0e68010801b 0x6600181b10492 0x3600181b3001a)) (q (w 0x90c0c1810f03c1 0x34001818d19e6 0xd4a006c00f034e 0xbbc0098483012e) (w 0x341c3664013803a 0x7e36c86db0c5a 0x62010c47506a5 0x3600181b3001a))) (q (q (w 0xbd200cc18d0005 0x219c01b40239126 0x9432581b6804b 0xc29f80b30032) (w 0xae00680db001e 0x1b3401bc3870b49 0x2cc32586cb0c5a 0x19c044802c807f)) (q (w 0xb61538371064a 0x196c31380370cb9 0x16406d802d007e 0x90c0e8854503de) (w 0x14fc05981a7016e 0x53c00981ad01e6 0x34001802b001e 0x52423a8026805b)))) (q (q (q (w 0x50c1c881750a02 0x3cc01680030082 0x2dc0098243035a 0x7bc0d380030036) (w 0xac007814f001a 0x10c32586b68027 0x36c0e880b30a8a 0x3c00180130a7e)) (q (w 0x14fc0598227001a 0x7442a280db0006 0x6cc009800f001a 0x794114400f8006) (w 0x3cc07a815f043e 0x4d42e783548027 0x76c0fe8085040a 0x72c008401b8246))) (q (q (w 0x6bc0e480fb0362 0x344423e847b0076 0x5f4009801b0032 0x6e007800d0006) (w 0x324045809b03b9 0x7340e588bc804f 0x3c00d8027039e 0x3aa013c003001a)) (q (w 0x4c013808508fa 0x6c0e7800f0006 0x46406e4013801a 0x6340eb81db042e) (w 0x13c028853f0166 0xc009801d0fe2 0x4e007800d01b6 0x5f42eb82a50b95))))) (q (q (q (q (w 0x6e07980f50616 0x1b4c36d88970d95 0x46c012864b0daa 0x14fc059801b0032) (w 0x3406d800300ae 0xc2c1088013001e 0x60c065400d8026 0xc007800d02f2)) (q (w 0xc0d9800d0082 0x3e1c383ee801b 0x5c00181cd0121 0xe00181b3001a) (w 0x3600180690071 0x12a009c0390005 0xb540bd83770016 0x7fc12381e904d2))) (q (q (w 0x8840cb803c8017 0x4ec5f383731bea 0x17c02a872d0bea 0x2f1c107800300a2) (w 0x4dc08e863e802f 0x6ec30d40198ea2 0x10c27280170032 0x28c0fa81ab0006)) (q (w 0xc0df800d0006 0xa006c0030542 0x1a4006401782c2 0x17d41258002801b) (w 0x186c12981bc8033 0x18fc09f81370ec2 0x1e143a8801901c6 0x584331876d0d1a)))) (q (q (q (w 0x7840e380330426 0x4c00680030396 0x72c10182b0801b 0xc00680a28027) (w 0x21d42fa400d80d2 0xc07e824b0156 0x58400680db0cc6 0x1a400180a30006)) (q (w 0x45a00cc18d001b 0x14fc006401b81a2 0x19b44db8042803b 0x9e00d800c804b) (w 0x139c00680190049 0x9600180270cae 0x6402f80710e6d 0x1842015c003004a))) (q (q (w 0x14fc05982450282 0x17c39a802b03aa 0xc0128aad001a 0x195c4db80bc804b) (w 0x3400180250cda 0x53400140258032 0xb841d9402b80d2 0x171c1fd82230782)) (q (w 0x3a409e80010eca 0xc02e805b18de 0x1d541c380b50d2a 0x14fc05980b501fa) (w 0xc06f84db19ce 0x6c015833908c2 0x60068019004a 0x1d6c063812b0ed5)))))) (q (q (q (q (q (w 0xdcc01082608037 0x6c62d85f08043 0x176a00dc5fd0bde 0x8d400d820d028a) (w 0x14402a80210bfa 0x14fc05980b5004e 0x9400c800d0006 0x9bc03240018002)) (q (w 0x197462d866a8037 0x7432c80190cda 0x180a010c0010cb6 0x67c335820d028a) (w 0x6400e86590042 0x153405e40018002 0x400186c70db6 0x99436a401d8032))) (q (q (w 0x6436d854d0006 0x316c36c40218002 0x2cc36d86cd0d96 0xfd400740258a7e) (w 0x4fc0d1862d0d96 0x2cc36d854d004a 0x7401081290a7e 0x3400c80010c9e)) (q (w 0x3662580708003 0x20a007c1530465 0x8c4007400d801a 0x2e340b4400f8002) (w 0xa00cc18d0166 0x64006401d81fe 0x4c4096801d0062 0xe2006c0010006)))) (q (q (q (w 0x91c0e380690016 0x2e430d400b831a 0x1d843c387850f52 0x37c00cc4e50f86) (w 0xc007800b0a7e 0x4006850b025a 0x76185801a8017 0x1662005c0030016)) (q (w 0x12c411c869f0972 0x57459d81570436 0x5540a9815b02be 0x3dc07880f90386) (w 0x8f2010c00100d2 0x960f4821b0956 0x5ec01280190085 0x22fc1a9808f02c6))) (q (q (w 0x30c1768131025a 0xc01080790a7e 0x2c03480f7001a 0x2e001801d0002) (w 0x78c19083a90449 0x71c05080950382 0x12e40e980348033 0x72c00f801114aa)) (q (w 0x7cc00c81e104f2 0xc1ef80df09b6 0x104403481fb0166 0xc4093800d1126) (w 0x46000812d0016 0x1d443b086370445 0x4400cc0df09ca 0xc0078893025a))))) (q (q (q (q (w 0x49c00580b30062 0x4c121400f8002 0x644183838114aa 0x234c0fd81310906) (w 0x12ac256832b11de 0x1e4248802906aa 0x8cc05d88930032 0x49c00780050922)) (q (w 0xc400680010006 0xa002c00b0166 0x16002830b0036 0x1cc36683450c2d) (w 0xc444980b3068e 0x2c00280f1025a 0x4cc00040058002 0x160a58001800a))) (q (q (w 0x10a005c0010365 0x8643b0400d9622 0xa007c6170ed2 0x86433540118206) (w 0x13402140138cc6 0x34b455582448033 0x71200dc00301a6 0x30fc308401d8002)) (q (w 0x2eb410a8608803f 0x2a7412287348043 0x86010864e804b 0x2cc00180090049) (w 0x7c00580050816 0x2600280b30006 0xc00480130c05 0x8400280b30016)))) (q (q (q (w 0x2600180050166 0x2cd42a280e501b1 0x300400e800d0022 0x2bc00580030012) (w 0xc00e80091802 0x2c00e801a8013 0x10c006c0050166 0x1d4412981a48023)) (q (w 0x1db434687850ec2 0x2cc00884e50c36 0x460058003000a 0x82c2558241000d) (w 0x27ac27e802f041e 0x2504031835304c2 0xec40c482db090a 0x40a580b30006))) (q (q (w 0x94c021806d06e2 0xc30d87851a3a 0x52c022800d0016 0xa8400480010022) (w 0x340058003002e 0x4001800d0032 0x10c00e86b1000f 0x2c00386d109ca)) (q (w 0xb6400740078006 0xc40598b8d0016 0x1c0938003000a 0x182003c0070266) (w 0x1c36884e50062 0xe00580050006 0x1662a80170ec1 0x12003c1370005))))))))) (q (q (q (w 0x209c12b4005803a 0x40a5801d0db6 0x52c01180b28013 0x7400080d318aa) (w 0x18fa005c003026e 0x2400b875112fe 0x52c05980050016 0x1402980010366)) (q (w 0x40a580b30366 0x4b400e80071126 0x600181450006 0xafc0004003857a) (w 0x1e00a8000800b 0x10c004c0011696 0x1c38884df0017 0x6d2006c0010df6))) (q (q (w 0x24021800109c2 0x4062800c8013 0xd5400640098012 0xd32007c0050006) (w 0xe002800d0006 0x1600486550001 0xa004c051001d 0x2a4459400386ae)) (q (w 0x1c140c28117077a 0xc00480050002 0x1bfc52386c48007 0x400480050006) (w 0x1c04080008007 0xb0006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h80 h91 h95 h96 h109 h123 h124 h128 h136
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2577931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1215,Z2345,Z3918⟩,⟨Z348,(R u96 Z1527 96),(R u123 Z2640 123),Z3996⟩,⟨(R Z669 u109 109),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),(R Z4084 u109 109)⟩,⟨Z970,Z2063,(R u63 Z3234 63),Z4154⟩⟩,⟨⟨(R u65 Z125 65),Z1267,(R u63 Z2396 63),Z3937⟩,⟨(R u65 Z452 65),(R u63 Z1568 63),(R Z2722 u181 181),(R Z4017 u91 91)⟩,⟨(R u80 Z752 80),(R Z1899 u109 109),Z2948,Z4102⟩,⟨Z1038,(R u98 Z2151 98),Z3317,Z1038⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),Z2488,Z3956⟩,⟨Z551,(R u98 (R u65 Z1694 65) 98),Z2782,(R Z4034 u91 91)⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z1983 u167 167),(R (R u123 (R Z3068 u91 91) 123) u124 124),Z4118⟩,⟨(R u18 Z1094 18),Z2228,Z3637,(R u18 Z1094 18)⟩⟩,⟨⟨Z329,(R Z1469 u157 157),Z2594,Z3974⟩,⟨Z621,Z1769,(R u63 Z2821 63),Z4053⟩,⟨(R u82 Z906 82),Z2025,Z3177,Z4135⟩,⟨Z1158,(R Z2273 u124 124),Z3899,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1222 96),Z2371,(R Z3923 u91 91)⟩,⟨(R u80 Z399 80),Z1533,Z2655,Z4003⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1838 98),Z2919,Z4090⟩,⟨(R u82 Z999 82),Z2077,(R u63 Z3239 63),Z4158⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u91 91),(R u63 Z2402 63),Z3942⟩,⟨Z512,(R u63 Z1573 63),Z2733,Z4022⟩,⟨(R u80 Z807 80),(R u34 Z1911 34),Z2965,Z4106⟩,⟨Z1053,Z2166,Z3328,Z1053⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u59 59) u155 155),Z2525,Z3960⟩,⟨(R Z562 u91 91),(R u98 Z1731 98),Z2793,(R Z4039 u91 91)⟩,⟨(R u80 Z825 80),Z1991,(R (R Z3094 u59 59) u188 188),(R Z4122 u124 124)⟩,⟨(R u82 Z1113 82),Z2235,Z3670,(R u82 Z1113 82)⟩⟩,⟨⟨Z333,Z1478,(R (R Z2616 u59 59) u179 179),Z3978⟩,⟨Z631,Z1780,Z2859,Z4057⟩,⟨(R u82 Z912 82),Z2040,(R Z3200 u190 190),(R Z4139 u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2286,Z3905,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,(R Z2378 u109 109),Z3928⟩,⟨(R u1 Z424 1),(R u96 Z1539 96),(R Z2695 u124 124),Z4007⟩,⟨Z735,Z1850,(R (R Z2934 u59 59) u185 185),Z4094⟩,⟨(R u82 Z1009 82),Z2100,(R u63 Z3246 63),Z4162⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1297 18),(R (R Z2458 u16 16) u176 176),Z3947⟩,⟨Z522,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2748 u119 119) u125 125),Z4026⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1942 98),Z2998,Z4110⟩,⟨Z1065,(R (R Z2195 u59 59) u171 171),Z3488,Z1065⟩⟩,⟨⟨Z300,Z1403,(R u34 (R u18 Z2551 18) 34),Z3965⟩,⟨(R (R Z586 u16 16) u140 140),(R u98 Z1737 98),Z2804,(R Z4044 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3127 63),(R Z4127 u109 109)⟩,⟨Z1129,Z2253,Z3823,Z1129⟩⟩,⟨⟨Z340,(R (R Z1495 u95 95) u125 125),Z2623,Z3982⟩,⟨Z647,Z1793,(R Z2883 u184 184),Z4061⟩,⟨Z935,Z2045,Z3223,Z4143⟩,⟨Z1182,(R Z2300 u173 173),Z3909,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1239,(R u63 Z2388 63),Z3933⟩,⟨(R u65 Z446 65),Z1545,Z2703,Z4011⟩,⟨(R (R Z748 u16 16) u143 143),Z1867,(R u123 Z2941 123),Z4098⟩,⟨Z1021,Z2117,(R u63 Z3267 63),Z4166⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1322 82),(R u80 Z2474 80),(R Z3951 u109 109)⟩,⟨Z542,(R u34 (R u1 Z1668 1) 34),Z2753,Z4030⟩,⟨(R u80 Z816 80),Z1958,(R Z3015 u124 124),(R Z4114 u109 109)⟩,⟨Z1072,(R u123 Z2216 123),Z3560,Z1072⟩⟩,⟨⟨Z310,(R (R Z1444 u91 91) u124 124),(R u98 (R u82 Z2577 82) 98),Z3970⟩,⟨Z615,(R u98 (R Z1745 u66 66) 98),(R u63 Z2814 63),(R (R Z4048 u91 91) u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,(R u63 Z3137 63),(R (R Z4131 u109 109) u124 124)⟩,⟨(R Z1153 u151 151),Z2262,Z3868,(R Z1153 u151 151)⟩⟩,⟨⟨Z344,Z1500,Z2630,Z3991⟩,⟨Z658,Z1799,Z2901,Z4079⟩,⟨Z962,Z2054,(R (R Z3227 u125 125) u128 128),Z4148⟩,⟨(R u96 Z1210 96),Z2331,Z3914,(R u96 Z1210 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1216 96),Z2367,Z3919⟩,⟨Z353,(R u96 Z1528 96),(R Z2643 u119 119),(R Z3998 u109 109)⟩,⟨(R Z670 u109 109),(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),Z4085⟩,⟨(R u18 Z983 18),Z2064,(R u63 Z3235 63),Z4155⟩⟩,⟨⟨(R u65 Z126 65),Z1268,(R u63 Z2398 63),(R Z3938 u124 124)⟩,⟨Z455,(R u63 Z1569 63),(R Z2724 u181 181),Z4018⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1900 u109 109),(R u123 Z2952 123),Z4103⟩,⟨Z1039,(R u98 Z2154 98),Z3318,Z1039⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1334 82),Z2499,Z3957⟩,⟨Z556,(R u98 (R u65 Z1695 65) 98),Z2783,(R Z4036 u91 91)⟩,⟨(R u80 Z821 80),(R Z1984 u167 167),Z3087,Z4119⟩,⟨(R u82 Z1103 82),Z2229,Z3639,(R u82 Z1103 82)⟩⟩,⟨⟨Z330,(R Z1470 u157 157),Z2597,Z3975⟩,⟨Z622,Z1777,(R u63 Z2823 63),Z4054⟩,⟨(R u82 Z907 82),Z2028,Z3194,Z4136⟩,⟨Z1161,(R Z2274 u124 124),Z3900,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1223 96),Z2374,Z3924⟩,⟨Z402,Z1535,Z2679,Z4004⟩,⟨(R u80 Z701 80),(R u98 Z1839 98),Z2921,Z4091⟩,⟨(R u82 Z1000 82),Z2083,(R u63 Z3240 63),Z4159⟩⟩,⟨⟨(R u65 Z130 65),(R Z1283 u91 91),Z2435,Z3943⟩,⟨Z518,(R u96 (R u80 Z1644 80) 96),Z2736,Z4023⟩,⟨(R u80 Z808 80),(R u98 Z1932 98),Z2966,Z4107⟩,⟨Z1058,Z2170,Z3412,Z1058⟩⟩,⟨⟨Z262,(R (R Z1367 u59 59) u155 155),Z2537,Z3962⟩,⟨(R Z563 u91 91),(R u98 Z1732 98),Z2794,(R (R Z4040 u91 91) u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1997,(R (R Z3096 u59 59) u188 188),Z4123⟩,⟨(R u82 Z1115 82),Z2240,Z3756,(R u82 Z1115 82)⟩⟩,⟨⟨Z334,Z1481,(R (R Z2619 u59 59) u179 179),(R Z3979 u124 124)⟩,⟨Z633,Z1789,Z2862,Z4058⟩,⟨(R u82 Z914 82),Z2041,(R Z3201 u190 190),Z4140⟩,⟨(R (R Z1179 u95 95) u119 119),Z2294,Z3906,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1228 96),(R Z2379 u109 109),Z3929⟩,⟨(R u65 Z437 65),(R u96 Z1540 96),(R Z2697 u124 124),Z4008⟩,⟨(R (R Z745 u16 16) u143 143),Z1852,(R (R Z2935 u59 59) u185 185),Z4095⟩,⟨(R u82 Z1010 82),Z2106,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R Z4163 u124 124)⟩⟩,⟨⟨(R Z189 u66 66),(R u18 Z1303 18),(R (R Z2459 u16 16) u176 176),Z3948⟩,⟨Z529,Z1659,(R (R Z2750 u119 119) u125 125),Z4027⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z1943 98),Z3010,Z4111⟩,⟨Z1069,(R (R Z2196 u59 59) u171 171),Z3496,Z1069⟩⟩,⟨⟨Z303,Z1404,(R u34 (R u18 Z2557 18) 34),Z3967⟩,⟨(R (R Z587 u16 16) u140 140),(R u98 Z1739 98),Z2805,(R Z4045 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3128 63),(R Z4128 u109 109)⟩,⟨Z1142,Z2254,Z3848,Z1142⟩⟩,⟨⟨Z341,(R (R Z1496 u95 95) u125 125),Z2624,(R Z3984 u91 91)⟩,⟨Z650,Z1794,(R Z2884 u184 184),Z4062⟩,⟨Z937,Z2047,(R (R Z3224 u125 125) u128 128),Z4144⟩,⟨Z1188,(R Z2302 u173 173),Z3911,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1248,(R u63 Z2390 63),Z3934⟩,⟨(R u65 Z447 65),Z1546,Z2704,Z4012⟩,⟨(R (R Z749 u16 16) u143 143),Z1875,(R u123 Z2942 123),(R Z4099 u124 124)⟩,⟨Z1023,(R u34 Z2137 34),(R u63 Z3269 63),(R Z4167 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1323 82),(R u80 Z2476 80),Z3952⟩,⟨Z543,(R u34 (R u1 Z1669 1) 34),Z2755,Z4031⟩,⟨(R u96 (R u80 Z817 80) 96),Z1961,(R u127 (R u123 Z3055 123) 127),Z4115⟩,⟨Z1074,(R Z2218 u111 111),Z3613,Z1074⟩⟩,⟨⟨Z314,Z1447,(R u98 (R u82 Z2583 82) 98),(R Z3971 u109 109)⟩,⟨Z618,Z1746,(R u63 Z2815 63),(R Z4049 u91 91)⟩,⟨(R u82 Z901 82),Z2019,(R u63 Z3138 63),(R Z4132 u109 109)⟩,⟨(R Z1154 u151 151),Z2267,Z3895,(R Z1154 u151 151)⟩⟩,⟨⟨Z345,Z1510,(R u123 Z2634 123),Z3992⟩,⟨(R Z666 u109 109),(R u34 Z1815 34),Z2904,Z4080⟩,⟨(R Z964 u91 91),Z2056,(R Z3228 u125 125),(R Z4150 u124 124)⟩,⟨Z1212,Z2332,Z3915,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1217 96),Z2368,Z3921⟩,⟨(R u80 Z387 80),(R u96 Z1529 96),Z2647,Z3999⟩,⟨Z671,(R u98 Z1836 98),(R Z2911 u128 128),Z4086⟩,⟨(R u82 Z997 82),Z2070,(R u63 Z3236 63),(R Z4156 u124 124)⟩⟩,⟨⟨(R u65 Z127 65),Z1271,(R u63 Z2399 63),Z3939⟩,⟨(R Z484 u2 2),(R u63 Z1571 63),(R Z2726 u181 181),Z4020⟩,⟨(R u80 Z804 80),(R Z1903 u109 109),(R u123 Z2953 123),(R Z4104 u109 109)⟩,⟨Z1046,(R u98 Z2157 98),Z3319,Z1046⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u59 59) u155 155),Z2511,Z3958⟩,⟨(R Z559 u91 91),(R u34 (R Z1729 u2 2) 34),Z2787,(R Z4037 u91 91)⟩,⟨(R u96 (R u80 Z822 80) 96),Z1985,(R (R Z3092 u59 59) u188 188),Z4120⟩,⟨(R u82 Z1107 82),Z2230,Z3642,(R u82 Z1107 82)⟩⟩,⟨⟨Z331,(R Z1471 u157 157),Z2613,Z3976⟩,⟨Z627,Z1778,(R u63 Z2824 63),(R Z4055 u109 109)⟩,⟨(R u82 Z909 82),Z2031,(R Z3198 u190 190),Z4137⟩,⟨Z1167,(R Z2275 u124 124),(R Z3901 u91 91),Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1225 96),Z2375,Z3926⟩,⟨Z406,Z1536,Z2680,Z4005⟩,⟨Z722,(R u98 Z1840 98),Z2922,Z4092⟩,⟨(R u82 Z1007 82),Z2093,(R u63 Z3244 63),(R Z4160 u124 124)⟩⟩,⟨⟨Z139,(R Z1285 u91 91),(R Z2456 u176 176),(R Z3944 u91 91)⟩,⟨Z519,(R u96 (R u80 Z1646 80) 96),Z2745,(R Z4024 u109 109)⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1936 98),Z2990,Z4108⟩,⟨Z1063,(R (R Z2191 u59 59) u171 171),Z3417,Z1063⟩⟩,⟨⟨(R Z296 u66 66),Z1394,Z2538,Z3963⟩,⟨(R Z564 u91 91),(R u98 Z1735 98),Z2800,(R Z4041 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3125 63),(R Z4124 u109 109)⟩,⟨(R u82 Z1120 82),Z2242,Z3774,(R u82 Z1120 82)⟩⟩,⟨⟨Z335,Z1490,(R (R Z2620 u59 59) u179 179),Z3980⟩,⟨Z634,Z1790,(R Z2880 u184 184),Z4059⟩,⟨(R u82 (R Z916 u66 66) 82),Z2042,Z3220,Z4141⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2297 u173 173),Z3907,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1231,(R Z2380 u109 109),(R Z3930 u109 109)⟩,⟨(R u65 Z440 65),(R u96 Z1541 96),(R Z2699 u124 124),Z4009⟩,⟨(R (R Z746 u16 16) u143 143),Z1854,(R (R Z2938 u59 59) u185 185),Z4096⟩,⟨(R u82 Z1011 82),(R Z2112 u109 109),(R u63 Z3265 63),Z4164⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1316 82),(R (R Z2460 u16 16) u176 176),Z3949⟩,⟨Z531,(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z4028⟩,⟨(R u80 Z814 80),(R u98 Z1948 98),(R Z3012 u124 124),(R Z4112 u124 124)⟩,⟨Z1070,(R u123 Z2204 123),Z3525,Z1070⟩⟩,⟨⟨Z308,(R u96 Z1432 96),(R u34 (R u18 Z2560 18) 34),Z3968⟩,⟨(R (R Z588 u16 16) u140 140),(R u98 Z1740 98),(R u63 Z2808 63),(R Z4046 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3135 63),(R Z4129 u109 109)⟩,⟨Z1148,Z2256,Z3854,Z1148⟩⟩,⟨⟨Z342,(R (R Z1497 u95 95) u125 125),(R u123 Z2628 123),Z3985⟩,⟨Z652,Z1795,Z2897,(R Z4063 u124 124)⟩,⟨Z949,Z2051,(R (R Z3225 u125 125) u128 128),Z4146⟩,⟨Z1192,Z2329,Z3912,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1251,(R u63 Z2392 63),Z3935⟩,⟨(R u65 Z449 65),Z1551,Z2706,(R Z4014 u124 124)⟩,⟨(R Z750 u143 143),Z1881,Z2946,(R Z4100 u124 124)⟩,⟨Z1025,(R u98 Z2145 98),(R u63 Z3270 63),Z1025⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),(R u80 Z2479 80),Z3954⟩,⟨Z545,(R u98 (R u65 Z1689 65) 98),Z2776,(R Z4032 u124 124)⟩,⟨(R u80 Z818 80),(R Z1979 u167 167),(R u127 (R u123 Z3056 123) 127),Z4116⟩,⟨Z1075,Z2223,Z3632,Z1075⟩⟩,⟨⟨Z317,Z1466,(R u98 (R u82 Z2586 82) 98),Z3972⟩,⟨Z619,Z1752,(R u63 Z2817 63),Z4051⟩,⟨(R u82 Z902 82),Z2020,(R u63 Z3139 63),Z4133⟩,⟨(R Z1155 u151 151),(R Z2270 u124 124),Z3896,(R Z1155 u151 151)⟩⟩,⟨⟨Z346,Z1519,(R u123 Z2635 123),Z3994⟩,⟨(R Z667 u109 109),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z4081⟩,⟨(R Z965 u91 91),Z2057,(R Z3229 u128 128),Z4152⟩,⟨(R u96 Z1213 96),Z2333,(R Z3916 u124 124),(R u96 Z1213 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1218,Z2369,Z3922⟩,⟨(R u80 Z388 80),(R u96 Z1530 96),Z2652,Z4000⟩,⟨Z677,(R u98 Z1837 98),Z2912,Z4089⟩,⟨(R u82 Z998 82),Z2076,(R u63 Z3238 63),Z4157⟩⟩,⟨⟨(R u65 Z128 65),Z1280,(R u63 Z2401 63),Z3940⟩,⟨Z489,(R u63 Z1572 63),Z2732,Z4021⟩,⟨(R u96 (R u80 Z806 80) 96),(R Z1904 u109 109),(R Z2963 u125 125),Z4105⟩,⟨Z1051,(R u98 Z2160 98),Z3327,Z1051⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u59 59) u155 155),Z2513,(R Z3959 u124 124)⟩,⟨(R Z561 u91 91),(R u98 Z1730 98),Z2788,(R Z4038 u91 91)⟩,⟨(R u96 (R u80 Z823 80) 96),Z1988,(R (R Z3093 u59 59) u188 188),Z4121⟩,⟨(R u82 Z1109 82),Z2233,Z3644,(R u82 Z1109 82)⟩⟩,⟨⟨Z332,(R Z1473 u157 157),(R (R Z2615 u59 59) u179 179),Z3977⟩,⟨Z628,Z1779,(R u63 Z2826 63),Z4056⟩,⟨(R u82 Z910 82),Z2039,(R Z3199 u190 190),Z4138⟩,⟨(R Z1176 u95 95),Z2282,Z3902,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1226 96),(R Z2377 u109 109),Z3927⟩,⟨(R u1 Z414 1),(R u96 Z1538 96),Z2692,Z4006⟩,⟨Z724,(R u98 Z1841 98),(R (R Z2933 u59 59) u185 185),Z4093⟩,⟨(R u82 Z1008 82),Z2094,(R u63 Z3245 63),Z4161⟩⟩,⟨⟨Z146,(R Z1287 u91 91),(R (R Z2457 u16 16) u176 176),Z3945⟩,⟨Z520,(R u96 (R u80 Z1649 80) 96),(R (R Z2747 u119 119) u125 125),Z4025⟩,⟨(R u80 Z810 80),(R u98 Z1937 98),Z2997,Z4109⟩,⟨Z1064,(R (R Z2193 u59 59) u171 171),Z3418,Z1064⟩⟩,⟨⟨(R Z298 u66 66),Z1398,Z2539,(R Z3964 u91 91)⟩,⟨Z565,(R u98 Z1736 98),Z2802,(R Z4043 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2006 u111 111),(R u63 Z3126 63),(R Z4126 u109 109)⟩,⟨(R u82 Z1121 82),Z2250,Z3813,(R u82 Z1121 82)⟩⟩,⟨⟨Z336,(R Z1494 u95 95),(R u123 Z2622 123),Z3981⟩,⟨Z645,Z1791,(R Z2881 u184 184),Z4060⟩,⟨Z917,Z2043,Z3221,Z4142⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2299 u173 173),(R Z3908 u109 109),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R u63 Z2385 63),Z3931⟩,⟨(R u65 Z443 65),(R u96 Z1542 96),Z2700,Z4010⟩,⟨(R (R Z747 u16 16) u143 143),Z1866,(R u123 Z2940 123),Z4097⟩,⟨(R u82 Z1012 82),(R Z2115 u109 109),(R u63 Z3266 63),(R Z4165 u124 124)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1319 82),(R (R Z2461 u16 16) u176 176),Z3950⟩,⟨Z539,(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z4029⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1950 98),(R Z3013 u124 124),Z4113⟩,⟨Z1071,(R u123 Z2206 123),Z3553,Z1071⟩⟩,⟨⟨Z309,(R u96 Z1437 96),(R u34 (R u18 Z2561 18) 34),Z3969⟩,⟨(R (R Z590 u16 16) u140 140),(R u98 Z1742 98),(R u63 Z2811 63),(R Z4047 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,(R u63 Z3136 63),(R Z4130 u109 109)⟩,⟨(R Z1151 u151 151),Z2258,Z3866,(R Z1151 u151 151)⟩⟩,⟨⟨Z343,(R (R Z1499 u95 95) u125 125),(R u123 Z2629 123),Z3986⟩,⟨Z656,Z1796,Z2898,Z4064⟩,⟨Z950,Z2053,(R (R Z3226 u125 125) u128 128),Z4147⟩,⟨Z1201,Z2330,Z3913,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1260,(R u63 Z2394 63),Z3936⟩,⟨(R u65 Z450 65),(R u63 Z1566 63),(R Z2721 u181 181),Z4016⟩,⟨(R u80 Z751 80),Z1894,Z2947,Z4101⟩,⟨Z1027,(R u98 Z2148 98),(R u63 Z3272 63),Z1027⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),(R (R Z2482 u111 111) u128 128),Z3955⟩,⟨Z547,(R u98 (R u65 Z1692 65) 98),Z2781,Z4033⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z1982 u167 167),(R u127 (R u123 Z3061 123) 127),Z4117⟩,⟨(R u18 Z1082 18),Z2224,Z3635,(R u18 Z1082 18)⟩⟩,⟨⟨Z320,Z1467,(R u98 (R u82 Z2587 82) 98),Z3973⟩,⟨Z620,Z1763,(R u63 Z2820 63),Z4052⟩,⟨(R u82 Z903 82),Z2021,(R u63 Z3140 63),Z4134⟩,⟨Z1156,(R Z2272 u124 124),Z3897,Z1156⟩⟩,⟨⟨Z347,Z1520,Z2636,Z3995⟩,⟨(R Z668 u109 109),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z4082⟩,⟨(R Z967 u91 91),Z2059,(R u63 Z3232 63),Z4153⟩,⟨Z1214,Z2339,Z3917,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
