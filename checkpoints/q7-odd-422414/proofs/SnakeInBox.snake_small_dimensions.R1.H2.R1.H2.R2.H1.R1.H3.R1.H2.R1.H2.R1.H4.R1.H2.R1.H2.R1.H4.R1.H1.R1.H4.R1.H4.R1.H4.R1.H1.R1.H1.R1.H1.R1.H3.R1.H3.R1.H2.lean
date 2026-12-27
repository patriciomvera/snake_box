import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369453626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454609) (lf 14832771277) (lf 139104597278908)) (node (node (lf 96217938911371) (lf 16912449637) (lf 96217938911371) (lf 96217938911371)) (lf 1941677) (lf 14564384967) (lf 3293509)) (node (lf 118209782161559) (lf 66524816023607) (lf 123709890928797) (lf 11678122000)) (node (lf 121506572230797) (lf 106115490054304) (lf 15906726061) (lf 15704768542))) (node (node (node (lf 9597689991) (lf 138551351017536) (lf 9597689991) (lf 9597689991)) (lf 1384611) (lf 6510223377) (lf 3457297)) (node (lf 14027071633) (lf 1581229) (lf 123709622509769) (lf 3490139)) (node (lf 119307280507029) (lf 1414163272303001642) (lf 1585320401054597152) (lf 85772107743256)) (node (lf 1288047087694561294) (lf 1745097) (lf 134706483716275) (lf 15033172003))) (node (node (node (lf 900812294652559497) (lf 16912449603) (lf 900812294652559497) (lf 900812294652559497)) (lf 8486322021408760414342) (lf 102158438020455122562727954) (lf 3309861)) (node (lf 1220629) (lf 102816619585683) (lf 121510733439179) (lf 3342697)) (node (lf 32437673615371) (lf 68723839311931) (lf 893029) (lf 136349643374616)) (node (lf 35736342749209) (lf 5973352521) (lf 9298262528114529304756) (lf 1597614))) (node (node (node (lf 112710479093899) (lf 138553095848026) (lf 112710479093899) (lf 112710479093899)) (lf 129205167055019) (lf 14832804051) (lf 3359035)) (node (lf 30238650327059) (lf 16443187381) (lf 68725987057749) (lf 3449251)) (node (lf 102815008776331) (lf 106115557073053) (lf 15638257833) (lf 133051376877596)) (node (lf 88521357631633) (lf 6107521035) (lf 1693419987324829752) (lf 119858981978166)))) (node (node (node (node (lf 1597575) (lf 136351925076026) (lf 1597575) (lf 1597575)) (lf 319523) (lf 663627) (lf 3187075)) (node (node (lf 1187857) (lf 16644882552) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 66526963769431) (lf 3440975)) (node (lf 118208171532423) (lf 66524816023577) (lf 139103053717661) (lf 9664225296)) (node (lf 121508719730837) (lf 680003) (lf 9298226494919463764140) (lf 1425443))) (node (node (node (lf 13355835527) (lf 14631329882) (lf 13355835527) (lf 13355835527)) (lf 1482921) (lf 15101206729) (lf 3424537)) (node (lf 5570224147) (lf 1384593) (lf 119311441666201) (lf 3375457)) (node (lf 7969822190145161576596) (lf 103916399648939) (lf 123709823844560) (lf 100065759117336)) (node (lf 720663361889681550) (lf 1876181) (lf 68727597867123) (lf 1884323))) (node (node (node (lf 2885902347) (lf 14362124374) (lf 2885902347) (lf 2885902347)) (lf 1384615) (lf 133605361377491) (lf 3309863)) (node (lf 99516071190675) (lf 8929043885775664726162) (lf 990912328639266970) (lf 3285391)) (node (lf 50031738707979) (lf 68723839311901) (lf 1941733) (lf 11678220316)) (node (lf 53330676293663) (lf 7047028745) (lf 2039991) (lf 1425509))) (node (node (node (lf 918828892453707914) (lf 15705309280) (lf 918828892453707914) (lf 918828892453707914)) (lf 8633913990596238000266) (lf 16443449557) (lf 3350935)) (node (lf 47830836371463) (lf 1499191) (lf 68725718556701) (lf 3219847)) (node (lf 120409073868939) (lf 7084401006900703232156) (lf 130307900334283) (lf 10940039198)) (node (lf 106113677910169) (lf 981896882577490058) (lf 1121530463204868280) (lf 15436529718)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 614415) (lf 3293443)) (node (node (lf 114908697059469) (lf 16913350780) (lf 114908697059469) (lf 114908697059469)) (lf 1433773) (lf 66526963769429) (lf 3408215)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 9298167940976811278492) (lf 123154966773776)) (node (lf 8117414157133615939724) (lf 1728707) (lf 15839592656) (lf 12482723875))) (node (node (node (lf 13745036271623) (lf 1884227) (lf 13745036271623) (lf 13745036271623)) (lf 1876149) (lf 1008921229187940496) (lf 3408159)) (node (lf 10403094675) (lf 32439284441139) (lf 123709622395033) (lf 3514795)) (node (lf 1269787) (lf 103366643826858) (lf 1013430876934635680) (lf 13087473688)) (node (lf 87971601760398) (lf 4899528711) (lf 112434676557187076642734132) (lf 16643981347))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 12416524425) (lf 8929206032956583854226) (lf 3277107)) (node (lf 117110136316053) (lf 4094107701) (lf 1810525) (lf 3424627)) (node (lf 120407194837147) (lf 139101174472891) (lf 15504007367) (lf 10469531676)) (node (lf 35736342732817) (lf 15638012103) (lf 1892567) (lf 16241770610))) (node (node (node (lf 2080514063) (lf 1884261) (lf 2080514063) (lf 2080514063)) (lf 4094009357) (lf 16443416725) (lf 3473729)) (node (lf 87421443301523) (lf 1396146674501730326) (lf 123709890978005) (lf 3441021)) (node (lf 1286173) (lf 9298023808193998979228) (lf 129758144512170) (lf 105563719991326)) (node (lf 123708011454623) (lf 7315497035) (lf 1711436585663037500) (lf 138550679928886)))) (node (node (node (node (lf 1543626759) (lf 15436611648) (lf 1543626759) (lf 1543626759)) (lf 368675) (lf 6510223437) (lf 3514795)) (node (lf 9731940489) (lf 12953444497) (lf 103972048106303450790821912) (lf 3293529)) (node (lf 84628054252200188107210772) (lf 9150449853405433594024) (lf 53332555735073) (lf 15704653840)) (node (lf 18144022421519) (lf 1646787) (lf 1666395641519816754) (lf 1597603))) (node (node (node (lf 110511187370119) (lf 16241279043) (lf 110511187370119) (lf 110511187370119)) (lf 127005338443943) (lf 63228026216531) (lf 3522847)) (node (lf 12013756563) (lf 92487031301390908245950482) (lf 1558296054712647754) (lf 3178857)) (node (lf 32437539397651) (lf 1548349) (lf 8929260084949279064226) (lf 15369175064)) (node (lf 18144022470673) (lf 1035945575462789314) (lf 139104664330421) (lf 12215238710))) (node (node (node (lf 24740957921293) (lf 15436824666) (lf 24740957921293) (lf 24740957921293)) (lf 129204361732267) (lf 7852433491) (lf 3408183)) (node (lf 47830433718291) (lf 12148170901) (lf 53332555816989) (lf 3252619)) (node (lf 120407060603019) (lf 139100906021037) (lf 66527500509225) (lf 123155772080156)) (node (lf 53328528744465) (lf 15638143177) (lf 2039929) (lf 105565330604086))) (node (node (node (lf 96216999387275) (lf 16241279077) (lf 96216999387275) (lf 96216999387275)) (lf 12684992683) (lf 1540279456911474710) (lf 3178821)) (node (lf 100615985504407) (lf 1515577) (lf 139103053766869) (lf 85771570872336)) (node (lf 86322065875085) (lf 1441187618913452064) (lf 68726792233005) (lf 119857371365406)) (node (lf 123705863938193) (lf 7315496973) (lf 139104664395965) (lf 117660227125306))))) (node (node (node (node (node (lf 1138823) (lf 15436562490) (lf 1138823) (lf 1138823)) (lf 7084274890716363292816) (lf 15906513101) (lf 139104060407996)) (node (node (lf 96217938911367) (lf 16913309820) (lf 96217938911367) (lf 96217938911367)) (lf 12684992653) (lf 972895731106496662) (lf 3342661)) (node (lf 100615985488019) (lf 66524279136281) (lf 139103322218701) (lf 100065222246416)) (node (lf 121508719730843) (lf 1597507) (lf 139104127639725) (lf 133051511095326))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 15101206733) (lf 3522833)) (node (lf 7674566190327676371080) (lf 1417361) (lf 136904298930391) (lf 3539291)) (node (lf 119309428007061) (lf 1414163272303001626) (lf 123709890961617) (lf 86871619387416)) (node (lf 1288046537603203086) (lf 1876169) (lf 16309313747) (lf 15033720928))) (node (node (node (lf 2885787659) (lf 16913031292) (lf 2885787659) (lf 2885787659)) (lf 7046766631) (lf 120410953392339) (lf 3326245)) (node (lf 29139004497941) (lf 133603213631667) (lf 121510733439131) (lf 3244397)) (node (lf 50029859659787) (lf 33539064504349) (lf 958565) (lf 138548666662936)) (node (lf 53328528793625) (lf 7047094345) (lf 2040051) (lf 14362722390))) (node (node (node (lf 95118293082253) (lf 15033213024) (lf 95118293082253) (lf 95118293082253)) (lf 129204361715851) (lf 16443416787) (lf 3391803)) (node (lf 47830836371475) (lf 12685058197) (lf 68725987057741) (lf 3506553)) (node (lf 120407194820747) (lf 139101174472861) (lf 16712016073) (lf 136349911810076)) (node (lf 106113677910173) (lf 129207314784459) (lf 16712016089) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 352291) (lf 663623) (lf 3195139)) (node (node (lf 10035389081661512728588) (lf 16913318012) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 96218744414351) (lf 53332287348761) (lf 3162451)) (node (lf 118209782210711) (lf 66524279021593) (lf 139103053652125) (lf 13087408144)) (node (lf 6936696433977169445004) (lf 811075) (lf 1941737) (lf 1425571))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (lf 1876137) (lf 123709085524113) (lf 3391773)) (node (lf 5570256915) (lf 1581201) (lf 136904298930389) (lf 3408225)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 123709823844512) (lf 102264782405656)) (node (lf 720663361889681550) (lf 1026937276964864194) (lf 66528306159701) (lf 1917091))) (node (node (node (lf 10403029131) (lf 15369683030) (lf 10403029131) (lf 10403029131)) (lf 1515689) (lf 120410953375891) (lf 3244331)) (node (lf 117108257235091) (lf 8929061900174174208146) (lf 120960977617050) (lf 3482023)) (node (lf 87421711769747) (lf 106115557187765) (lf 2007269) (lf 100066027552796)) (node (lf 18143888220177) (lf 99135754527527676485877768) (lf 1990887) (lf 1876142))) (node (node (node (lf 1171471) (lf 133055940280416) (lf 1171471) (lf 1171471)) (lf 8633913991695749628042) (lf 14564368533) (lf 3375425)) (node (lf 47832447049751) (lf 31339772796951) (lf 68725718491165) (lf 3375485)) (node (lf 6862900449933387776138) (lf 9298023808194401697964) (lf 130307900137643) (lf 11678236702)) (node (lf 123705863954585) (lf 1053954476615417994) (lf 2072701) (lf 15704965174)))) (node (node (node (node (lf 1597587) (lf 119859653066816) (lf 1597587) (lf 1597587)) (lf 1400995) (lf 581647) (lf 3326211)) (node (node (lf 9731956873) (lf 136355683172466) (lf 9731956873) (lf 9731956873)) (lf 12953444521) (lf 66526963769417) (lf 3424599)) (node (lf 1253401) (lf 106115288703129) (lf 9298154428528259072156) (lf 9664503824)) (node (lf 8117414155484147122316) (lf 1859779) (lf 1990771) (lf 12483584058))) (node (node (node (lf 22541666230281) (lf 1884355) (lf 22541666230281) (lf 22541666230281)) (lf 1026919682631073954) (lf 1728595) (lf 3440927)) (node (lf 10403111059) (lf 63225878470707) (lf 9150593986187843240136) (lf 3539297)) (node (lf 17044376608779) (lf 103366643826842) (lf 1859683) (lf 117657945423896)) (node (lf 87421510402190) (lf 5839052807) (lf 139104664576213) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 1400875) (lf 1744981) (lf 3309875)) (node (lf 954862087250813074) (lf 93091568025198314593337364) (lf 53332555817045) (lf 3506547)) (node (lf 102814874558611) (lf 103916399665309) (lf 15504007335) (lf 13087506460)) (node (lf 53328528777233) (lf 13490512009) (lf 1892535) (lf 16644423800))) (node (node (node (lf 2080497675) (lf 1884389) (lf 2080497675) (lf 2080497675)) (lf 7315365933) (lf 1761367) (lf 3506497)) (node (lf 100615582834835) (lf 100617327796375) (lf 123709890977997) (lf 3539325)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 129758144315562) (lf 10603749406)) (node (lf 88521223381137) (lf 6241787981) (lf 1711436585662906428) (lf 105565599039546)))) (node (node (node (node (lf 2617434119) (lf 15705047104) (lf 2617434119) (lf 2617434119)) (lf 368681) (lf 5436448785) (lf 3547567)) (node (lf 114908697043081) (lf 1581231) (lf 123709622509781) (lf 3359067)) (node (lf 84628054252200188107210760) (lf 9150449853405433594008) (lf 1585320401323098192) (lf 133050571571216)) (node (lf 17044242358287) (lf 1679555) (lf 1666395641519685682) (lf 14362001443))) (node (node (node (lf 92919001391241) (lf 16241942642) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360903) (lf 63227757748243) (lf 3178789)) (node (lf 14161240211) (lf 102816619602099) (lf 1558296054712647706) (lf 3211625)) (node (lf 32437539397643) (lf 35738222026805) (lf 8929278099347788546210) (lf 15436283928)) (node (lf 35736342749213) (lf 963880284776317062) (lf 9298276040563618513108) (lf 12483674170))) (node (node (node (lf 42333143965709) (lf 15705260122) (lf 42333143965709) (lf 42333143965709)) (lf 102815948431499) (lf 6241853525) (lf 3424567)) (node (lf 30238650343447) (lf 16443154611) (lf 68725718605909) (lf 3375481)) (node (lf 120409073885339) (lf 139100906021021) (lf 1621353596925313064) (lf 15369207836)) (node (lf 53330676293657) (lf 14564270217) (lf 1693419988130267224) (lf 12214362166))) (node (node (node (lf 87420906365063) (lf 16242221170) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 1540279456911376406) (lf 3195205)) (node (lf 118208171548823) (lf 31339772813337) (lf 139103053766861) (lf 86871082516496)) (node (lf 103914386186389) (lf 175926223011872) (lf 1639370194458083372) (lf 123155906297886)) (node (lf 123708011454621) (lf 14027432139) (lf 139104127525053) (lf 119859250413626))))) (node (node (node (node (node (lf 1204359) (lf 15704997946) (lf 1204359) (lf 1204359)) (lf 8265006124671624773776) (lf 14027432077) (lf 1139544861982818492)) (node (node (lf 711647915559436422) (lf 1917158) (lf 711647915559436422) (lf 711647915559436422)) (lf 11745452199) (lf 1777753) (lf 3457353)) (node (lf 118208171532435) (lf 66524816023605) (lf 123709890863261) (lf 102264245534736)) (node (lf 121508719763613) (lf 581699) (lf 16980484301) (lf 136350046027806))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (lf 1482915) (lf 123709085556881) (lf 3195157)) (node (lf 1812127763) (lf 12953395345) (lf 123709622509721) (lf 3244381)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 123709890896033) (lf 10939990040)) (node (lf 88521357615255) (lf 1745101) (lf 16309313715) (lf 1876131))) (node (node (node (lf 2885804043) (lf 119861129461846) (lf 2885804043) (lf 2885804043)) (lf 3825541129) (lf 118211795902611) (lf 3162407)) (node (lf 10182981059645553156114) (lf 133603213598867) (lf 121510733373595) (lf 3309933)) (node (lf 50031738740763) (lf 68723570860061) (lf 1876195) (lf 86871887822876)) (node (lf 35736342749201) (lf 7047159881) (lf 2040039) (lf 14631157850))) (node (node (node (lf 112710479126669) (lf 15369764960) (lf 112710479126669) (lf 112710479126669)) (lf 129205167022219) (lf 14295916693) (lf 3506491)) (node (lf 47832446984211) (lf 16443220149) (lf 53332555702301) (lf 3539321)) (node (lf 120409073901723) (lf 139100905971869) (lf 15638012073) (lf 138548935098396)) (node (lf 123705863954589) (lf 120410282221707) (lf 136905641238745) (lf 12214640694)))) (node (node (node (node (lf 1335435) (lf 12885450816) (lf 1335435) (lf 1335435)) (lf 417827) (lf 663567) (lf 3227907)) (node (node (lf 10035389081661512728584) (lf 16242262130) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 96218677297294) (lf 66526426882121) (lf 3277139)) (node (lf 118209782145159) (lf 101717107974297) (lf 8265136760400524181660) (lf 117657408552976)) (node (lf 8117288054694580748428) (lf 1630403) (lf 1941713) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (lf 1482925) (lf 14027399313) (lf 3490077)) (node (lf 5570453523) (lf 864786797510852752) (lf 123709622493337) (lf 3440993)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 123709823778976) (lf 105563317338136)) (node (lf 87971601793174) (lf 1630279) (lf 68727597867093) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 15436791894) (lf 10403045515) (lf 10403045515)) (lf 1384585) (lf 8043744303020015894674) (lf 3309867)) (node (lf 99516339658901) (lf 1482805) (lf 120960977551514) (lf 3359091)) (node (lf 87421711769739) (lf 106115557187757) (lf 15638257891) (lf 102265050841116)) (node (lf 35736342732825) (lf 14027399367) (lf 1990871) (lf 1884334))) (node (node (node (lf 1140973579) (lf 136354475212896) (lf 1140973579) (lf 1140973579)) (lf 3020251149) (lf 16443482325) (lf 3408193)) (node (lf 47832446984199) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3391869)) (node (lf 8043492070650799079562) (lf 9298023808194401697948) (lf 129207851638955) (lf 100066161770526)) (node (lf 106113677910161) (lf 1679437) (lf 68727329235005) (lf 133053121708086)))) (node (node (node (node (lf 873787397950750854) (lf 123158187999296) (lf 873787397950750854) (lf 873787397950750854)) (lf 1466531) (lf 1504246260973486094) (lf 3350935)) (node (node (lf 114908697059465) (lf 138554706460786) (lf 114908697059465) (lf 114908697059465)) (lf 11745435793) (lf 66526963769369) (lf 3490135)) (node (lf 31338296188951) (lf 106115288604825) (lf 9298167940976408625308) (lf 15369109520)) (node (lf 8117414157133615890572) (lf 630857) (lf 64329148424243) (lf 12885426211))) (node (node (node (lf 40133852274697) (lf 1916995) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 63227757764691) (lf 3473695)) (node (lf 12013723795) (lf 63225610002451) (lf 9150562459341049888920) (lf 3309923)) (node (lf 32437673631771) (lf 103366643761306) (lf 1594329250314862626) (lf 119856968712216)) (node (lf 1318945) (lf 118210990497927) (lf 139104664576181) (lf 16912449571))) (node (node (node (lf 13624369291) (lf 138552827412566) (lf 13624369291) (lf 13624369291)) (lf 1342096881098178570) (lf 5973385299) (lf 3391797)) (node (lf 954862087519248530) (lf 12416622771) (lf 53332555817037) (lf 3539315)) (node (lf 120407060603027) (lf 139100906021045) (lf 1044962122311188646) (lf 117658213859356)) (node (lf 53330676293661) (lf 14564335817) (lf 1761463) (lf 16912859260))) (node (node (node (lf 2080497671) (lf 1917029) (lf 2080497671) (lf 2080497671)) (lf 7315234829) (lf 48934106587159) (lf 3522881)) (node (lf 118207768879251) (lf 12282388647) (lf 139103322218715) (lf 3383707)) (node (lf 103914654638235) (lf 35738222010401) (lf 129207784521898) (lf 13087522846)) (node (lf 106113677893785) (lf 7315628109) (lf 1711436585126035516) (lf 12482797626)))) (node (node (node (node (lf 4764917767) (lf 133053792796736) (lf 4764917767) (lf 4764917767)) (lf 434221) (lf 6510223433) (lf 3383707)) (node (lf 14026940557) (lf 1433745) (lf 136903762043093) (lf 3391835)) (node (lf 84122774184073) (lf 9150449853405433495704) (lf 1585320401323098144) (lf 136349106503696)) (node (lf 1288047087694594070) (lf 1745091) (lf 1666395090623021106) (lf 14362632278))) (node (node (node (lf 110511187435657) (lf 16643981379) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427527) (lf 63228026183699) (lf 3195173)) (node (lf 14161436819) (lf 102816485367955) (lf 1558296054712582170) (lf 3228009)) (node (lf 50031738724379) (lf 35738222026797) (lf 827491) (lf 15704719384)) (node (lf 53328528793629) (lf 1035937878814244998) (lf 9298276040563618513076) (lf 12886327360))) (node (node (node (lf 9887797121271134789642) (lf 133055537627226) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129205167038635) (lf 7852466261) (lf 3506487)) (node (lf 47830836387863) (lf 12685090997) (lf 68725718605901) (lf 3408249)) (node (lf 102815008776339) (lf 106115557138589) (lf 16712016103) (lf 15436316700)) (node (lf 53330676293649) (lf 1663051) (lf 1693419988130267192) (lf 13087719478))) (node (node (node (lf 96216999387271) (lf 16643981413) (lf 96216999387271) (lf 96216999387271)) (lf 1548461) (lf 1540278906820018198) (lf 3227973)) (node (lf 100615582834823) (lf 35737953558569) (lf 139103053766813) (lf 9663963152)) (node (lf 121506572230805) (lf 175926222979104) (lf 16980484331) (lf 15369224222)) (node (lf 123705863905425) (lf 14832738507) (lf 139104597410012) (lf 123157785346106))))) (node (node (node (node (node (lf 1335431) (lf 133053390143546) (lf 1335431) (lf 1335431)) (lf 8265006124671490523280) (lf 15906611405) (lf 3162371)) (node (node (lf 783705509597364358) (lf 16242229362) (lf 783705509597364358) (lf 783705509597364358)) (lf 11745452175) (lf 66526426882133) (lf 3359055)) (node (lf 100615985488007) (lf 66524816023593) (lf 139103322218653) (lf 105562780467216)) (node (lf 121506572181645) (lf 614467) (lf 16980484269) (lf 138549069316126))) (node (node (node (lf 11208351879) (lf 14630469699) (lf 11208351879) (lf 11208351879)) (lf 1417385) (lf 14027432081) (lf 3211543)) (node (lf 3422740499) (lf 1581225) (lf 136903762043081) (lf 3318163)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 123709622460577) (lf 11678187544)) (node (lf 88521357615247) (lf 1876173) (lf 2007157) (lf 1884195))) (node (node (node (lf 5033287691) (lf 123159664394326) (lf 5033287691) (lf 5033287691)) (lf 7046897705) (lf 120410819158163) (lf 3211559)) (node (lf 86321931657363) (lf 8929061901273753084066) (lf 120960977617098) (lf 3342701)) (node (lf 50031738707987) (lf 35738221912093) (lf 1908965) (lf 10940022812)) (node (lf 53328528793617) (lf 5973286921) (lf 2040023) (lf 15033811040))) (node (node (node (lf 918828891648401546) (lf 15436873824) (lf 918828891648401546) (lf 918828891648401546)) (lf 6862972516324592599178) (lf 14832836821) (lf 3522875)) (node (lf 30238650327047) (lf 9002857885867424759956) (lf 68725987057693) (lf 3187075)) (node (lf 120409073868947) (lf 139100905906333) (lf 9150634525732254580904) (lf 10603487262)) (node (lf 88521357598865) (lf 129207314768011) (lf 136905641107641) (lf 15369420854)))) (node (node (node (node (lf 1597579) (lf 13087801408) (lf 1597579) (lf 1597579)) (lf 811043) (lf 614471) (lf 3260675)) (node (node (lf 10035389081661512712200) (lf 16644915320) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 12953444525) (lf 66526426882073) (lf 3359063)) (node (lf 7896026202252887867526) (lf 106115288719513) (lf 9298167940976811344028) (lf 119856431841296)) (node (lf 8117414157133615939732) (lf 1663171) (lf 1908945) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 1876163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876141) (lf 15101206673) (lf 3359007)) (node (lf 10134659219) (lf 1466419) (lf 136904298930377) (lf 3490145)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 123709555343520) (lf 10201096216)) (node (lf 87971601793166) (lf 5839069255) (lf 68727597867061) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 15705227350) (lf 11476787339) (lf 11476787339)) (lf 1908905) (lf 8929188018558074372242) (lf 3326251)) (node (lf 117108525703317) (lf 4094074931) (lf 120410617757850) (lf 3391859)) (node (lf 102815008792731) (lf 106115557187741) (lf 15638257863) (lf 105563585773596)) (node (lf 53328528777241) (lf 14564270279) (lf 1990839) (lf 1917102))) (node (node (node (lf 1140973575) (lf 138553498501216) (lf 1140973575) (lf 1140973575)) (lf 7315234859) (lf 14832803989) (lf 3440961)) (node (lf 84023517546404981246148614) (lf 1396146674501828630) (lf 105181121517887267174711324) (lf 3416479)) (node (lf 8043618171440365453450) (lf 9298023808194401632412) (lf 129758144512202) (lf 102265185058846)) (node (lf 123705863954577) (lf 5436448843) (lf 1711436585663037532) (lf 136351656640566)))) (node (node (node (node (lf 1543577607) (lf 15369502784) (lf 1543577607) (lf 1543577607)) (lf 1859747) (lf 1712209) (lf 3449251)) (node (node (lf 14026940559) (lf 138555109113976) (lf 14026940559) (lf 14026940559)) (lf 1433769) (lf 66526426767385) (lf 3539287)) (node (lf 48929945346057) (lf 136902151184537) (lf 1843297) (lf 15436218384)) (node (lf 1302559) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 12886237248))) (node (node (node (lf 84122371432583) (lf 1917123) (lf 84122371432583) (lf 84122371432583)) (lf 1324080283297005574) (lf 63228026200147) (lf 3490079)) (node (lf 14161207443) (lf 92484965266054652776169490) (lf 1794139) (lf 3342691)) (node (lf 50029859676187) (lf 102816283967642) (lf 133606435250403) (lf 123155503644696)) (node (lf 18144022470681) (lf 127007083520135) (lf 139104933028021) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 123159932829786) (lf 13624500363) (lf 13624500363)) (lf 102816082665643) (lf 6241820755) (lf 3359031)) (node (lf 1237015) (lf 12685058227) (lf 68725987057755) (lf 3342709)) (node (lf 102814874558603) (lf 103916399599773) (lf 1908841) (lf 119857237147676)) (node (lf 35736342700049) (lf 14027399305) (lf 1117025763931635894) (lf 102266795671606))) (node (node (node (lf 87420906365067) (lf 1917157) (lf 87420906365067) (lf 87420906365067)) (lf 1417387) (lf 1540279456911474758) (lf 3547567)) (node (lf 87421443301511) (lf 828762948696850582) (lf 123709890977949) (lf 83572547584016)) (node (lf 121506840682651) (lf 175926223011896) (lf 1941613) (lf 117658348077086)) (node (lf 123705863938201) (lf 6241755149) (lf 139104664527069) (lf 13087752250)))) (node (node (node (node (lf 4765048839) (lf 136352327729216) (lf 4765048839) (lf 4765048839)) (lf 10773348927599370633250) (lf 5436416017) (lf 3178765)) (node (lf 14026940553) (lf 12953428113) (lf 119311441764505) (lf 3440987)) (node (lf 101715094462613) (lf 1531963) (lf 1585320401323032608) (lf 138548129792016)) (node (lf 1288047087694594062) (lf 1679561) (lf 16443662547) (lf 14631067738))) (node (node (node (lf 900812294115631238) (lf 16644595832) (lf 900812294115631238) (lf 900812294115631238)) (lf 6715398561535624495238) (lf 102157552558725185994768402) (lf 3227941)) (node (lf 7748434236364146507923) (lf 133603213615283) (lf 1558295504352788506) (lf 3309929)) (node (lf 32437673615379) (lf 35738222026781) (lf 860261) (lf 133051108442136)) (node (lf 18144022437905) (lf 1646665) (lf 9150688575524852891828) (lf 1425475))) (node (node (node (lf 86321394720907) (lf 136354072559706) (lf 86321394720907) (lf 86321394720907)) (lf 102816082649227) (lf 14564368595) (lf 3522871)) (node (lf 47832447000599) (lf 12416622741) (lf 68725718605853) (lf 3424633)) (node (lf 120407194820755) (lf 139101174472885) (lf 15638257865) (lf 15704752156)) (node (lf 88521357631641) (lf 6107537483) (lf 1693419988130136120) (lf 117659958689846))) (node (node (node (lf 96217938927759) (lf 16644874360) (lf 96217938927759) (lf 96217938927759)) (lf 1417357) (lf 14564384979) (lf 3260741)) (node (lf 118207768879239) (lf 35737953558553) (lf 139103322218709) (lf 10939924496)) (node (lf 103914386186381) (lf 1441187618913452064) (lf 15906726093) (lf 15436333086)) (node (lf 123708011454617) (lf 15906480331) (lf 139104597409980) (lf 12483076154))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ba44cc3d50755 0x226e335862f8dea 0x226c1bd489d833a 0x22860a2819c913f) (w 0xdf433ac61b0ce9 0xdf430c86729147 0x1b8436f48a58c6e 0xeaa454c66f114f)) (q (w 0x1b8435644a98952 0x148436fc6df1157 0x1482457c5df115b 0x18bc35448b18392) (w 0x22d637a86da9167 0xdf2330c6f50cc1 0x22e62ef88b79152 0x226245ac8b50cad))) (q (q (w 0x186437148bb87f6 0x18e630d8638917b 0x15ba45fc2610519 0x67a460c38f0726) (w 0x71438848c3828a 0xb1400a48c58392 0x7bc0d842c5842a 0x232608581b2918f)) (q (w 0xdda465c30105d9 0x198433548cd8682 0x6c2468c321119f 0x13d441048d383e2) (w 0x164246ac813102a 0x117c45d48d78afa 0x1334265852b0a5a 0x1a9436c867c91b3)))) (q (q (q (w 0x15ba276c4ed072e 0x226c0d048db8afa 0x14ba46fc37b11bb 0x1bbc35548e18962) (w 0x3ec0d848e38dda 0x239e07d81ac91cb 0x23a6412879d0029 0x3ec09348eb8102)) (q (w 0x20400a48ed894a 0x1ee43ee878f11df 0x210c47787d491e3 0x1ac435748ef8f6e) (w 0x147c479c6730d5f 0x23de214852e91eb 0x19b230bc6170cb5 0xdec32dc6ed0dde))) (q (q (w 0x5540ac801491f3 0x1a6e37a869a82b3 0x186433248fb8d52 0x198e377866291fb) (w 0x23f435048ff8c62 0x1e4c0ac87fa91fb 0x1e7c00a41598fee 0x54c0ab879f9052)) (q (w 0x1baa0acc15902b6 0x23d41bd49018d36 0x1edc42180149207 0x203c3cb8014920b) (w 0x1e8c41680148f2f 0x1fdc3c980148f47 0x241e0a5814d0f27 0x190c1cb86150d05))))) (q (q (q (q (w 0x140c27f83aa9213 0x243614086029217 0x23b2254c49f0951 0x4c0b548ed83d6) (w 0x1e9400a416b801e 0xe3c1c884c68f4b 0x195e37a8656921f 0x177a45ec8bd0bbd)) (q (w 0x195c33549119152 0x197248ac2f11227 0x152c2fe49178c32 0x1b8434949198a92) (w 0x1a3a48ec6331237 0x247e36d868f8dea 0x52490c6170c65 0x1a52491c7dd0f1e))) (q (q (w 0xc0442948bd917a 0xeaa492c8110fbe 0x12243f7492789f6 0x1aa2494c7e30fbe) (w 0x1bbc376492b8d1e 0x186630c86368ddb 0x1f8c40a830110d9 0xd2c14982328c6f)) (q (w 0x1fe4425879d0f86 0x1e74119492d84fa 0x19e41cb479d9096 0x15242a585fe925f) (w 0x220c3db82329263 0x87c30a86428f6f 0x190e05b84ca8c2b 0x6b2499c081035d)))) (q (q (q (w 0x540ae893581e2 0x1e3e3eb87dd0f1e 0x6ca49bc8f306f5 0x5743cf493982ca) (w 0x6ca49dc16502c2 0x24fe0b0893d8102 0x1a1a4a0c15f0359 0x10a448546878dea)) (q (w 0x2516377869c9287 0x252625d89478d22 0x12ea312c6e90c49 0x250c3f8494b8872) (w 0x3524a1c7dd0fce 0x2bc171846f0312 0xd0419f87648313 0x200c19f875c929b))) (q (q (w 0x1d8419f8806929f 0x1d241a487d492a3 0x1d7c1a4889092a7 0x255e45281a092ab) (w 0x1e2e3c587c10029 0x2c4237817d01a9 0x1d6409b885682fb 0x1dfc09a875c92b3)) (q (w 0x12243e9495b9006 0x137c42b495d8f86 0xc6a4afc75910de 0x1b4218dc31d0452) (w 0x1bd4366431d8dc2 0x1bd60ef81ac8da3 0x8b418c496181f6 0xe442414227844e)))))) (q (q (q (q (q (w 0x196c1bc4963871a 0x259e32d85f292cb 0x221a2c4c5490b11 0x21424b4c5d10b9a) (w 0x25a44b5c84d0b96 0xb5416e833292db 0x25c6467832292df 0x177a4b9c6e70c0d)) (q (w 0x16a43c245ab8b56 0x1b3e37786ce92eb 0x214a4bbc6d10db5 0x215442685a90b8a) (w 0x1b342cc497992da 0x187633582af0c3a 0x214a366c3db007d 0x21324bdc8890ba2))) (q (q (w 0x25ee4bd85c50b8e 0x25f644783011035 0x21424bac9750f0d 0xbda4bfc5c30b8e) (w 0x181c0004981855e 0x190c0d946078c12 0x16a42cd460982be 0x260e0af87a28c87)) (q (w 0x9a6146827704d1 0xa324c2c33906f1 0x9a44c3c2110426 0xbfc180874084d3) (w 0x262e46783249313 0x26363dc83010f79 0x14e230dc61b0ccd 0x1baa333c2170a8a)))) (q (q (q (w 0x1542ba498f8cc2 0x15dc2b8499180a6 0x13c02885749327 0x265e180837c932b) (w 0x18024ccc57d0ae1 0x17f24cdc5a70672 0xc043b8499d8afa 0x17242e387de933f)) (q (w 0x203c180883e9343 0x2696159859c9347 0x269e2e285c30a71 0x26a62e785d30a71) (w 0x6b2493c4f9124d 0x59c26549ab816e 0x180c17285fc935b 0xa0413e8602935f))) (q (q (w 0x92401582409363 0xacc19149b3851a 0x26de231844e936b 0x15524dcc55f0b21) (w 0x15dc2c849bb846a 0x26fe2368602937b 0x27061c78391099d 0x19e4345c6e70d15)) (q (w 0x177a4e1c397087e 0x7c40d649c58b4e 0x27262ab8554938f 0x207a4ddc5571375) (w 0x13cc1d549cb8606 0x273e1a2874e939b 0x159a4e8c4670755 0xeaa2b3c591049e))))) (q (q (q (q (w 0x12841d549d388d2 0x9f41b449d58936 0x27660f2852c93af 0x2732257c4af0755) (w 0x123c2ef49db89e2 0x277e131828c93bb 0x1c9639887250029 0xe5c00089730cf1)) (q (w 0xd441a785128cf3 0x886110801486a3 0x6ba4b9c4290755 0x100429549e180ee) (w 0x2cc46949e38a5e 0xb0c19b49e5835e 0x2426484821e8587 0x279e29683d50a55))) (q (q (w 0x1d524f4c4690bf9 0x14724f5c845027a 0xe942884937926e 0x13d4300450f8a1e) (w 0x674459851c8a23 0x133c1fe84ca93db 0x27c606e819c93df 0x67a4f9c6ef0c61)) (q (w 0xd040e2832311fe 0xcc185811a93eb 0x17342e885388617 0xf7c1f086788a73) (w 0x131c02a83ea87bf 0x24840d043e18996 0xd241bc49f785de 0x27ee488837893f3)))) (q (q (q (w 0x75c3f1842f0e05 0x24ac29049fd83b6 0x7d41c049ff88f6 0x1a764f9869c9403) (w 0x27ce25884ad0755 0x25ca257c4ab095d 0xb9419849738846 0x22cc2904a0385b6)) (q (w 0x28160388421033e 0xa32503c1350339 0x23ec28e4a098492 0x79c0d84a0b8976) (w 0x283e0a881ae941b 0x6a2043c995010d 0x1a52508c07703ce 0x24841774917922e))) (q (q (w 0x1472509c19d1243 0x682349c6931156 0x492455c479123a 0x1074290409f813e) (w 0x285e1b18380942b 0x4aa50cc34f1401 0x1a0c1cb40d181a2 0x286e32d85f48d07)) (q (w 0x14ba34ac6b10d29 0x7ac0874a1d83fa 0x6ba50fc1af0366 0x19dc32f4a21836a) (w 0x288e1a283228cbf 0x67a512c1ff0701 0x672459c51f1166 0xaac3804a2781d6))))))) (q (q (q (q (q (q (w 0x7240e38a298f7a 0x28b648d84789457 0x1c9a33ec67d072d 0x26341818a2f83fe) (w 0x172c3e64a318f72 0x28d60da852e9467 0x28de1f184f3098d 0xe5a51cc1450979)) (q (w 0x7c44f146818d02 0x146c36f85da9477 0x180c2ff84d10b4e 0x1a8635886a0947b) (w 0xbba51fc169099d 0x15c1f44a4181d6 0xde2521c5710ade 0x13fc2fe4a459152))) (q (q (w 0x119c29745b38b66 0xd3c1994a478a5a 0x15742c84a49829e 0x293618489fa9497) (w 0x199a527c071033d 0x85416546678726 0x8fe108823e8597 0x11322ddc54b0b75)) (q (w 0x152c2df444d8722 0x17062a585c08b7f 0xee229dc2170a75 0xe341dd43b9871a) (w 0xb2610a82c88777 0x99a228c39108a1 0xe3c1f442678426 0x113e1c8844e87d3)))) (q (q (q (w 0xef2120c2110481 0x152c2de43bd871a 0xb1e10a82c68b7b 0xfaa135c21304d5) (w 0xe3c45d43eb871e 0x26de1c889b69177 0x26a24d3c217134d 0x85c29c49a9842e)) (q (w 0x95610582548a73 0x16c229fc53f0ab5 0x83415c455b8a86 0xade10682b68573) (w 0x11022bdc5410af5 0xe2421f44418712 0x8de1048236887f 0x277a29ac20f0a69))) (q (q (w 0x261c4d945b18102 0xf7e1c383de930f 0x2308c6110001 0x182c00046138c26) (w 0x183630680008c17 0x87a000c60f0001 0x18f410f460f8c76 0x18f631f821e8c77)) (q (w 0xb4a10fc641043d 0x19ec1cb42d38caa 0xe5e33f83968c7f 0x18aa1e5c6850795) (w 0x1bbc169462b8dde 0x18a6370862885a7 0xf2a310c6cb0c41 0x1ac431643cb8d96))))) (q (q (q (q (w 0x188e33b86228c5b 0x182a320c6e70c89 0x1ba431d460b8dd2 0x18fe374863e8c77) (w 0x1832322c6d90d79 0x1b6431e460d8db2 0x195636c867c8c7b 0xe5a000c6c90001)) (q (w 0x1a9c34c43978d92 0x184635386108cef 0x193a33dc6a70d01 0x19a4309464f8cd2) (w 0x84610880148c27 0x52112c2250029 0x84c00a4217842e 0x85610a80148427))) (q (q (w 0x52111c2230029 0x1ea400a46698ed2 0x19fe3d780148cfb 0x52340c7470029) (w 0x1eac00a46858f66 0x5637f80148d33 0x8ca003c0070465 0x44119400d801a)) (q (w 0x8ce3cc82328023 0x14d629e838b0a69 0x14ea353c82f0f49 0xe4c4d3453b8a8a) (w 0x1af61c989a88d63 0x85a29cc3930a71 0x20bc11942178726 0x19a63ba86688467)))) (q (q (q (w 0x19fa33ec8330cf9 0x1d4c340467f9076 0x1a1641f86848d03 0x5234cc8370d31) (w 0x71c50240158e16 0x1234243867a8d93 0x1b2e3318322890f 0x85236cc13d1445)) (q (w 0xde2370c00d000e 0xe043de46e7867e 0x177c48f84788dd3 0x1ee451880eb0ddf) (w 0x1d1e03881a08dff 0x159a365c6cb0c61 0xa042c447698b0a 0x38c30945898b22))) (q (q (w 0x12f23ccc1a101d2 0x34a3d2c5f51202 0x6340c880af05c6 0x7e429640d3835a) (w 0x17823d4c505084a 0x16442ab837d1152 0x44003878a8f57 0xc4c150878b801a)) (q (w 0x1ebe3e58381062a 0x1c9c3a4813713e1 0x1ece0da81ff03f6 0x269e319848f1459) (w 0x1d241a0815b0f75 0x1daa4d4c9f906f2 0x7340e0874902a2 0x12ea4d9c3091352)))))) (q (q (q (q (q (w 0x123c37f49df9202 0x7c40ff876b0e4e 0x259e4b389f88dff 0x10e437f87bd12a6) (w 0x291c3e18a31036a 0x1d2426885d10ba6 0x16a427887c50a02 0x1bba37fc4ff0faa)) (q (w 0x1c9c24786ef81be 0x1ebe1c087af05f2 0x271c0d78025010d 0x4dc299876b0f9e) (w 0x1b4425d85970262 0xce42f986eb0d36 0x21e21c85a90f5e 0x26344a981d112cd))) (q (q (w 0x1f0c3dc80870f7a 0x10bc38085d10ba6 0x1f143a484d10a4a 0x1f3437f87d50b52) (w 0x13c428084ff0fa6 0x1f443e087cb0756 0x1a7425d40879466 0x1bfe2e287cc8d3b)) (q (w 0x277c2f94087810e 0x12ea3d7c345027a 0x259e2f986d90b2a 0x14cc4efc5770add) (w 0x288e2318600940b 0x137c1a488f90be5 0x28b60e888f98b52 0x10e43d980dd134d)))) (q (q (q (w 0x7fc39381f10ed6 0x1bbe18186ee8f67 0x123c06e81bf1155 0x2946043852a934f) (w 0x1ee4529c5d30f99 0x1f3a52bc6ef14ab 0x29663ea85fd0afa 0x295a52dca570b52)) (q (w 0x10e452d4a5d8b52 0x12b423487c30e4e 0xeac52884850936 0x1f4c04387c10f96) (w 0xf7a528ca330fa2 0x103c23e80e901c6 0x18cc4a2891b097e 0x1c409b819f0c62))) (q (q (w 0x7dc380876b0e92 0x123439381fd03d6 0x6d43c487c9091e 0x12fc207847681c7) (w 0x18c431989451236 0x1d240388137033e 0x7ac0fb87010ed6 0x3a607181b503fa)) (q (w 0x177a52fc0dd08f1 0x19d436d83791336 0x29524cdc6970d1e 0x1f544cd847901be) (w 0x3a4393830914ba 0x10e43d987bd01c6 0x17443e640e3836a 0x15ec33d86c481d3))))) (q (q (q (q (w 0x295607487c29337 0x1f44043845301c6 0x1f043e583ab1466 0x6c2071c7d314a2) (w 0x16542ef4a5180f6 0x1ee45188a6185de 0x1f3430b88a70ba6 0x1c44f889a70c66)) (q (w 0x1c9c3b5848f01ba 0x298e0da81ff03e2 0x26a4529ca531461 0x26a60da862f0cd6) (w 0x2996393848f1499 0x1dac0f281eb12a6 0x17ac2d489a9149e 0xde24a9c131036a))) (q (q (w 0x293c317866b14a6 0x26a62178701036a 0x26a43b581eb14c9 0x180c2fe83390b4e) (w 0x1ef44a987d50afa 0x132c1f0813114c6 0x6d451987d10f82 0x14a421787010a56)) (q (w 0x1c44d34953810e 0x7c4393876b134f 0x123c52d49a983fe 0x23744fc4a538e4e) (w 0x174c3dc8a3101d6 0x26a43de81b50f9a 0x1dac03881f70e92 0x2964217870103d6)))) (q (q (q (w 0x254c219846314a6 0x1f443e087cb0756 0x21c294852b1466 0x38c3e287d314aa) (w 0x254e0df89f091bb 0x1dac15981650f75 0x18e432f895305de 0xc0c06f85df0dca)) (q (w 0x1c043e685d30f72 0x1c024d4c131085e 0x26a4296820114c6 0x24444d942018262) (w 0x16a410087bd0612 0x1f041f0899d0faa 0x1f0c100c7270996 0x126c22f84ad08d2))) (q (q (w 0x38c3e288dd090a 0x21c3e087cb0756 0x21e51987d10fa6 0x1eba071c1eb11c9) (w 0x1bfc04347af89be 0x137c09e8966810f 0x4dc26f84ba91bb 0x2446172860291cb)) (q (w 0x1c9a4b3c423010d 0x7e40fb8701134e 0x26a617285be934f 0x23e43e187b30f79) (w 0x14142b387490ba2 0x1f2c2118529080e 0x21c3e989e3036a 0x14a23d9ca330fa2)))))))) (q (q (q (q (q (q (q (w 0x1ecc3ea850312ce 0x6323d9c7c5010e 0x164247cc1ad0242 0x1a7c45385db0aae) (w 0x1ad426d867a9367 0x103c1d785350972 0x1a3c36884770b2e 0x16442ab85db0db6)) (q (w 0x16a41f6857f1366 0x26a430143ed8872 0xff42b744db8bfa 0x26ce51987d09353) (w 0x24da3c5c7cb0f15 0xaa42184a5383aa 0x146a52ac5610b22 0x246c35584770816))) (q (q (w 0x11da34fc69f128a 0x1024207851b1256 0x1e2a34fc69f0972 0x16e41d2836714aa) (w 0x2966123853e94ab 0x1a7a531c2a70f15 0x17443e1869f8872 0x142c1d54a658f9a)) (q (w 0xd8c3018a678a12 0x6f40e487490f7a 0x2572534c7cb0f82 0x119c4f44a6b81d2) (w 0x29b6151878a93d3 0x27a426d4a6f8552 0x29ce0ed837894e3 0x17bc2f982730af5)))) (q (q (q (w 0x29de361857a94eb 0x26f253cc5d10acd 0x26f62ed85ef0aae 0x28a253dca2b0ed5) (w 0x299253ec1db03b2 0xe5453a4a6594d6 0x185436086c70a7e 0x177c139824705a2)) (q (w 0x229c2f785f30bb6 0x146c35586ad0dda 0x180c1d08a5485a3 0x1f3c2be84db0bfa) (w 0x13643ea87490f9a 0x164c53284d109ae 0xf342c843958a2e 0xe544d943cd87a2))) (q (q (w 0x1c9c06e876a872b 0xf461c08a0103c6 0xe942c88a6f0861 0x176c2ab84db0742) (w 0x180c2fe85a705ca 0xc1c10f4a018fa6 0xdec1be82cd068e 0xaac15487bd0f16)) (q (w 0x11021a3c7890f92 0x110623b847b0152 0x28a60ea81d31451 0x6643b581510355) (w 0xdd61ba86e88333 0x35c0da806b0331 0x1c0415183468333 0x14821a3c4210a32))))) (q (q (q (q (w 0x1a9427783471452 0x1efc3e486550cf6 0x94413e878a868f 0x11ec06b81270252) (w 0x6d453e8727075e 0x132a277c41d0a42 0x1484534876b02a2 0xd1c27283f30e92)) (q (w 0x19d434786af09de 0x118c37286db0dc6 0xb9423484710742 0x180c2fe84db1402) (w 0x145c3e987d50afa 0x1f144ae87c309a2 0x176c52c85de868f 0xdf417582b688e3))) (q (q (w 0xb3c15587bd0682 0xb3e2e987b8856f 0x132c0ad87bb0566 0x1b442cc85970866) (w 0x1ad429a84710db6 0x1f2431f867b0d76 0x1f3426884e58f7e 0x139c3a485a909c6)) (q (w 0x1a962e9898c89df 0xce417c86e987a2 0x1bb445385f10bbe 0x1f0c3e986ab0d5a) (w 0x29ea3ddc57712ba 0x1eec29084cb02a2 0x11dc23d843312ba 0xdd23ddc95d0f86)))) (q (q (q (w 0x177c19c81b505f2 0x1ab436d85f10a42 0x1a4448d868f0dda 0x13bc20e83af0f76) (w 0x25743e184d10aee 0x1d243e987d10b52 0x1f142e5834709ce 0xdd61ca87cd0f9e)) (q (w 0x1b441bd82b70b31 0x1ef437286db0cea 0x194c15585db0a6a 0x1c042ab843b0d6a) (w 0x164423b847b0cf6 0x102c20e84210a32 0x138c3df87c9082e 0x66420a42b78b52))) (q (q (w 0x13943e6419988f6 0x1ba2272c7490b52 0x177c17c87c30672 0x13be3e985a912ba) (w 0xa841e8835d0f15 0x13bc1bd87bd054e 0x19d445385df05f2 0x1f0c29086b30d5a)) (q (w 0xf463e985a912ba 0x1c9c21880cf013d 0x155c17c81150b22 0x1a2445385db0bbe) (w 0xf741f181990756 0x35c1e881b5098e 0xebc23b847b0866 0x1f0415b84e5077e)))))) (q (q (q (q (q (w 0x1f0c26885170f96 0x1f442d484e312ba 0xd1c27387490fa6 0x1f343e787c50b96) (w 0x11c204fc375072a 0x1a9208ac63f0d76 0x15c413b82671492 0x166c2cb82af0a66)) (q (w 0x132c266843307ce 0x1484515876b02a2 0x177c2ab8591082e 0x1b3c35686db0bb6) (w 0x27c348891b0d1e 0x139c2d4874906ea 0x1f4c2e587d1068e 0x1f3c3e6895d09a2))) (q (q (w 0x136a04fc3950f8a 0x13843ea857d0b96 0x1f343e7809f08a6 0xbac167409f89a2) (w 0x2b421f41998b36 0x15ba15bc5990b2e 0x27a175c57f07c6 0x1bb453a409f81d2)) (q (w 0x195408a86c30dba 0x191436143478b52 0x1bb436d8a7508e2 0x10d423b86910d1e) (w 0x102c20e8419068e 0xb462d482d10b52 0x235c380856114d9 0x1abc28d84170842)))) (q (q (q (w 0x280426d85b90dc6 0xb443ea857d133a 0x1efc3e487cd0f9e 0x164c28b87d30f12) (w 0x298a1a3c09f0f86 0x9f449b87bd06be 0x66423c43758672 0x1bc03686128333)) (q (w 0x66402c843b0116 0xb3412386c10c2a 0x169c2df85df08e2 0x229c1ba8a3d0bfe) (w 0x74c311868f0da2 0x1c0435986a90d5a 0x235c20b842d0a36 0x13f41df855f0e92))) (q (q (w 0x1f542be84f9124e 0x1f0416887cd0f9e 0x1e243df87c90f96 0x1f0c1ca87c50fa6) (w 0x26cc1a38593013e 0x165c50285ee80db 0x1b6c36e86d10dda 0x1b6074806c813f)) (q (w 0x17cc0ccc8e30a39 0x1b6535806c848f 0xb22168c33f14a5 0xcdc19a834785ae) (w 0xf541ec88d686eb 0xf461ec8590872b 0x113a21ac1570669 0x28dc21dc4cd0176))))) (q (q (q (q (w 0x10fe1d284f307c6 0x14a424284b10401 0xe843e587c112e6 0x12c452e87268403) (w 0x1f044b98529090a 0x1f1c3e187d30f96 0xfb2229c3a100da 0x1f2421187b3090a)) (q (w 0x21c3e287d30f7e 0x1daa1f6c06d0f8e 0x14b2272c1e5134e 0x10cc22944ef92e6) (w 0x1f0c21f83ec88a7 0x1b43e380870fa2 0x114c10043ed8f9e 0x1f0c03687c70fa6))) (q (q (w 0xb3a100c39f0fa2 0x12c42ef87270606 0x123c51742cf890a 0x28c44fc85df0f7a) (w 0xb3c29781b50ba6 0x1bcc3788675114e 0x157c2c885770bde 0x13dc3a487cd0852)) (q (w 0x1f1c3e1820109a2 0x1f4c3e885a900da 0x1f541f683a10b76 0x12c452d87268403) (w 0x10a43e98529090a 0xb3e21c806d0f8e 0x12142588a570e4d 0xb3c28984e50a5e)))) (q (q (q (w 0x1f0c10087c50872 0xe7c3e987d10b52 0x16ec03687c70852 0x28cc3ea83ed0742) (w 0x4b40c4812e8403 0x126c29541898702 0x10a44b342cf89de 0x157c2c443ed8a52)) (q (w 0x229c4de4453873e 0x3a410044e58dda 0x100c1d284da81d3 0x8064f3852d010e) (w 0x1f3c201c39511ed 0x242c074806d0f8e 0x3a43e587c10402 0x136a100c06d0f8e))) (q (q (w 0xe9407485198b0a 0x21e03687c7010e 0x2ec2b0c3eb0999 0x16261f0844f0016) (w 0x3a41f683950f9d 0x21e043806d0f8e 0x235c521855f0ccd 0x14943e783ed8afa)) (q (w 0x21c485850309ea 0x3a43e587c10402 0x1b6519806d0f8e 0x4b409780af01a9) (w 0x1b637f806c810f 0x3a631e864b04a9 0xd1428f88e30be9 0x12741d5420189ce))))))) (q (q (q (q (q (q (w 0x100444c449d894e 0x15fc2c844a788ce 0x10ee21d84c68c2b 0xdea311c34106f1) (w 0xd54300463f8682 0xcd405c82c88c8b 0xb942e046538662 0x160c1b386028b83)) (q (w 0x1a2601d812c8cab 0x24da352c97311ad 0x25cc30a46c18682 0x1b0e4b285f28c2b) (w 0x17fa371c0db0339 0xd1446e46e98b0e 0x9ee13d82668de3 0x1ab237fc0b50665))) (q (q (w 0x1474272c6ab09ca 0xe544f484b28e03 0x32c05f476b8afa 0x1e262d485f28197) (w 0xbba36fc6df0a39 0x3ac0d045958b2a 0x1ece1fe89d08f17 0x15f41ca89e90755)) (q (w 0x1f0645186b28f77 0x12ce1cf83a50965 0x1b4a3e2c4890a41 0xe9428c47c78d2a) (w 0x8fe124823e8a33 0x11da3e4c43908f1 0x16a44fd47cb8872 0x37421c88aa8f9f)))) (q (q (q (w 0x1f5608181ac8fa7 0x22660eb83091171 0x27da45cc0710fa5 0x16d42ff48dd81b6) (w 0x257605e844e91c7 0x17ba4b2c4e7048d 0x3e40d849678332 0x269e09e84ba931b)) (q (w 0x26ce3a581e10e05 0x1b024dec3e70fd5 0x1f0429046c189ae 0x280612f83348f83) (w 0x24da502c14b1245 0x1fba514c34909ce 0x98419b4a2b8612 0x28c61a285f4945f))) (q (q (w 0x2812519c4210a3d 0x286c31f4a05829a 0x28de13283369437 0x1c0c26c81e10e95) (w 0x4fc0a08612947b 0xd044c5863e9487 0x141428083aa9493 0x29560b284ce94a7)) (q (w 0xcda52bc1bb06f5 0x296e19a8a5985ae 0x1f9c008800d1245 0x16342b887ea94bb) (w 0x135c0ac874a94c7 0x139419c8349066a 0x18fc2d4837b0fae 0x235c35987f10cea))))) (q (q (q (q (w 0x298c21087eb0a42 0xa6c38187d903ba 0x1fa20acc7e3053a 0x16a42cb4a638ba2) (w 0x75c45186f294cb 0x1f6438185ef0612 0x16a414d829d0aee 0x12c43f787290b22)) (q (w 0xe7c3f387dd095e 0x1fa42e587ed0f72 0xf543f588d70fe2 0x10843814a6987b2) (w 0x1214272829d0a36 0x16a453487e30f72 0x1fb41ea88d70fe2 0xf643f487eb0b96))) (q (q (w 0x29a62e287ee89cb 0x1fa2272c7e909ca 0x22b408a4a6b8b8a 0x138c27081dd0842) (w 0x12c444c8728822b 0x1f6438181150fc6 0x1f943ed829b053a 0x13943dc83bf090a)) (q (w 0x1fc453587ef0b52 0x172c3f683d511ae 0x4561ec87e90fd6 0x8fe0138289047d) (w 0x13962d484d70e01 0x1f62380c00714b9 0x297638188ad8556 0x179433389a91339)))) (q (q (q (w 0x235c2be87bb0aba 0x178e2f185908abb 0x1f7c2f2c4d70d3d 0x15fc257849d0fc6) (w 0x1f742ae87f10bc6 0x1fb43f584850fce 0x7640ed8a5c893b 0x1f7c25487290abb)) (q (w 0x1f9c3ee84e50bca 0x103c25c44e5890a 0x178e347869b0f96 0x297621c85ef0dd6) (w 0x79438188b90ed9 0x297426f874b03f2 0x14b439487df036a 0x13943f189f313aa))) (q (q (w 0xeac3f884670b52 0x1f742bb857f0afa 0x1fac08a84850fce 0x27643b644e58fda) (w 0x137c0a187e30e96 0x12e425f84d109ae 0x15bc35a83dd0c22 0x742998535014e)) (q (w 0x1f2c23c85970b36 0x763c687db0872 0x1b4400e8a790fbd 0x176c36d868f0d36) (w 0x1fb43f584850b52 0x1fbc27285910aae 0x7608a87e7093a 0x14644858a790ed5)))))) (q (q (q (q (q (w 0x139400e87f10f76 0x1f9c3ee849d0fde 0xc9200ec7eb022a 0x117c1a084cb0262) (w 0x9841d587d708ce 0x15342b882eb04a6 0x1f9c3ee829b0fb2 0x162c3dc87e9022a)) (q (w 0x16a42ed86e50c36 0x146224ec557090a 0x80a25fc7bb124e 0x18240aa8a4713e6) (w 0x8fc11e892302b2 0x26f42b4856b0aaa 0x119c22f84c70996 0xa6c14e857f0756))) (q (q (w 0x1fa43dc849d0b22 0x12fc3f887ed090a 0x1fac00e87e10bb2 0x1fbc3ee87e7022a) (w 0x15ca00ec7e90b8a 0x172c3f44159850e 0x1ca200ec01d093b 0x27544f987df0fa6)) (q (w 0x12fe24287e70fba 0x172c263847f0875 0x298c3ef447f8fd2 0x15360a286c889cb) (w 0x135c34f85d10fbd 0x1f842b4c5cb0fda 0x1f9c25383a508fe 0x108c3f183fb0fba)))) (q (q (q (w 0x11fe3f48485003a 0x11fc3f885c50a31 0x1f743f384a70b96 0x10c223fc01d0fd2) (w 0x12142b4469f853a 0x11a44ce87f10fd2 0x129c08a847f0756 0x15a63ee87e7003a)) (q (w 0xc243b5c29b0fb1 0x10e404f88b98bbe 0x1fa42e587ed0b52 0x293c3b6409f8f72) (w 0x1f5c31c8131029e 0xce41a086e5031e 0x27f418489fb0bbe 0x16a426f874b0ed6))) (q (q (w 0x1c0c2e587ed013e 0x10bc3f787df0e52 0x12ac4ea89f30a4e 0x1fc43f085690fc6) (w 0x129c242899d098e 0x11ac3dc87e9003a 0x11fc1d5845f08d2 0x27e3ee87e7022a)) (q (w 0x11fc218829d0f71 0x15522b4c01d022a 0xa342b6858f8b1e 0x57c491823d0106) (w 0x18cc45388b893fb 0x16a44fe876d12a6 0x1f7c39487030262 0x27cc21784cb0fde))))) (q (q (q (q (w 0x1fc42b484ab13aa 0x172c4de899d0fda 0x1fa400e84a7090a 0xeac22f84690f72) (w 0x1f743f3811508fe 0x12fc3f64569813e 0x1c0c0df80710b96 0x1fa44f9842f0e52)) (q (w 0x45434f87dd0fce 0x15a43dc87e1003a 0x149c34f44bf88fe 0x14425f876d035e) (w 0x27c2b483e900aa 0x7408a87b908fe 0x1561308334803b 0x27e0af80f10365))) (q (q (w 0x180200ec01d0fd5 0x10e44a4447f85ae 0x119c4e644bf8f96 0x53c364876c8ad3) (w 0x1d2c13083350262 0x18fc19c83490fae 0x1484359867506f6 0x1f64381842103ba)) (q (w 0x26743f8829b053a 0x1f741d5846708d2 0x1fac08a84850fce 0x1204259469f8f72) (w 0x29ac34f801d0a2e 0x1a7e2a8856e8903 0x1db40e281311491 0x6c438187d90996)))) (q (q (q (w 0xa6c1f487d708be 0xfec45d8527085e 0xb4014825304c2 0x15c42c887f10006) (w 0x15442a78a710776 0x4543f385cb0ba2 0x12043f1869f14d6 0x743f587e90f72)) (q (w 0x1f9c3ee869f0f66 0x1fa43f5801d022a 0x1f6444c8702803b 0x1fb42d4829b053a) (w 0x27cc3f885cb0e52 0x1f8c00e857f0afa 0x1ee453587ef0902 0x1f9c3ee87eb0fd2))) (q (q (w 0x7940d7401d890a 0x12e208ac14f0053 0xcc21ddc51d11f6 0x5744914481857e) (w 0xffc1f4452782c2 0x1c022a7c5750ae2 0xc4c1c045518fce 0x1744494469f86ba)) (q (w 0x26843f747018b8a 0x15423d9c4950916 0xcc244cc36106ba 0x19a45cc3350172) (w 0xa0e0c6818f0506 0x22ee18983150aa1 0x16fa47dc137033d 0x132a2cfc59f08c6))))))))) (q (q (q (q (q (q (q (q (w 0xacc2cc4953924e 0x26f616d82c89343 0x273605a80250429 0xdea4bbc9770b2d) (w 0xb5c1b849fd9316 0xdf2536c27d14bb 0x2d410a4915922a 0x2506082894094df)) (q (w 0xa3253ac25f06e9 0x81a53cc2130422 0xbfc48a4a7b8536 0xcfc0e8837a922b) (w 0x260e0b1898294fb 0x9ee2ba827b0add 0x1c9253fc1050359 0x166a540c733020a))) (q (q (w 0xacc1764a838566 0x17062fc85c0950b 0x17e60af80b70365 0x28fc22784610999) (w 0xc005810e950f 0x2a26230844e821f 0xe8427c8a2312a5 0x16a443044f99382)) (q (w 0x2a2e16b82ca9447 0xffe2b883ff0ae9 0x11e2546c3b9005d 0x71c3834a8f81d6) (w 0x6b2548c8150ee2 0x16042b84a93829e 0x2a5607589f68b03 0x21ec00680070cfd)))) (q (q (q (w 0xa4c1478006952f 0x3400387929533 0x59419b47939002 0x2a7604181b09537) (w 0x57c49a4a9f81ee 0x2a8e2448a0a9543 0x1e4a552c04d0109 0x58419a47938022)) (q (w 0x130c2308450954f 0x1c00686688987 0x2aa63be80110efa 0x1c00680110f2d) (w 0x20c3cb4aab902e 0x1b7c2ef4aad8102 0x5740b087968dbf 0x2ac605e84ce955f))) (q (q (w 0xcc2559c6bd0a9d 0x79c5284ab585ba 0x2a8e21c8aa2956f 0x113255cc3590ca5) (w 0x27bc1f5444d88c2 0x26fc2df49ef899e 0xa3412c82688b7f 0x95c13e8334937f)) (q (w 0xb5616a8ab49577 0x1d922dec5bf0b79 0x6c22dfc4d709b2 0x52c53f4ab583d6) (w 0x14b42028194957b 0x57453f4abf8a0a 0x1fc040801494ff 0x20c0d94ac18106))))) (q (q (q (q (w 0x282a562c1091587 0x59419a4ac789ae 0x25bc16483329593 0x1d5c27388609597) (w 0x13c19a45bf8b7e 0x144a027c161035e 0xcca566c52b13c6 0x1f224e6c1af139a)) (q (w 0x190435c46938d26 0x13e02789cc8d73 0x15d24e6c2610a9d 0xac45f4acf84c2) (w 0x3041734ad18362 0x2c4d589ee95a7 0xe7c1d085129357 0x257e2df895e8a27))) (q (q (w 0x2b56212842b0755 0x100448589270a19 0x160256bc46d14ce 0xf40934ad984b2) (w 0xe644b9845295b7 0x24444ce44538742 0x2b5c30149118afa 0x25cc2944ad78bfe)) (q (w 0x2b7e2be85fe95bb 0x132a570c42d0755 0x123c3774ae382b6 0xd401989088ddf) (w 0xdb4116836e95cb 0x2024247872a86db 0x1fbc247872886df 0x1224247873695cf)))) (q (q (q (w 0x1d04245886c95d3 0x12543994aeb95d2 0x58c1084aed908e 0x2bb44294aef82be) (w 0xf942644aeb95d6 0x122c43543e589e6 0xf5c01f4af18e7e 0xe7c4f988f695e7)) (q (w 0x1b8e0db86e295eb 0xccc19a825f14dd 0x1bec0ee877a95ef 0xa842a848c5918a) (w 0xa942a84af9854e 0x13dc46c4afb853e 0x2bfe4ea852e95fb 0xb9a580c0cd025d))) (q (q (w 0x30606082af0b4e 0x240a173c5b90755 0x15a2481c33f03aa 0x3dc49145698942) (w 0xda43014b0381e2 0x14ee1c9853a960b 0x1af2358c5450d61 0x151429c46bd8a8a)) (q (w 0x170623685c08a73 0x22ea261c0bb0985 0x2314548430f861e 0x1a7e0fa869e9177) (w 0x2bb2380c5d30e01 0x3e458148c595d2 0x1b8600886e09523 0xf8255bc0f7156d)))))) (q (q (q (q (q (w 0xea427c4ae9921e 0x28a60ea8a2889f3 0xfb24d5c15f1355 0x243c2c443ed8732) (w 0x15c402b83e88b13 0x8cc3704aed8ade 0x29d60058a748dc3 0x1e4a1f6c39f07d9)) (q (w 0x134426547939002 0x2c1e210871e9607 0x2bb2584c4210df1 0x2c2e2a283a70a92) (w 0x9417b85cf1515 0x52c3ea4a8b800a 0x2c3e0e7874e961b 0x204588c14d035d))) (q (q (w 0x2c5648087889627 0x99a58bc0f90359 0x99e2b8856f00ae 0x1be018806f0119) (w 0x29e250bc1e3142d 0x231a58cc103020e 0xd143c448c780fe 0x2c760088a789637)) (q (w 0xa4c1198a99001a 0x443424a99851e 0x2c7e43f8007001a 0x21ac42b87c9108d) (w 0x21442d488549643 0x239448085f29647 0x161c2de86e89203 0x1ba628289d48b0f)))) (q (q (q (w 0x21fc43d85a91105 0x24142d48a969107 0x1c00680110d0a 0x4410b48839106) (w 0x2c962a28007001a 0x842593c2bb0dc1 0x137c42f4b298022 0x16a43f74b2b8ec6)) (q (w 0x2b9c3ef4b2d8fda 0x59c558833295cf 0x28fe1f38a3e9563 0xcdc19a8357164d) (w 0xd4c15d832e965f 0x2cc603e828c865f 0x1f222dec5bd0bfd 0xeb44e44b33891e))) (q (q (w 0xcbe0ab832e875b 0x2aa24e4c4331605 0x2cd61a6834b054e 0x7fc295824d0311) (w 0x2cde15982ee849b 0x2ce616a824b1649 0x2a0259dc3550665 0x1c92540c4730212)) (q (w 0x1c39c800d0022 0x9144844b3d8e72 0x340038698848b 0x84a484c8770022) (w 0x1d5a59fc011000e 0xa6c0364b41826a 0xc7618e86329687 0x1cca5a0c1451681))))) (q (q (q (q (w 0x1e8a5a2c0eb01b6 0x2d1e0068011000e 0x2d2609e81450e89 0x2d1439480dd0fbd) (w 0x2d3600680149697 0x19f25a3c865168d 0x21cc0068011000e 0x2a5e0088a96969f)) (q (w 0x1b8a5a8c0eb05e1 0x7041bc46e3826a 0x12412a4b5385fe 0x16ea5aac3210646) (w 0x10e4541446988d2 0x193c363857a8b77 0x25401f464f84aa 0x137c480409587ae))) (q (q (w 0x7ac47046c78692 0x195632a884e91c3 0x15ea480c1f1035d 0x138433d457b8d8a) (w 0x2a0e0a688e88d8b 0x2a0c0d74b57953e 0x13e02781ac9507 0x2d6627184e10d05)) (q (w 0x28525adc3e70ae9 0x138c3624a158926 0x2d7603f81148d8b 0x6c5aa821b046d) (w 0x195c59b82b3150a 0x6c11b4b5f8cc2 0x2d8e02f818a96c3 0x26825b2c14b1269)))) (q (q (q (w 0xdda4d0c8511646 0x1fc0d7465b8cb6 0x2da629b884c96cf 0x13a5b5c14d13c1) (w 0x13e1a7814f03c6 0x21325b6c5cb1099 0x29da5b7c9250b8a 0xa443ce463d8c7a)) (q (w 0x19345af4a77852e 0x2d7e02486110c92 0xf8e2bf83e30ae5 0x14bc295850115a9) (w 0x1d545b8c7a913e6 0x7140dd88470e1a 0x209442581b50392 0x2d7a5b9c1c10e66))) (q (q (w 0xc8c19080a50036 0x195c3308b37150a 0x2d7e15983790cd6 0x14fa5bac5c51249) (w 0x233235cc2370d72 0x14cc4c94b778cda 0xc844d085f104a6 0x2ddc33186cf0dda)) (q (w 0xd042f5897b12f2 0x21345ba88510566 0x20443ef884f16da 0x1ccc5b2875492f3) (w 0x1c3447481d703a2 0x6d403f80830102 0x3c40a581a89327 0x2686210870c8353))))))) (q (q (q (q (q (q (w 0x1d524bcc9790ff1 0x75c0e8873316ae 0x6d40d881af0166 0x208c5af49939326) (w 0xa6c4bc4b578f36 0x2d7e03f870c92f3 0x1e725bac0e70c0d 0x213a5bbc36506ce)) (q (w 0x16d42ff8b798afa 0xa5c5bb82910f3a 0x1c325bbc97910aa 0x19ac317829d149e) (w 0x204409a833f06f6 0x1fe43bb8b770eaa 0x16d414b879c96ef 0x2dee30186010502))) (q (q (w 0x213a5bec4d9134d 0x2dfe14b879d1222 0x11642ad4b818522 0x156e32a8b7e88b3) (w 0x17f232acb8110a9 0x25e432a45fd96f2 0xacc5bb88508cab 0x19e25bbc7df0ff2)) (q (w 0x11c1f7c45507de 0x147428f80e101ce 0x22844618a390976 0x199430c86a10d5e) (w 0xefc42381450646 0x13f45338507108a 0x1e6c42588491046 0x11562688777104a)))) (q (q (q (w 0x20424b8c13512e1 0x11543aa897106f6 0xfba22ac7770fbe 0x147c07080e7008a) (w 0xc9c51c84bb0a3a 0x1a6c357819d033e 0x19ac339862f0cc2 0x23f451c43ef828a)) (q (w 0x181c0228047064e 0x6740cf80e101ce 0x10dc24c4327828a 0x251435484bb0a3a) (w 0x214419386310c5e 0x183c10f86770b86 0x208c492830105fa 0x44c3ef879b1092))) (q (q (w 0xdf44088145077e 0x21141df884707de 0x1d5427e8a670a0e 0x115419e833f0676) (w 0x1e6c42588491046 0x1ddc40887df104a 0xfbc1be421f89a2 0x141c42283bf108e)) (q (w 0x212441184fd14ce 0x1344412879b1096 0x1b2c37142fd85fe 0xbf43aa833f026a) (w 0x2ddc32a821f0e66 0x25e442a87df0ff2 0xdda10fc7771022 0x87a17ec6610cd6))))) (q (q (q (q (w 0x87e408877716e6 0xc9e4bc855b10a9 0x6b40d780f111d5 0xcf65ab88508677) (w 0xfbe27784ab0a55 0x11560d48a9f1505 0xcec040814b11d1 0xcee0ef8a9f08aa)) (q (w 0x2b5404e846b0329 0x17f222ac52b0a5a 0x215413e836905ca 0x2d5a172c32712f2) (w 0x1f7c5bd885116de 0xb943aa8811067e 0xc9c3fc897910aa 0x14b42568ad48933))) (q (q (w 0x1c3442384ab8a56 0x12640da899303aa 0x87c40888251096 0xcf224cc3270eaa) (w 0x25e442a82e516f6 0x1ccc0e687df05fe 0xc9c3aa833f0932 0x5ba172c8110ff2)) (q (w 0x6bc05988e1021e 0x13d40f788c70856 0x2154412884b1216 0x87c03f82e512f2) (w 0x158c46b884e864f 0x147428f8aeb082e 0x13441be86730d5e 0x76c425882514ce)))) (q (q (q (w 0xcec3998507108e 0x1f7c19d873305fe 0x2154408821f05ca 0xa744d0421f92f2) (w 0x211c17284d11206 0x20443fc821f0eaa 0x19844da896a8677 0x27ac3868a7d0cd6)) (q (w 0x1f7c19d84f5064e 0xcfc172897910aa 0x20443fc821f0eaa 0x19ac33089b4843f) (w 0xc9e1898a2485cb 0x180210fc29b043d 0x18e4527433b85c2 0x2dd219ec51f0d66))) (q (q (w 0x124c28d40e181c2 0x156e25788f68933 0x14b42978505095d 0x87e10f87c28ac7) (w 0x14d42cc84590b39 0x14b222cc6b70dae 0x181e0f785fd885e 0x14a2307cb4b0eed)) (q (w 0x242c2954655890a 0x1ade1298a488cef 0x1b2e10f85d31099 0xa0613b82810ae5) (w 0x1afa213c42715c1 0x10b44dc46d78d8a 0x15962b283aa8dc7 0x12aa399c4af0a55)))))) (q (q (q (q (q (w 0x25cc2b144ab83fa 0xc34580479b8a02 0x23ae0288280908f 0x25ae3b085a90ec9) (w 0x1d2a4b8c30106f1 0x135c42f49798602 0x1c43c549a1912e 0xde42f685de93d7)) (q (w 0x8c09545ed8db6 0x28e6244888e944b 0x10d22cdc4390b35 0x1084457443584be) (w 0x1e2c209847a9507 0x1acc35486390d1e 0x95e12b806c95c3 0x2d5e1c2838908f9))) (q (q (w 0x289a4cdc5411335 0x17ca490c0eb1242 0x10342904b6f89ae 0x2cc61308b3096e7) (w 0x1c725bac2bb06e1 0x28ce519851d0912 0x2dde3b18b090f89 0x139c44b8b070f89)) (q (w 0x2392519ca3316ee 0x4dc4f64b778872 0x2624515872893db 0x26244e5872c9457) (w 0x2d2c06f87229397 0x3459f4b7988e6 0x16143014b3f8466 0x223a5bdca670756)))) (q (q (q (w 0x13644f64b7f8afa 0x2e0648e878a93db 0x15c254bc87b152d 0x15ca5c1cb25167e) (w 0xd9c4864b8587ce 0x211407587e0921b 0x96e12d8334970f 0x5b20c8c0630321)) (q (w 0x2d320b6c003000a 0x1b825a6c0070022 0xd9c0c84b8985b6 0x3341b2818e8323) (w 0xd9e5218b58831f 0x1a225c5c3570dc1 0x189c07743118622 0x7540ee86f881df))) (q (q (w 0x3ce07986688c4f 0x178224cc41d0931 0x49a344c3010912 0x632233c46708de) (w 0x25e43b14b8d894e 0x15441808b1e92f3 0x1c0088680971f 0x5345084b91801a)) (q (w 0xacc21c859c9423 0x51c0a486109727 0x5260de874e828f 0x93c13bc277167d) (w 0x2e562a48266849f 0x2e5e0e481c30e59 0x2e660e481db0e45 0x2d325cdc4951011))))) (q (q (q (q (w 0x2e6c3954b4d8e2a 0x2e7627387629737 0x148428e84d7160d 0x2e765ce8896973f) (w 0x21544298b230be5 0x2e8e1ae8a969743 0x2282133c57d04cd 0x25725d2c7c9123a)) (q (w 0x13f4571833309f2 0x51443044f982b6 0x108438d495d9016 0x8cc0038b2895c7) (w 0x1d6c5c84b29801a 0x2e9e0b181ae9723 0x57c3ea4ba980ee 0x1bc6378885e9757))) (q (q (w 0x2525d6c14d0359 0x3ec54040958042 0x2de61748b789503 0x6a2229c3a308a5) (w 0x7845b541a983be 0x18561d3861496d7 0x2bd2013c0271515 0xc541264a8b8732)) (q (w 0x161e1168586849b 0x2dc231ec5410c79 0xd6c27c4af583e6 0x27960f889e489f3) (w 0x2a2a30ac39b0c29 0x6f44f64a8b8746 0x41c081821293db 0x11841d285608207)))) (q (q (q (w 0x159a230c9ef089e 0x11b4286839f0802 0x11b611886030bfe 0x12d2286c26f0641) (w 0x1fe22b0c52f148e 0x137c3a64a4786de 0xd2c54b4b718ff6 0x27cc297434d869a)) (q (w 0x13c42798ad5175f 0x12b427744f18956 0x4f442c4bb18a56 0x13d42964bb38eba) (w 0x2ede1608214976b 0x1fe63fc84890ff9 0x2ee6426848f0e75 0x17d42f884e712d5))) (q (q (w 0x2ef603887169777 0x21625dfc4d70a39 0x1c438f4bc189ae 0x4d41914bc38f0e) (w 0x137c58d4bc5868a 0x2c7c2448b469637 0x1fe4404479d8f3a 0x2f1e57781ae8ff3)) (q (w 0x2e665cb8b990ee1 0x2b025e4c1d90e0d 0x1c92556caad03ba 0x2ab40d84bcb83b6) (w 0x28325e6c1b501f2 0x6645b74a0d80fe 0x1364349419989ae 0x2d8e0f98b6296df)))))))) (q (q (q (q (q (q (q (w 0xcd419982c10425 0x3ce07c80f2979f 0x2f460ae814f0d01 0x27845e9cbc90e59) (w 0x4925eac1b5162e 0x6b25ebc0c703e6 0x3ce392866901e6 0x1d3c07c81cf0e59)) (q (w 0x1340da814d0362 0x5260a4877097b3 0x12245edc5d50d95 0x53407c872097bb) (w 0x2d6e1318b5a97bf 0xcda5f0c1f30315 0x1d125f1c2610582 0x5260a481d50392))) (q (q (w 0x1dfa5f2c4fd0995 0x3ca5f3c8190392 0x1b3409240f383b6 0x72433446cd8252) (w 0x2f345e54be98f2e 0x2044644bcb8f2e 0x2f3627e87629193 0x2fae0ae81610d09)) (q (w 0x24cc14e80f9040d 0x2d0c28b87cd127e 0x2fb60ef8b168f9b 0x151c2a484310b21) (w 0xa4400683a3074e 0x97c040832f1412 0x145c3e68b6b00da 0x16045ba47cd8efe)))) (q (q (q (w 0x9944cc8337066a 0x4dc551884e96eb 0x2dd4446875d09b2 0x2a8e2e786671686) (w 0x10e428e85e30d51 0x22441ad84348bc7 0x213c24485e309ae 0xd6e2e7806d111a)) (q (w 0x15240068a0900d9 0x15c44ca8581065e 0x1f34551835b04ca 0x175442c85cf0cce) (w 0xd6e12f806c865f 0xcdc2ba838f0429 0x213221acbe304c2 0x10d444247cd8912))) (q (q (w 0xcbe036832f0cce 0xcba551c489109d 0x1f24443432f8b9e 0x200c2a6871696eb) (w 0x2dd406b893d0efe 0x12245cf86a90d1e 0x266414e85d50d96 0x199c036888504c6)) (q (w 0x1da41d5454d865e 0x3a610580e88ed3 0x161a2a6c5cf0a99 0x99e133899904f2) (w 0x222c2d483410331 0x1b2c40184891032 0x666443832f1686 0x15f42b7851907d1))))) (q (q (q (q (w 0xcbe1fe83e884f3 0x15f413cc56f04f2 0x199c2a688850332 0xc244ee41998baa) (w 0x21642e7819887fb 0x15365008bce8333 0x2f8c21a83e7150d 0x161e5a18818886b)) (q (w 0x15c19b82f50519 0x1460058a8700a2 0xcdc17c828505ed 0x223416080b70f9e) (w 0xce42c384cb0cfa 0x15e0cc89c10a9a 0x134412385a91119 0x27042a6833900ae))) (q (q (w 0x1b402888910332 0x10d403640578332 0x15e0cc866700ae 0x15a123c5a9048d) (w 0x175442640578baa 0xfaa02bc0570912 0x2aaa160c4cd0a32 0x134449b42f5852e)) (q (w 0xbd402882c10672 0xd5433385d5086a 0x1b414889c10a9a 0x2a8c0cc8b4300ae) (w 0x66403685d5086a 0x13444b340518cce 0x15e2b784cd0aee 0x11c2160c4210e09)))) (q (q (q (w 0x1ad435f853512ee 0x111c1d583bf0d8a 0x20c443888730cfa 0xd0412385a90866) (w 0xd041238b031006 0x16a402b83e71006 0x199c44382eb1382 0x1444458819110a)) (q (w 0x1445ee8b430332 0xbd616d847e80af 0x22144ce89110b3d 0xefe0cc80570996) (w 0x206440282d10eb9 0x6ca168c4d109fa 0xc9221ac103050e 0x10d440c894f12b6))) (q (q (w 0x26645ad82531006 0x1474359861b05a2 0x12241df84d109fa 0x270403685d50d96) (w 0x2d0c333805100ae 0x1d72028c5cf0332 0x139c3a740578692 0x28a43ae41999042)) (q (w 0x10e456342d19032 0x19fc48288e9077f 0x2eec43044358f3e 0xf742bb8339097a) (w 0x9842ba85711172 0x1aac34d86ed00da 0x54c2df851d0d52 0x199c4c88131086a)))))) (q (q (q (q (q (w 0x14444285d50f9a 0x11fe2448246886b 0x1e5c474834909ce 0x1a042ea867f120a) (w 0x264421a815b02ce 0x221433380511686 0x20741df8820886b 0xefc360888a877f)) (q (w 0x216436581311006 0x17540288b43086a 0x91a1dfc43517ba 0x1d3c0cc854d868a) (w 0x167e3f9881d1042 0x16fe3ae834912c9 0x222c2df8a2912d5 0x264433e81550b3e))) (q (q (w 0x10d41df8bdd0cce 0xefe0288b43110a 0x13642ea85e3109d 0x55c42c888d0eba) (w 0x84a21ac0510d32 0x26644c8856f071e 0x14421a859f8afa 0x213a21ac3bf0cce)) (q (w 0x13642ea8a0b0872 0x16fe42c888d0eba 0x2664196846d0b79 0x16fc236c6670afa) (w 0x4c428b843502a6 0x213a21ac3bf00a2 0x10d621a84890baa 0x199c2cf815308d9)))) (q (q (q (w 0xefc0288517086a 0x5a42cf8698886b 0x199c028843502ce 0x264413c4435877e) (w 0x199c02888850afa 0x5541b44279877e 0x131410989110c06 0x26442b78291071e)) (q (w 0x22142be899904ce 0x199c1df843504f2 0x1462e780511686 0x5560ee81db0ded) (w 0x6d45ea80f913c2 0x9e4079879684f3 0x6d40cb87d5035a 0x7540ed8bde81e7))) (q (q (w 0x6d40268bd90362 0xefe0ea868084f3 0x2d0c02880f317cd 0x1d3c0e9870681e7) (w 0x6c403f84358c4e 0x9e45e580b30296 0x2d0c0798be7036a 0x205a028c06d00a2)) (q (w 0x2222079c77d0392 0xb7417b427980a2 0x15141178b9488db 0x16f612f83368b3f) (w 0x16fe2a385490b21 0x183a2f1c44b1359 0x22d459b460f96f2 0xd601a86788d83))))) (q (q (q (q (w 0x29423e6c1d10ded 0x75c37c47d58212 0x1f3439048b5839a 0xd242d486c28f9b) (w 0xed61da848292cb 0x1a6051827f00d1 0x2b924b3c1d70029 0x25ae08c811b0186)) (q (w 0x14aa4bbc4a50a55 0xac416949e183d6 0x15f457640c38186 0xb4e146806c8563) (w 0x1f623e6c8b50f99 0x6ec37c48b59396 0xa4403646f9838a 0x280614e806c9397))) (q (q (w 0x282e43481c91035 0x1c62528c1c91025 0x29443bc4a8783ba 0x282e505878094a3) (w 0x1d5a551c6750c7d 0x1dc2563c7790376 0x2b963a7872d036e 0x203a390c1c10e41)) (q (w 0x79447b4b038382 0x36c44e4b7594a6 0x75c3884b5396a6 0x215a0aac1550e6e) (w 0x108419e4a5194a2 0x2de61558702867b 0x101e20084070acd 0x2872390c1bb0e41)))) (q (q (q (w 0x1dc0514a1d8856 0x1d640dd877a972b 0x22ea0a4c149102a 0x3d40934b9f9402) (w 0x7443874bbb818e 0x5545e988149797 0x2f4e250890a979f 0x20da5eaca2b06f9)) (q (w 0x7343a24bd98ade 0x1c8657287210e46 0xa8e15182a90f25 0x85a572c4a50a5d) (w 0x84a5eec15702a6 0xa5c3704bdf84be 0x60c1984bef8522 0x2fc60e28a4e8307))) (q (q (w 0x2fce21581ef0a5d 0x1bea5fac6290cdd 0x1db25fbc74503a2 0x159a5fcc7e30392) (w 0x2fee498857d15ae 0x2f661c9838f17b1 0x1b6237cc6f917ed 0x22ca4c7cb1b131e)) (q (w 0x147a204c4110812 0x18e4354819f081a 0x102425e86a30d36 0x2d2c307876c8813) (w 0xe4c2a289728c1f 0x22ce48e847c8d47 0x24763ae83451005 0x269a5a5c16b1381))))))) (q (q (q (q (q (q (w 0x226c31148fd91fa 0x226c0cf4bf79186 0x147a5fec13514fa 0x67a5ffc41909aa) (w 0x56c5974c01826a 0x300e14e871a965f 0x2ae22b80ab0cf1 0x115e0d6814b0cfd)) (q (w 0x19fa33cca11156e 0x28a508c07b00ee 0x19e438d4c05884e 0x1cfc0ea876103ba) (w 0x6d40e4878303b6 0x3dc5b5867e8cf3 0x1d8438d867901e2 0x7540ee87830e7e))) (q (q (w 0x1f4233cc1c903b6 0x2c460da8b110102 0x301e07b80f10cfd 0x2072152c2a5152d) (w 0x76438d86790556 0x2c465888c070e7e 0x74c604c2ab0e35 0x19e440e8b110ec2)) (q (w 0x33414f82a49623 0xc541898a969817 0x1e0c0e38c08981b 0x2c4633c881d1622) (w 0x2e8a152c0cd0549 0x302c092818b0076 0x4925d1c29f181a 0x30345d182a50132)))) (q (q (q (w 0x6f438d8761053e 0x6d40d68783038e 0x2665888679103a 0x49401d869f152d) (w 0x1d8414f82a5181a 0x6d40e381bd0e36 0xa965888679103a 0x52c33f80830fa1)) (q (w 0x1f4233cc1b1009a 0x1d840e9871b141a 0x26415287830cf2 0x6c204ccb11036a) (w 0x1d840d6814b1422 0x7640e787830e36 0x2c4404c873f0386 0x6040514099836a))) (q (q (w 0x27604e81948303 0x49a152c29b0fa1 0x28da0bec52b02fa 0x2a2c529467982c2) (w 0x20ec43d81d10ec2 0x207404c886b036a 0x1f42508c71b054a 0x12aa508ca11053a)) (q (w 0x264435883b10f6 0x101447c4a379422 0x7443b081c50f06 0x21ec4f98a370e36) (w 0x28440da852b1076 0xa9440e809910d6 0x26443581b50a5a 0x2a7c3e848f99422))))) (q (q (q (q (w 0x23e40a5814d0cfe 0x1e0c0da81d10ec2 0x207451b871b038a 0xd9422a48f9854a) (w 0x262c46644558a0e 0x2a5c22a88950682 0xa344df829504a6 0x19fc3f6802b05fe)) (q (w 0x2cc58c88070262 0x1fc4638b5d16ce 0x6d441d887b00da 0x75c38d81cd0ec2) (w 0x23e439f81c10f06 0x26443582a5103a 0x14ac5f98a5288ab 0x115402f8b94918f))) (q (q (w 0x231c529852307b6 0x75c38d81cd0ec2 0x23e439f81c10f06 0x26443582a5103a) (w 0x148e43d883b036a 0x262e02f814d0319 0x14b456a846b08aa 0x1c6c3b088c70a46)) (q (w 0x7040eb81cd0f06 0xa9440e88f90e7e 0x21ec0da809910d6 0x98450440999076) (w 0xef222ac06d054b 0x14c2291c4830ba2 0x2a4a0fec1fd13e6 0x1f2440948f983ca)))) (q (q (q (w 0x28de0df872c9423 0x2a4e0b380b713dd 0xbcc59388eb0519 0x247c4ee42f384be) (w 0x32475cb330b52 0x247e12f8abb1412 0x2c4634889450971 0x1e5a58cc5a913b9)) (q (w 0x1b25aec109020a 0x15943524b95852e 0x1f1e3e3847c8acb 0x2c7600680071639) (w 0x1f625d1c2d50ca5 0xc92604c72d01be 0x22d2139c27304de 0x13d42c448b59456))) (q (q (w 0x302e28185189457 0x30360f78ad50a59 0x303e28381f90a55 0x30460f78bf30ced) (w 0x14aa609c0d5024d 0x19da60ac50703ca 0x26e4485467791ee 0xfb22fbc5290bee)) (q (w 0x305e27a890b0a4a 0x306600780130029 0x2b5e2be88c115ad 0xfee2b783fb15d9) (w 0x297a5a9c1c116a5 0x154c3334a5f891e 0x15dc1ee87a49837 0x137c60d85710aea)))))) (q (q (q (q (q (w 0xd5419b88550262 0x9241448b1d05ae 0x98419c884b104a 0x2d7c3bb424984fa) (w 0x29da3d2c1bb03a2 0x23a40ae833705ae 0x23ec3bb85b10106 0x1e941bd866b0c5e)) (q (w 0xce4124828d00d6 0xc7c496881104c2 0xf1415a89c28493 0x16642cb84e909d6) (w 0x9245d087cf0bba 0x208c42488511646 0x19ac368885510a6 0x19bc453866d0dda))) (q (q (w 0x7445b4833906ee 0xcc41a983550eaa 0xa6c408853304c2 0x92653b829d0e1a) (w 0xad65458a531761 0x7143bb89930f85 0x28043868b431022 0x179c17083188e1b)) (q (w 0x179e0488b8c85c3 0x3523bbc0c70319 0xf5460940d588de 0x2f416443d58742) (w 0x20962588a1c8f4b 0x17fa424c4ab1216 0x2662425c3551406 0x87c427892d84c2)))) (q (q (q (w 0x26440ad89cc9327 0xce41a480550eaa 0xdf433686ed0be2 0x1c3414d8811124a) (w 0x9842b885770bb2 0x7dc15a4755843e 0x2c8c3aa884e856b 0x1d564c9885512f6)) (q (w 0x24941be861d0491 0x1f7c386829b1022 0x2144591821f0a66 0x14ec33385c510a6) (w 0x15f442542498eaa 0x14ec53b82610492 0x2db43e1821f0eaa 0x24a42738246843f))) (q (q (w 0x1fc43f782498fc6 0x24da30ec74b0fda 0xa6c38187d903ba 0x13d419c87e3053a) (w 0x15f44ce85ff09a2 0x1fa23aac7b90fd6 0xac53747c394d2 0x1f823efc8bf145e)) (q (w 0x1fc434784f50f92 0xcfc37387cf0cd6 0x7943ec88b50e96 0x214e0da87ef03e2) (w 0x1acc33a8bd50fb1 0x214c3f1829b0a3a 0x1fb4573821f036a 0x172c2e285d1035e))))) (q (q (q (q (w 0x92c13b485589a2 0x172c4c349258702 0xdfa494c25f14ea 0x153c3f5437f8cea) (w 0xa3450482410aa6 0x7ac45a86e6930f 0x2c6c3f84993836a 0x264c33b87ed0fde)) (q (w 0x1bac3f485cb0b8a 0xc94330801d0cd6 0xcfc09e898704a6 0x2c3ee87e70fae) (w 0x261e3f089e50fb2 0x6cc4c9c7df0fd5 0x2c3ee89870a4e 0x1f5c42a87e8930f))) (q (q (w 0x6cc4f780d70fbe 0x57c304809f0bf2 0x27e3ee800b130e 0x17e61468a090481) (w 0xa342a989910fd5 0x1fa42e88a1f00a6 0x264a029c09f1246 0x1fc204fc0030fba)) (q (w 0x9dc58c88531222 0x1fb43f78ae7116a 0x1fa42e585c5052e 0x87c0f587290fce) (w 0x9a453e866f114e 0x1c0c146809f0fae 0x35c084802b0fb2 0x6bc0d9890103de)))) (q (q (q (w 0x27f204fc0530006 0x4c43a587d7067e 0x214e45f87ea8c13 0x27c3ec81cd0c12) (w 0xa3412980f70e52 0xa6c3a580530056 0x15f44888b048c13 0xa3242ac4f51362)) (q (w 0x8f43f446b78d6e 0x21543f886b7130f 0xc3eb816f0fd6 0x27c0988053000a) (w 0x1f640d881b50e96 0x214a04fc60911a6 0x1d2c029809f130e 0x87c21c87ae80a7))) (q (q (w 0x17142e887ed165a 0x14bc3f489430b96 0x69c3a5801d0a56 0x5740af87e10fae) (w 0x14c04180811246 0x18262d487ae813f 0x1344295857d14e1 0x1fb421c87eb134e)) (q (w 0x251c59946b78fc2 0x12dc3f787ed0d6e 0x10e430487f08d6f 0x1fa42e587ed0d6e) (w 0x7447b46b78fde 0x1adc3f088d913b6 0x6b406b87dd0fce 0x1f5c51787ea8d6f)))))))))) (w 0x1f74537874b0d6e 0x41410f8a910e52 0x204491809f035a 0x41653580530106))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,14564114486),(19,6973707030560253272199),(20,1013397337870123150),(26,136126905203957675241519840365291285585926),(39,873804443132616861),(40,9150620989088540336225),(41,68008792756383077788401718),(42,1058449279075868826),(43,1035913684591321149),(52,515044717463179285298995609736),(54,174),(55,10035389081662049624071),(67,534854176828936409132123234440),(74,114910240563337),(76,16241279009),(78,66498631664592116614594705),(79,68008792756383077788508214),(85,16617236416925606785221221818539524102),(96,6936804533559882047509),(97,8458052024947925037261734990290969),(101,64383048328715367900954771),(104,65289853400927223210492040),(105,544757696257681158551681302668),(106,995394484165582994),(112,117570471175457090184601610),(113,1013428124329910414),(116,3689583026114675408906),(119,118477903405421912725274630),(121,1031429878388105249),(129,7158160953350030549130),(130,68008792756383627745656886),(135,963870386017198219),(138,1013412731167154318),(163,122407096840672632358789126),(164,1008911880251736097),(170,1008889889078911009),(172,1062978718233125007),(181,878304192523108507),(182,981871590655615111),(190,557138306314228841378277933192),(192,547232367410423296172934414472),(193,8154303151577884762267),(196,66801121396443998319747208),(199,76472675473257231524511897),(200,76472675437228434505547921),(204,9298023790046486437952),(212,716158662683549838),(254,564568668108990981562980049041),(256,37782916796570231252451357),(264,873790146729820294),(265,873792345753075846),(266,873796743799586950),(267,124804368777350),(271,14362787926),(272,873791246241448070),(273,873793445264703622),(274,873797843311214726),(275,1116998273120780461),(281,107214464712872),(283,161630893957126),(287,12215181455),(288,1035927981128999046),(290,16617053857906804222971016431100248073),(291,309521584070576447957808676896),(292,337597330710339236539262759284722513477661),(294,1013428676367556761),(295,128108406931627),(298,163830185680906),(299,12550774955),(301,846779545893945483),(307,76473708765686172845818030),(308,8633913992245169733770),(309,1053944579064422538),(313,1414190210337841178),(315,125356406562984),(316,1117019163707097185),(317,8670987639222433071242),(320,15772237997),(321,544755278406032920444406988938),(337,102266662166586),(338,1058448728514699406),(344,1139539913509388492),(346,1026944423119003801),(347,916177787583101432530488442964),(348,11289920813158069854226),(352,837748702038335546),(353,1094477526070542490),(354,8965991420966902775942),(355,1089973376620331187),(356,1089971177462849682),(357,1089973376486105234),(359,8412728728488422949024),(360,8486367050805145247832),(361,11409866894),(362,102816753819818),(368,9039881982802352586920),(370,11843327642267988451354),(371,76473598022154291630325941),(373,129207784661197),(377,4766930814040091064588401508540555),(378,139102986346675),(382,173177443942456),(389,693282995252667918627511648273),(391,869296444452053046),(392,65288746528717261354746001),(397,1116998273120780440),(398,3039519),(403,1013416031648391321),(407,121510666264714),(413,1139531664621772981),(414,3579082699059637731345),(419,1089975025887764626),(422,8929093430319905046642),(424,66801195268999683409158331),(429,12550758539),(435,170157800778040553344717702170278820536326),(438,1135012671898730652),(439,9150422813659485626426),(442,8929066404872709161106),(447,1950094376806318112),(458,139103993274569),(459,14794739153262386675778),(470,1040455769877454919),(474,7969961829224621981831),(476,126458200129735),(477,29319845736440270149992480),(478,126457260597382),(479,47153494035810483368894497),(485,128452205653182433972502536),(486,15839338695),(488,129756936405193),(490,4239521313466557384883049461858440),(495,247615514018863101733507317766),(496,8634067138824709439682),(497,129207314784426),(498,8302021236950171861131),(500,119860459298954),(501,128656552321162),(502,9335142501614104477897),(503,9187505493132220842144),(509,1062978719844090065),(510,13872496542762008059929),(511,129207784546474),(513,1139539913442140320),(515,9150621013833391120584),(516,3579082731495297900570),(531,1026937277300359313),(538,864776900026572833),(541,8929215044004330766538),(543,8929282601297611768013),(544,846853145309220565352855535686),(550,995415378779332754),(551,1089988771796639890),(552,1089990970819895442),(553,1135035764461805769),(554,129205167005838),(555,599211341913680401271933157490),(556,123324084749819053097779250),(560,73148646149317537614151818),(563,8154420235271450837128),(564,1135043461982863577),(566,6973693518111768363158),(568,13873572905823675023432),(575,309521584070576447957741568032),(576,1094478076094881962),(579,122408203798455938494070850),(588,1585333595798208585),(590,16308944950),(595,1026942225639678146),(596,8412692696941886718105),(597,8412728728487013326993),(599,9187505493132019597506),(601,1117015867454570701),(607,34760011924706101771681818),(609,133055739748507),(621,9335169527061367455956),(626,12214517814),(630,2028478672963555933725056765018140),(631,8412728728488221622432),(632,68917073739262014017183889),(636,9335142492817742848157),(646,11585046203638290464813),(647,1135030266232520860),(648,1139544861244612796),(649,1135028616763613340),(652,1139547061408727245),(657,7969961829224554872966),(659,6899902026121131114550),(666,2900067),(668,1859799),(669,16242262243),(671,197919140020264),(678,2535600816706162261670368614023197),(679,1058470171877130378),(680,819754099772031030),(685,75264044999730357515862176),(686,819708462119526425),(688,74961702814824861019668632),(689,75264044999732556069077149),(690,626468692683033502652609085609),(691,9150648036531136757960),(692,68917073748282960992985282),(701,222108664299564),(704,129207784284330),(707,1884224),(708,73148646153823890047664332),(711,1040455772763898022),(714,93696068076206599713513494),(717,13651113095329869389874),(719,129207985717422),(725,13872496542212319518776),(728,1058442130840871051),(729,1139544312227045589),(733,111829918476942290041921591),(734,842270998598467723),(735,1876176),(736,134706416558269),(753,990912328974688403),(754,4612203985716957085783),(755,37887399680271670017446015595208384655),(758,8357145076113027251948350610014240),(763,626471715108276521614316273858),(764,8486322025257252274310),(766,123709823385745),(771,123709823377553),(772,37783396492986989851140125),(773,14499438098204019736582),(774,14647012050793696149510),(775,963870386419859479),(776,14942159955973048975366),(777,15089733908562725388294),(778,1058473470882119885),(779,3449143),(780,3514655),(781,3547451),(782,41875712504037242366783738047912919072),(784,3481873),(785,11806479192865622130720),(786,3219733),(787,702640713217089569),(788,3449113),(789,3416349),(790,3514653),(791,3383583),(795,9150593972441799458873),(796,3547423),(797,14499591230488700059682),(798,4021732510230617849890),(799,1441220604597854240),(800,3186983),(801,13651153631026661179442),(802,1139544860908806325),(807,490934143778381834),(809,8929070911221921120426),(810,123709823778905),(811,3383607),(813,209461327659064),(815,3547447),(816,3383611),(817,3416379),(819,16242229475),(820,711649014735487006),(826,3547457),(827,9335079445721628819616),(828,1058448728715944075),(829,14942313105852063088706),(830,126453636219014),(831,1089951383434608754),(832,702641815480746012),(833,15052993570294320398402),(834,1116972981198831736),(835,3383631),(836,113643491624268673533354039),(837,3187027),(839,3383639),(841,284755528881373903497283764246),(842,3514711),(844,128652659474566),(845,3383643),(846,1292583676697788442),(847,106115020071065),(848,3514715),(849,124809670983889),(850,76473229105300411766177986),(851,125903880405126),(855,3514721),(856,2040035),(860,472917545977176070),(862,1859767),(864,13909362977973501091862),(865,37783211921949166198521888),(866,122408351372412926619615298),(867,37783211917454912755327005),(868,436897544447148049),(869,14362820694),(870,455612715245090992391564951686),(871,3416435),(872,3383667),(875,109110167356652005697847362),(876,11585118278274758623261),(879,36574286124867380446691360),(880,1026919683100868776),(881,129757875871889),(883,11806208973589243494429),(884,68917073748281861346967709),(886,3416445),(887,4464634531228745654297),(888,63145348291007673556275872826944610333),(890,716158662750707862),(892,711654512695713825),(895,846779544618852499),(896,127008626122806),(902,14362001441),(912,864778000343957537),(914,684627416971264024),(921,75264044999739153810210976),(931,1288047087694561297),(938,9335151500014849294390),(948,626472621765747737291415683266),(949,100067302703158),(955,66496823744058005826723980),(964,14020088512500852293692),(965,10551929453568162258958),(967,450658537199416747288189943862),(969,837768498281513018),(971,864771402066083904),(972,8296213655892576140887563882840074),(973,75264044999739702894657693),(974,74961665921321318558793817),(975,981864992377716826),(977,1008886590141939808),(978,1089987120515678387),(980,123708816728209),(981,71334297747781722267123744),(985,819708464468508697),(987,1135006073687965820),(989,9335110972568355045570),(992,3579064711051689263136),(993,12214796342),(994,12987052816778589241376),(995,1670883296013762582),(996,12618090910408166268950),(997,12618090910408166268998),(998,702645114417717281),(999,309521584070535900715876286496),(1001,284753715345052483775252078606),(1002,968361891486376071),(1007,581890458266250536892253716618),(1020,9150593984536695742522),(1042,123708548259985),(1059,65288746582760457151651976),(1060,9335079445720152088721),(1061,1139540460647653546),(1089,76171477310752275358351477),(1100,7121294492848293650486),(1101,2629919),(1102,1445673074652561430),(1103,157784281153568),(1104,10551947470165694996502),(1105,238048629948448),(1106,157784281120800),(1107,3449209),(1108,3088705),(1109,26599578134303431016497166),(1110,100065289437238),(1111,36574286124865180886564896),(1112,12986944725439260139551),(1113,1292580927314640918),(1114,1116998272919207993),(1115,207262304370720),(1116,103366643761299),(1117,1008911880251637793),(1118,1544801200426909752),(1119,1058448728514674830),(1120,15839617219),(1121,10551947470165694996494),(1122,1008923974476701785),(1123,564568667961353954386915860625),(1124,7932924206644854997131),(1125,11437526296992653131814),(1126,1441220604597854264),(1127,2629947),(1128,1445688469694595114),(1129,1013416029701980302),(1130,8154325639884241059904),(1131,139103993397456),(1133,139103993348298),(1134,16926990841650492131713038),(1135,2398346963154150539278),(1136,1013424278857834649),(1137,1139544312226742453),(1138,12765709898993713274909),(1139,968361891486449817),(1140,963850593868234838),(1141,309521584070549423609117614102),(1142,8302003194510626160776),(1143,9297875165764312416380),(1144,6715330995444975190070),(1145,2892097),(1146,1445708812874547232),(1147,123709555286176),(1148,1013412731167154326),(1149,10551947455322220896270),(1150,11621863147636018077725),(1151,2580767),(1152,1013416029702013070),(1153,3579082725450198769693),(1154,1134987379708313724),(1155,6862904954082770862138),(1156,128654941454504),(1157,9335079445721964413122),(1158,139102986281117),(1159,14765744323),(1160,139103993299125),(1161,2629943),(1162,2398324448454615703574),(1163,2810167),(1164,16980418780),(1165,3449175),(1166,1035930179346604093),(1167,68915671611061580860604555),(1168,26296202859679909463449626),(1169,819735405792378934),(1170,8412584595705812050080),(1171,9335079443522806939842),(1172,56523997470041351514079371),(1173,2892119),(1174,1139539913509134511),(1175,14315123807345938333762),(1176,16980418748),(1177,788217906391629963),(1178,720663361889706131),(1179,3579082729848245288992),(1180,986391133402873998),(1181,842260551895662682),(1182,788217356300238987),(1183,842269348257251467),(1184,986406526632845459),(1186,3416411),(1187,2842967),(1188,1544785255830536218),(1189,12765664863547799822362),(1190,1134992872366907451),(1191,1035930179346112573),(1192,8929061886975671803965),(1193,76472970792326687394119834),(1194,1135035759427330109),(1195,2398328948755641057294),(1196,8265123215508995563547),(1197,1035930179481075739),(1198,9298140900131283918875),(1199,1135030266030686301),(1200,968361341596418201),(1201,118761685803158),(1202,309521584070553915114117136413),(1203,44131105699797613446176793),(1204,1761394),(1205,209530010094338696736556621852831749666599765115322385),(1206,933974),(1207,102816753819802),(1208,11806461178467179749408),(1209,1026944424327389378),(1210,9298275992726473170974),(1211,1013430876867133593),(1212,9150404801458388541468),(1213,983126),(1214,1117021363333701687),(1215,16711041110),(1216,828762947891413043),(1217,8265127720761850642528),(1218,1441255788969918496),(1220,1116976274834137143),(1221,66496823753066854013345931),(1222,824246703410585742),(1223,37783396492986988307562525),(1224,129207784136843),(1226,129207784038539),(1227,1441218405574565920),(1228,139103993348266),(1229,4021768552223655608364),(1230,139104597401820),(1231,7084261359569871495198),(1232,9298276025712023183453),(1233,1116999922856960055),(1234,13651108582383788974135),(1235,12765561280206010277917),(1236,1062978719844114637),(1237,1053962720066658451),(1238,990912328639144083),(1239,139104060407989),(1240,16980345005),(1241,6715340009785081954320),(1242,11585073225236054728730),(1243,1103514963975757970),(1244,129757875929289),(1245,1040455772024938535),(1246,1103514961828012178),(1247,6862977020473640075402),(1248,14698438810),(1250,1693488158186602552),(1251,1013416029702013078),(1252,120406858768467),(1253,173),(1254,8670987648018593210506),(1255,7084252354570109820987),(1256,8412710712439907877058),(1257,9039931536143424225474),(1258,8412728726839155589314),(1259,864795044787683484),(1260,1013430876397363357),(1261,8412728729038447247554),(1262,13872496542762007986201),(1263,129207784521837),(1264,1013430876934234265),(1265,123709555318944),(1267,123709823721632),(1268,139104060383445),(1269,10551929453568162258961),(1270,3579078226246335963158),(1271,1053962723422060682),(1272,10551929440923711389721),(1273,8412728726838417309849),(1274,309504657042854804172140847118),(1275,16926990841650492131688462),(1276,11806479192865420607517),(1277,36574286084320138514333728),(1278,2398346977998295793690),(1279,29319698144468883111936022),(1280,145),(1281,134702725243050),(1282,6715331001493094449206),(1283,10551803340134145040406),(1285,1053965470993203233),(1286,788217356233130129),(1287,986376289995956366),(1288,846816880412436791966988501014),(1289,16926990841650492131721238),(1290,1585333595798052896),(1291,1139516820946149533),(1292,869297544769020057),(1293,37782916774043986845720608),(1296,87421510336545),(1297,9298140864396686942298),(1298,65288783413194361027068039),(1299,10551929453568162258970),(1300,563003285641371677),(1301,626470808524578760987141374156),(1302,37783396492986988710043665),(1303,1058448728716075162),(1304,14020088505352482938909),(1305,871585959133831136440144814112),(1306,123709555343393),(1307,7084234306634415071249),(1308,1117021356958621783),(1309,1013428677173059743),(1310,450658839430619424624453533712),(1311,1058466323049701515),(1312,11437373169657520209951),(1313,123615100291544634567647238),(1314,1697892797673570336),(1315,9150548933144977547322),(1316,4611978784841578840090),(1317,136905037242576),(1318,36574286084320138514137113),(1319,1288047087694594065),(1320,8265123235304366096417),(1321,8412728729037172129949),(1322,986403780672577695),(1323,1441187618913247261),(1324,851283146058317978),(1325,102816485294234),(1326,9298023808193931870364),(1327,12618117929806504124441),(1328,7626953570371634206016490371997718),(1329,14429896758),(1330,13651153631026661310546),(1331,9335079443521531822237),(1333,16711598134),(1334,1135012671898673308),(1335,873796744135131270),(1336,9335169527061367455961),(1337,11806353092076122865689),(1338,8929066404873044705419),(1340,7158124910807975280774),(1341,8264929563477825224848),(1342,1441187618846122001),(1343,968376734960574611),(1344,968361341193633816),(1345,36574286124865179275755537),(1346,11437499272096421175334),(1347,1053921484151988257),(1348,1089992620221554834),(1349,123708548317337),(1350,569517102982069618609310728327),(1351,12617969311018801094687),(1352,716156463526002742),(1353,8634062617628936134794),(1354,26296202859679909463449614),(1355,1089970077414260850),(1356,1026926829993582734),(1357,986391134678106271),(1358,788217906391597191),(1359,788217906391621767),(1360,986376289995923603),(1361,1950127362490720288),(1362,711653962940539014),(1363,846779545692659851),(1364,810742502202261534),(1365,864790096045736000),(1366,58034896418080613427060769),(1367,7084391984856363483200),(1368,986399381686542483),(1369,8670996655217579475082),(1370,1013397337601654926),(1371,87421443252359),(1372,76473487157030168680571050),(1373,102816082665626),(1374,968361891486474387),(1375,8301958174457740894356),(1376,788217355763310608),(1377,788217356300238983),(1378,968370137823658119),(1379,8043492070646436339745),(1380,986391685037899935),(1381,73146948904731627220058258),(1382,76170628652458287555674268),(1383,1058470170803527855),(1384,71031291772860937777823879),(1385,9002857885867424759829),(1386,8412728724089973784721),(1387,9335110972567818141884),(1388,129207784300717),(1389,65289410570967669760229521),(1390,8412728728488490205378),(1391,139104597401788),(1392,106690950599791403847639062),(1393,1089950282312065105),(1394,1013428127618302105),(1395,9150548930945954291766),(1396,1053963273782313164),(1397,1117015867252736089),(1398,1062978719844090060),(1399,8080547694432385982598),(1400,8929233021562488823895),(1401,941344690761965702),(1402,8412728714190879137937),(1403,58639839069350577686372486),(1404,106115087368246),(1405,869294795721416758),(1406,68917073739262014017216666),(1407,68917073721255315042222240),(1408,65288783476248604570755208),(1409,878307482668359705),(1411,1134986279256858705),(1412,702640713217220636),(1413,15772459226),(1414,824246703410618515),(1415,7084252339176946802713),(1416,1544785255830536266),(1417,788217906391654539),(1418,12802603403636021887036),(1419,824246703410593945),(1420,113643639274792352479641625),(1421,114852565094406981922807837),(1422,68915929865478614002499726),(1423,1116991675178483832),(1424,846824135148410040490903928854),(1426,124806650757288),(1427,8412557571359201657000),(1428,1026919682631073959),(1429,9150566931049000927325),(1430,9150675031733708955702),(1431,68916852234211894783967389),(1432,8670811983992216232071),(1433,103367622207080622914215958),(1434,869298644481982494),(1435,11437499272096421175318),(1436,1022419932166848682),(1437,1139513522210095258),(1438,810742502202212376),(1439,1026919682631098536),(1440,981870484633411611),(1441,193),(1442,963853886832238615),(1443,1008905284121591904),(1444,711654509138894875),(1445,986395533261389980),(1446,810742502202146832),(1447,126455918198952),(1448,11437373169657520111647),(1449,2398346975798534291481),(1450,11585897383967863488556),(1451,188022327369750),(1452,123315045737123898500644930),(1453,1058470171944280203),(1454,7932964730244871307328),(1456,161630893957143),(1457,56825306493165181198278795),(1458,720663362091032723),(1459,788217906391629969),(1461,87421711687819),(1463,284755528844466903997535723542),(1464,8043618171438351753274),(1465,1585320401054203919),(1466,68917073748281310181580957),(1467,104576695600647841765384221),(1468,106115086336016),(1469,76472970760795992041685149),(1470,12765583798204147130397),(1471,139104865853560),(1472,12654858277971051143182),(1473,8707921674059747000488),(1474,1062978719373934731),(1475,8043744286519219970071),(1476,1103507265045233832),(1477,68915745429565823547408541),(1479,74960116241692341310070841),(1480,810742502202245148),(1481,111829881506892948957519927),(1482,169),(1483,864774697848676383),(1484,864778000075071521),(1485,9150422813660022513722),(1486,9298275991627162722397),(1487,123158188507169),(1489,8929070911222122463402),(1490,284753715345052498618726211606),(1491,986376289995833483),(1492,986376289995858059),(1493,986388934446801043),(1494,720663362091008139),(1495,68917073689727917956006041),(1496,8412728728487013384345),(1497,1035947771532107803),(1498,1139534415481405600),(1499,7158178974346951868550),(1500,1035945572240924761),(1501,65289927079803932852248712),(1502,126453501124623),(1503,12987070831177367224352),(1504,1035947769452044381),(1505,1134993977180651535),(1506,11585118260681968443421),(1507,66195846712790655993757830),(1508,7084198295981418356761),(1509,8043428983966091452445),(1510,9335169515515353694236),(1511,1008911879848984609),(1512,6899798441129537486876),(1513,76472970819354333613318338),(1514,11807033199947460124704),(1515,55616380669045303061651592),(1516,1933507),(1517,12483747926),(1518,1022419930287661190),(1519,7158178969948368552070),(1520,56825306493165181198278796),(1521,8670811988390866796691),(1522,1139531116342124698),(1523,1035933478015475745),(1524,58034269170230913495998497),(1525,9150427321111833264248),(1526,824246153520562329),(1527,125356406628527),(1528,1288065229636452369),(1529,1013428676904345745),(1530,2629913),(1531,309512515282083774287235506190),(1532,8264961087019841667105),(1533,76473708734158224930390204),(1534,19647221428670654268448782),(1535,1585320401255899168),(1536,10551803340134145040398),(1537,133052651946000),(1538,564564738140630336964068999304),(1539,8928940288138948984946),(1540,7084369463005371957271),(1541,1139547061408768205),(1542,68917073743775511530954897),(1543,1139534415279661201),(1544,76472970819351583290286225),(1546,1139534415279677597),(1547,626470808561485763232447086753),(1548,107212048482320),(1549,16242204839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc43f58c171339 0x22d44fd87cf0b4e 0x17143f687ef15ce 0x1f743f387e90b96) (w 0x1f6419f81eb036a 0x1b5235bca6303e2 0x1ac42ce88b506fe 0x12dc21c89cd0a66)) (q (w 0x13d4536437f855e 0x2f41bf87e10996 0x1fac02a8a2f0672 0x7c43ec81eb036a) (w 0x1adc3eb8a63043e 0x248c04f874b020a 0x1fb402980810106 0x745ba4053893a))) (q (q (w 0x27e02987dd0fce 0xa0c29684050319 0x63624e87ec820b 0x248c057809f0209) (w 0x24cc5b381ad0106 0x27e02981e5035e 0x14aa057cb330f85 0x251425d84d1003a)) (q (w 0x1fb421c80af0d22 0x35c084821f093a 0x2a7c3f081b10e52 0x4c450281510106) (w 0x14e02981e5013e 0x1f6445a81db06f9 0x1f8c3f485c50536 0x2bc34b867500a6)))) (q (q (q (w 0x10844d9409f8e52 0x24ac0da852116de 0x103c1dd40af8f92 0x78c1bfc74b09b2) (w 0x29ca0f1c439036a 0x12e426886010672 0x27743f883df0b4e 0x22d406c8b190b56)) (q (w 0x10e43c687e50e52 0xdfa06cc7d90fde 0x17140f180d903be 0x1f2c3f483af0766) (w 0x19d4347869b114e 0x6d435986a90d5a 0x28f2057c0af0872 0x2bc290851d0842))) (q (q (w 0x1c043f440af836a 0x14c3f180af01b3 0x36602980d8815f 0x6142e087550c39) (w 0xce41a380bd0996 0x14c0b28055145e 0x1daa0f1c7eb036a 0xd1e3f787890682)) (q (w 0x1d2c14d89030fb1 0x13441a387f117ca 0x148435586ed0996 0x1fc42be815886ff) (w 0x1bb426884c1068e 0x1f8c1bf85210d56 0x15f426d415980a6 0xd1c36b84708777))))) (q (q (q (q (w 0x5641dd87f1165a 0x6cc04188f1088e 0x11e423b80d7075e 0x1f6c3f2837f0866) (w 0x229c35586ed0d1e 0x1f5c3f587ef0d5a 0x1aa43f485c503c6 0x1f8c21081b50a42)) (q (w 0x2bc3f080d900a6 0x1f620acc59308e6 0x5443a5829b14fa 0x17140f187d702b2) (w 0x148435986750fd2 0x164c02987e30842 0x2bc3f081b508e6 0x169c3aa415981b2))) (q (q (w 0x164c19f861d13f6 0x11820f1c7ef0e96 0x24e453a87df1526 0x22d40f1434782ca) (w 0x1f5c53581e38fb2 0x7b403f81e1068e 0x3640ac870303ce 0x1f740da80af0fc2)) (q (w 0x2be239859300a6 0x1714239829b03c5 0x16c20acc0530fd2 0x2a7c4788923178e) (w 0x23c20f1c7dd1542 0x6b41bf8083016e 0x78c0ac8151141e 0x10843f487eb0b8a)))) (q (q (q (w 0x1f8c057829d0e06 0x23c450740b780a6 0x1ca43a58aa1153e 0x14c3f181d903a6) (w 0x23c45d3892282b3 0x1ecc3948aa1153e 0xa743818159016e 0x2de05780530fc6)) (q (w 0x146a0acca050359 0x12fc34d840b0d52 0x28143a584d916fa 0x6b20f1c4390262) (w 0x2a7c0f189331522 0x1f8406c80530fc6 0x78a0f6c0af016e 0x35c0d881ad0106))) (q (q (w 0x1f8406c81ed013e 0x2bc02987e3016e 0x28bc4d587e080a7 0x23c406b8a6f013e) (w 0x149c0d78933035a 0x14c3eb80af0fba 0x35c04f87e0816f 0x2dc04181b1068e)) (q (w 0x2bc23985930fba 0x24ca04fc0530fae 0x27c54f878f0a4e 0x139405780530fae) (w 0x10a44ed4053831a 0x22d43078956813f 0x2de44e8378815f 0x2c4206ccac71025)))))) (q (q (q (q (q (w 0x1d7a0f1c7cb0872 0x1fca0f6c89109be 0x1e2a1a3c8090602 0xdfe3f687830132) (w 0x1b21ddcb971029 0xedc2aa43df945e 0x103e47f8bc4876f 0x11ec238c917166d)) (q (w 0x12fe247849d81be 0x139659b89130c45 0x146e18085c51125 0x1bfa293c0eb08f9) (w 0xe409545c18166 0x7ce0f98ada8073 0x2a4230ec1e513cd 0x1ac42b846ab8602))) (q (q (w 0x1b5e357851e8d6f 0x237237fc6671399 0x2742380c2ff0382 0x1d56092812907b6) (w 0x2a9a3b5c1530315 0x5dc0c0426584ca 0x276050809c82ef 0x28607588b30f15)) (q (w 0xeea0c0c2bb17dd 0x2e6439b877b0382 0x1ea40fc87328777 0x2844408473394a6) (w 0x3ce07988648f1f 0x15c23d7c28f00d9 0x1c438147b384c2 0x1f7e06f847a8f87)))) (q (q (q (w 0x281a3f2c68f08f9 0x2774396440f881e 0x229c3358379103e 0x2ae2408c6330c5e) (w 0x275456e4853845a 0xd6454b485589ea 0x22ce244851c913b 0x23661d0844312a5)) (q (w 0x1c722e0c5c10365 0x6e438348dd80e2 0x244e37c874f0ee2 0x2f4230ac3a50c29) (w 0x9742c0491782c2 0x13ee27d851884bb 0x2d9228cc1e11315 0x2c549458183be))) (q (q (w 0x24e64e08afc9257 0x159a1d4c3a911b1 0x71c19e45678b7e 0x30e1a180c2867b) (w 0x15921a1c39f080d 0x8cc58e44078456 0x15960dd8bfc8467 0xf5225fc303097d)) (q (w 0x3ec29143d587ae 0x2ae1c480aa8a47 0x247a2dfc1e1118d 0x152c2fb48c782c2) (w 0x23660e5896a8bef 0x30a028c5d900a1 0xe9c1a140c385f6 0xd0e04088c685f7))))) (q (q (q (q (w 0x2b0a44fc89f033d 0x54437a48c781ee 0x1b7e24486de8deb 0xd661ac83551649) (w 0x1db22dec1690b79 0x7d4492491f933e 0x7ec29541f58d3e 0x215622188549287)) (q (w 0x108c22f87bb07c1 0x2ed4487891909de 0x108e17a86e087c3 0x15fc1fd824f0b21) (w 0xc24404424f87fe 0x247c3c249538e56 0xd1e1a387d692d7 0x188a127c24f0561))) (q (q (w 0x3d45eb49878602 0x264e2548bba9317 0x25343a683491015 0x133454484ce929b) (w 0x267e1a08a1a899f 0x12862b384a10a51 0x57e0b1815f0f2d 0x15b62b682850b1d)) (q (w 0x1d6440a81d10e21 0x79c0934435886a 0x10745ac458f806e 0x13b24d5c51d0a42) (w 0x10ac39944ed87ea 0x8f4146442b8ac6 0x1cce063876a8ac7 0x1dae3d4842f15fd)))) (q (q (q (w 0x141c60789e713a5 0x263e159898e9367 0xddc4e1cb430ee1 0x1e0c3c486f30cea) (w 0x172c2e2878509a2 0x1df43ba890b0f0e 0x7fc59a838093a3 0xbe44b583030e46)) (q (w 0x1bba4e9c7850eda 0xd244e149e58872 0x263c3b789d313a2 0x172c3c185c50f0a) (w 0x276c3bc85d30eda 0x294c3a2890b0f0e 0x1de63bf877d0eea 0x19ac3178bbd033d))) (q (q (w 0x1dfc37c8b4106f6 0x2ee43d546f99006 0x100c2e781b5116a 0xce41aa86f911c2) (w 0x2c9440c85b50bfe 0x2224148829d0536 0x242c20385c30b9a 0x2c2c5ec86670d46)) (q (w 0x2214036857d0562 0x13d428184ff0a0e 0x1fac4cb888e8807 0x171420144079036) (w 0x15cc44645b59362 0xb7c09345cd87ba 0x2d243a642df825a 0x205c48546a3826e))))))) (q (q (q (q (q (q (w 0x1d4c48546f9901e 0x1b24d8c5070eb6 0x1a8c3fd49c380aa 0x1a740ce46a39682) (w 0x2746130806c8d3b 0x203a4e9c2971211 0x7f24f3c7530376 0xa4c03641fd885e)) (q (w 0xa6614c806c9413 0x1c0a14ac29500d9 0x1cd2507c7d9038a 0x2114409885f07fa) (w 0x23ec3c5874a87fb 0x1e142478722908b 0x284630a89d491f7 0x246c23d840b1161))) (q (q (w 0x22c631786a90c66 0x10e43e48947134d 0xe4c1c78574928f 0x165423c4a1b84c2) (w 0x1ff22cac68f0cae 0x1d643bd88150aca 0x287e0e68758943b 0x276251ec5390ae9)) (q (w 0x172c40c49d994a6 0xb161628a2e94d3 0xac2535c82513b5 0x2e2a4d4c57d1352) (w 0x154517829706a6 0x1e5a536c8170f7a 0x1202539c1ad0296 0x283c3b6434b8696)))) (q (q (q (w 0x1c1c15a8a368903 0xad2507c817101e 0x71437b870b0e2a 0x16ea507ca0f0382) (w 0x3dc0d545bb8b52 0x15c4454a3780f6 0x108e48c842280af 0x16742cc84391445)) (q (w 0x22243e288669447 0x226c4504a77909a 0x25744f84a7d8c46 0x1d724aec7430f0e) (w 0x253e3bf894f14ae 0xb2e17b85cf0595 0x1d6a462c8c51499 0x27c640b877d0376))) (q (q (w 0x6ee3cb81bb0d01 0x29365178a5d00a9 0x17b252bc5a70dbd 0x17b634b868f0cea) (w 0x19ac23a86d10c85 0x52c342447589ca 0x23cc3114a89829a 0xd0c12f8a589527)) (q (w 0x7ac58b434395ee 0x134448889a094b3 0x1dae0fc876a954f 0x2ae6167809f15fd) (w 0x37c4fc8bf511b1 0x224c3f688b5091e 0x221c4b685c50ba6 0xdcc43c88390f5a))))) (q (q (q (q (w 0x225427484eb0226 0x7c11b48d98ec2 0x1a3c32382f108f6 0x16bc335863b0cae) (w 0x123c4fd80df13f2 0x25b444987ed116a 0x21e43d685c50ba6 0x20741a4873f0132)) (q (w 0x19fa00fc895110e 0x20433f423782ba 0x276c5d8463b8106 0x156c4ed46479516) (w 0x2142279c3ef09e6 0x61c097455b8882 0x115e6038456830f 0x57431d8ad10cfd))) (q (q (w 0x115a561c7d100aa 0x1f440ef8a9f1626 0x29ee14e8a7a88af 0xa9440e806b11bd) (w 0xdd419c82f31686 0x35c43d8055145e 0xbce3e8825f0016 0xae0158025117d)) (q (w 0x19fc53780b3145d 0x2b1e3e8802b1076 0x21ec1a182f30f05 0x2b1c3e8802b1076) (w 0x264460d88be85e7 0x1f4456382f3009a 0xbc2179c88d0132 0x23fc60043438606)))) (q (q (q (w 0x293c60148ff978a 0x1f441bd866b0c5e 0x2b1e09a8345149f 0x2b1c568c29b1039) (w 0x1e0c44a81b50fa2 0x2b42563c8070ec2 0x193a568c7d106f6 0x17d4136804300b6)) (q (w 0xa74571404382e6 0x29ee53d87d08c9f 0x79c40e8ae31205 0x21ac2738a7b03d2) (w 0x125c1e541e78ec2 0x104c02d899b0ab2 0x7c019808d011e 0x27e433886211072))) (q (q (w 0x225440e873f0612 0x4e401a808e803f 0x1642bc806f0276 0x18842fa801f04e6) (w 0x19c42d686610dda 0x27e4361866b0cda 0x21e441c87ad0612 0x1cfc44a8807068a)) (q (w 0x1714443401f903a 0x1c6c0da801f1126 0x2b1c0f581f103de 0x123c3ef401f8ec2) (w 0x21443f684130067 0x17442e988930116 0x7c46c85c500b2 0x19ac34788870e7e)))))) (q (q (q (q (q (w 0x1c6c1bd86710c42 0x20740da81eb03de 0x1d841a28ac703e2 0x156a00fc895100e) (w 0x24bc242868b0ba2 0x134427484df0a52 0x1d8444a88791072 0x276c09e885c806b)) (q (w 0x12144cd852904e6 0x224c18487ab0b5a 0x17cc2bb8a4b1372 0x106c2058035133e) (w 0x1bb400f8417083e 0x19b444386610d1e 0x207438d837b0cd6 0x7ac0f881ef0e7e))) (q (q (w 0x6d441d887b1072 0x22544038345158e 0x201c56381e70ec2 0x984501401f912a) (w 0x1661aa889c806b 0x1e0c40e8339149d 0x1bfa02dc131036a 0x584146867f047a)) (q (w 0x16c0d3815d02ca 0x26ba02dc7d104c2 0x292440e406f898a 0x2b42047c7d10536) (w 0x79e19286610cd6 0x10a433986d710d5 0x174c3f6851b06fa 0x2b5c488888709a2)))) (q (q (q (w 0x207443d8417111a 0xa5c1488a970536 0x16e45bd41e98fa2 0x15f456f88871372) (w 0x7be41d887b111a 0x1f4414b8291152e 0x25440f481ee868b 0xa4414b881d152e)) (q (w 0x1f440f383390536 0x23e0478895063e 0x201c51782d700a9 0xc0404c837c83cf) (w 0xc7e32787d083df 0x134427389111129 0xa4440e8a971206 0x1f4418f829b052e))) (q (q (w 0x7a41a243cb911a 0xa4454b809906ca 0x224a0f4c7d1052e 0x1484578849512fe) (w 0x225431f86730d5e 0xc7c14d881d03d2 0xf2c3b084570e7e 0xd1628b80990fa2)) (q (w 0xf2e1a9814f00a9 0x28a445f84851449 0x225433f863b040e 0x2b7c45c8ac305b2) (w 0xbcc49f85170662 0x98416a8035103a 0xd63e883cb0ec2 0x57402d863b0361))))) (q (q (q (q (w 0xf2c01a8059149a 0xa5c148829d152e 0x223417987d10536 0xd41a28806806b) (w 0x1662e88850806b 0xfdc13883c70489 0x1b24045808d08b6 0x20e43d68ae3067a)) (q (w 0xb3414e871b10f2 0x18841488297152e 0x19ac1be8ad10c6a 0xd43c1819f0c5e) (w 0x2643e8829b103a 0x1f4414e871b00e2 0xd9a103c0350f06 0x148428f83c7002e))) (q (q (w 0x237c31086af011a 0x18fc1a086710ce6 0x4d43b081e9112a 0x26443c88390f5a) (w 0xa6c40e831f040e 0x1f4414e871b00e2 0x2a5c0f380350f06 0x81c09882970522)) (q (w 0x162c2aa40178fa2 0x5e00b888c806b 0x1cfa0f3c23d1661 0x18ec55a82ef01be) (w 0x248433587830cae 0xabc40e830106fa 0xcc445c829b0262 0x5c435809900aa)))) (q (q (q (w 0x7a63e8826105e6 0x24fc0d88083046d 0x4c402d8a270f06 0x16e17980990fa2) (w 0x16c5178a5b17dd 0x20740f7866b0c5e 0x224c3f681e9069a 0x9842e285d3052e)) (q (w 0x16e02c87d110f6 0x2d4406b81b30f05 0x1f4411a828905e2 0x7c60b891083d3) (w 0x21ac41d887b03ca 0xf2435c41ef802e 0xc2c08d85e10062 0x301c178873f091e))) (q (q (w 0x7bc018c1ad01ae 0xa34035837f0b62 0x16414e871b03d2 0x19ac32b862f00b6) (w 0xde43378629114e 0x1fb42e288930602 0x2a5c40e83390132 0x46e3e882970522)) (q (w 0x7a660587bb0ced 0x69c31d814b06da 0x21ac3e8883b10f6 0x26442a741a7802e) (w 0xa3411e855315de 0x4c45138783034e 0x16c02c883b0236 0xc041bc866b0c5e)))))))) (q (q (q (q (q (q (q (w 0x1fb43e885c51126 0x46e40e83390132 0x6bc0d3c1ef06d1 0x96400b886b0052) (w 0x94c04781310fa2 0x1c6a103c8070132 0x1d840388afd03f2 0xdfc0a2813510ba)) (q (w 0x20ec43d82070f06 0xde4335862f00b2 0x21ac2e288930602 0x207419c87ed002e) (w 0x46c129808f0262 0x81e02d88070132 0x5c43581e5034d 0xdfc03f871b0062))) (q (q (w 0x23c098820700d6 0x46c129825904c6 0x18bc32b88a70c52 0xc041bc866b0cde) (w 0x2643e885c51126 0xce402d880700b2 0xa6c2e987ed103a 0x7bc0d740318fa2)) (q (w 0x23c09881350f06 0x2643e88253050e 0x14942fb408f900e 0x244460587bb15be) (w 0x20ec43d801f0b8a 0xa4414b8a9700b6 0x1f4400b886b0062 0x46e2e281e8803f)))) (q (q (q (w 0x217409e85cd0979 0x14bc26889db0b1a 0x20ec43d88f70a56 0x2b4a0d3c01710d6) (w 0x37c1778119055e 0x18544f9873f0636 0x121423485e10aae 0x1fb44498301034e)) (q (w 0x201c02c85d30b8a 0x229c335869b0cae 0x2641bd866f0c52 0x23c14d881d12a2) (w 0xc41488297152e 0x21ac00f811b0ec2 0x21ec41d87d1002e 0x23dc529401f80b6))) (q (q (w 0x27ec06082ee811f 0x123c32b86290232 0x224c335866f01be 0x18fc3f6831b116a) (w 0x2a5c2e985c50682 0xa6c14b8291103a 0x2643e8811b112a 0xc402d880700b2)) (q (w 0x21ec00f82b50e7e 0xc641d801710d6 0x174c2e28071015d 0xad402c84730132) (w 0x7943c1883b10f6 0x7ec40e81f90e36 0x5c435801f0062 0x7fc5d74017911a))))) (q (q (q (q (w 0x4c41578a2e803f 0x5e00b88868063 0x1d3a02cc4f70a55 0x15fc250405b827a) (w 0x2754251897305f6 0x174424d87390e62 0x174439d40998e7a 0xe544f484b4815f)) (q (w 0xa7439340c18afa 0x52e0a58724834f 0x7a626984d5125d 0xf520d3c1a702a9) (w 0x123c42f41ef81ee 0x11ec23e84390e6a 0x1cdc06f8b2083f7 0x19dc5e982ce840f))) (q (q (w 0x13d41f08676846f 0x9662e58016848b 0x2ba138c54b1711 0x13d4487428981b6) (w 0xbee0ff8bb085e7 0x5145c9831d0345 0xa245a241a381d6 0xc2e0b189328513)) (q (w 0x15218dc5c3002d 0x9f458f431d9322 0xa5c1308a5b066a 0xcf643f8180863f) (w 0xd2443681f70ec5 0x19ac242837b0d92 0x1d04317812b024a 0x225c0e28701033e)))) (q (q (q (w 0xb6414d8adf103e 0x1fbc32989bd1746 0xabc13085cb067a 0x222438e87850056) (w 0x1a14041807d0042 0x4c4035832b0172 0x227a05cc31f009a 0x2faa195c81f038a)) (q (w 0xa6c195433d8106 0x4c4035829d0e3a 0x98405c83310672 0x223c18f833d0f0a) (w 0x27c40da84f08173 0x12aa18fc7211226 0xcae3ba8a8b0ef2 0x2b8219eca011225))) (q (q (w 0x104425e434581d6 0xd9e0d3872c869b 0x1b4543829b1035 0x1b21b6c06d053a) (w 0x70437b437f917e 0x71439143c78df6 0x1b21e3c3c703ae 0x174c40c43c9939a)) (q (w 0xf8645287468797 0xc8a208c8b71631 0xfa220dc1450682 0x2b3c18e83ff02b6) (w 0xafc56f866700ae 0x15414b8bef04e2 0x21cc19c82910662 0x71438b405584c2)))))) (q (q (q (q (q (w 0x1b402a829d06f6 0x26a202ac673110a 0x244447184fd0cce 0xdec44583390afa) (w 0x1c5c5a781c50c7e 0xa7414b8291129e 0x200c442819700da 0x104c20689fe80af)) (q (w 0x37424588b10342 0x1442e4888881bb 0x15a18ec06d0476 0xbdc35982bb0cea) (w 0x2d3c210830d14ee 0xa4414e82970e2e 0x1724444805101fa 0x219c06e873b00da))) (q (q (w 0x15e433831d109a 0x5a06ec449002d 0xafc00b42bb8b9e 0xc7629b8016857f) (w 0x5a1f4c5930a75 0x168c00b43ff8b42 0x11262d28016883f 0x1142164c5930591)) (q (w 0x164c22744518b26 0x115e2c985d6889f 0x26da163c593058d 0x164c33344698b26) (w 0x12562d9801688e7 0x1622250c59309b5 0x164c21d44a38b26 0xfb62c983ec8877)))) (q (q (q (w 0x29c221fc593087d 0x164c53a44b58b26 0x130e2c984c289a7 0x220a26ac5931595) (w 0x164c27c44db8b26 0x99e2c9826689d3 0x302a278c59309f5 0xb0c00b44f98b26)) (q (w 0x11862c984608587 0x2e8a27dc5931455 0x164c60b451b8b26 0x14de2c989bc8a4b) (w 0x214a1bac59306e9 0x164c267453b8b26 0xd2e1a58016899f 0x5a2a7ca69002d))) (q (q (w 0x164c3d24017858a 0x46e2c9811a858b 0x12aa103c593040d 0x76c5e444ab94d6) (w 0x14e44e688848ab3 0x2b140b280030ba2 0x85c4e686988ab7 0x156c0ae816102ca)) (q (w 0x286c1ba80168af3 0x15e42ad869904c2 0x266452e457f85d2 0x6142e8847315b2) (w 0x14e44e645898bc6 0x22e453f829b0b12 0x14e62bf8579066e 0x14e42bfc5d11109))))) (q (q (q (q (w 0x14e4130857e8a73 0xc044b2453992d2 0x16262ea89228aff 0x14c2e98be31109) (w 0x15e42ad85390b12 0x24fc04089288a73 0x14e62bc85391192 0x17e22adc8fd0db1)) (q (w 0x15e6001808104c6 0x240a2c4c14d1279 0x195c59b45938842 0x168e40285a18cd6) (w 0x180c300858505cd 0x76c0d342e78462 0x16963ea87a28b0b 0x25a20acca9102b1))) (q (q (w 0xc622d8c4830986 0x12ca147c551051e 0x2ea449144b38a06 0x1ca43818ab71542) (w 0x212438145b38eda 0x131c22f843a8b73 0x7c40f588b48877 0x1e2427685f083e3)) (q (w 0x1014069445f8b52 0x179c14144058756 0xe9424d846b021e 0x14b401481ad080a) (w 0x7940a884f70c3a 0xa0e14f830e8053 0x1f8a235c3630702 0x299c485874b039e)))) (q (q (q (w 0x2fca263c7dd0fce 0x6dc381876d003a 0x1f8c283874b0396 0x131e39484c70aba) (w 0xc3c1c0835f15f5 0x2a2c485429f853e 0xa7c38181d30fc6 0x131c0da87dd0fce)) (q (w 0x7442dc87e286bf 0x13b63ee87e703aa 0x131c276835f0fb1 0xc5414787b886bf) (w 0x1f6450b869f062e 0x131c0e381dd0eda 0xd7c3a585070fc6 0xc565b58a90851f))) (q (q (w 0x6ac051805f1521 0x1fc2168177062f 0x1f74533803d00da 0x11ac3ec41778fce) (w 0x1c0c0bb842d97f2 0xd7c3a58507051e 0x10b20bbc1b5098e 0x1f743f38849036a)) (q (w 0x28143bb8922851f 0x6bc048807700f6 0xd7e55b8a048123 0x92c17040918122) (w 0x2a442c781250c02 0x17c502817902fe 0x24414f80a3062e 0x1dc03d81588123))))))) (q (q (q (q (q (q (w 0x63c2a840918122 0xdc01d8a050322 0x5dc0da828f0122 0x13b414f87d88123) (w 0x2460da80910e96 0x1db40acc6070fc5 0x5dc3a581b7039e 0x2bea0bfc0910e52)) (q (w 0x63e1b18a170676 0x63c3ec81db02b1 0x5fc048872902ee 0xd8c4d9860082b3) (w 0x7043f187d90f52 0x5fc0ac876d0386 0x1f743f380910e52 0x2afa048c177036a))) (q (q (w 0x14ac1c089f30246 0x71c1b187290fc6 0x1f9c3b68481037e 0x1c0c0bb81b50fba) (w 0x7460a41238122 0x2d0c3ec81dd0fc6 0x48e04887030246 0x1ca43f182fb0fb1)) (q (w 0x1d2c0e581d303a2 0x5dc04887030246 0x28ea048c7dd0fce 0x742984123803a) (w 0x1db40dc8703084a 0x48e3a581b50246 0x2de20acc31315f5 0x1d2c09187e303a6)))) (q (q (q (w 0x1f8c4f989e08247 0x1c0c0e581d30e52 0x1d2c3ee87e70556 0x7f438141778246) (w 0x6f40dc87290fc6 0x48c0bb876d036e 0x48e3a587dd0fce 0x73c0e981bd0b65)) (q (w 0x2440da87e30a1e 0x2be20bbc74b0246 0x93401f81890626 0x6d43ee87e7094e) (w 0x2a440b1851301ee 0x1c0c0e58729156a 0x2440bb89010556 0x14ba0bfc74b0246))) (q (q (w 0x5dc0bf8189803a 0x6240bb417f836a 0x3dc4784189836a 0x12dc566846701e2) (w 0x5fc12680950122 0x1f9c3ee8189094e 0xaac38181cb0e52 0x6d43a5812302ee)) (q (w 0x48c32387e08247 0x1f9c3ee81b502ee 0xaac38181cb0e52 0x10bc29741238e96) (w 0x1d2c0dc8b7882ef 0x5da091c1230eda 0x74438181b5003a 0x48c3ec81d50fc6))))) (q (q (q (q (w 0x11bc3aa41238e96 0x61c2984177874a 0x2fe4456417f93e6 0x6d40928a91030f) (w 0xc5c5fc87d88313 0x624066817915f6 0x28c032805f02fe 0x48c0da87dd0fce)) (q (w 0x6261ae8afa82ff 0x1f645fc85191521 0x494253809d0312 0x6d43ee87e7025e) (w 0xd7c510409d8246 0x33457d87d917f2 0x1f9c0bf8af5013a 0x248a04ec1230fba))) (q (q (w 0x4ba03dc07700f6 0x2fe20bfc1b5003a 0x2bec3ec818995ea 0x33409187dd0fce) (w 0x5fc063807b0246 0x154204ec123013a 0x248a0bfc24b05ba 0x49c0638179146e)) (q (w 0x17c00e81b51522 0xc3c3ec81890246 0x48c3ee87e700c6 0x5fc0ca4179813a) (w 0x1f9c2158501044e 0x62609181b50fba 0xdcc0c4831517f1 0x27408f81790246)))) (q (q (q (w 0x2f84113817e8313 0x248c5fc80b30856 0x6d43ee87e71522 0x5643ec811f0246) (w 0x1ee2059c09d02f2 0x301401280b300f2 0x1f9c0ac87d90312 0x5e404e81b50fba)) (q (w 0x2b540d88bf880f3 0x5e43ee87e70146 0x6d403c8127019e 0xc62059c123003a) (w 0x1ec5fc842b0496 0x1f743f383730166 0x49c06382df013a 0x48c00e81b500f2))) (q (q (w 0x1f64141809c80f3 0x1ee049807980f2 0x2bd2049c2dd0631 0x2763f381230fba) (w 0x1f645fc8a05035d 0xdc09181b51132 0x27403d80790076 0x4745b18a908167)) (q (w 0x48c0da8a050356 0x2cc03d8079006e 0x1ee203cc09d030e 0x6d41c088990526) (w 0x9fc0ca407b8246 0x6d403d830f06c2 0xad43f1407b8246 0x2ce3ec81dd013b)))))) (q (q (q (q (q (w 0x48c3ee87e700f6 0x2ca03dc0790e06 0x1c0c09187dd0fce 0xa8418740b380f2) (w 0xad421883d7025e 0x2cc03c8123036a 0x10043f387dd094e 0x141400f411d80f6)) (q (w 0x47e58987b8803f 0x1f8c0e3876d036a 0x1ec059811d003e 0x1c0c3f387dd0246) (w 0x74093412f80f2 0x2a4449181b10042 0x71c3b68581025e 0x2cc08e801f0fc6))) (q (q (w 0x6d43ee87e700f6 0x7e03c87030246 0x248c0da8a9f0f71 0x47c091801f018e) (w 0x27200fc123036a 0x1f9c00f876d038e 0x48c03c87030fba 0x1e6047852a803f)) (q (w 0x1c0c3f1801d0b7d 0x7040eb81db0eda 0x1ca409187dd0fce 0x1f9c03c407b803e) (w 0x6d409180798fba 0x7645bc408f803a 0x1ec3ec808f0fc6 0x1e200fc01f0e52)))) (q (q (q (w 0x22d203cc01d03ca 0x250c3ec837d0b8a 0xad43f4801d003e 0x1f4a03dc7e70fba) (w 0x13dc2e287e115ce 0x1d1c317866b00f6 0x1ca4531821f0c1e 0x7c3ee87e7056a)) (q (w 0x28043e187030fd2 0x17c203cc0790eda 0x18fa03dc66d0dda 0x1e40c6408f8cd6) (w 0x2ce45a8810813b 0x306208eca010869 0x1be44d8800903a2 0x1cc208fc5030756))) (q (q (w 0x48e4078753039a 0x4be37285e1111d 0x4f4373833f05c9 0x216c3af881b100a) (w 0x16e02d8812827b 0x5661808a450bb9 0x5e61778b6105d9 0x240078be91059)) (q (w 0x61e009899282ff 0x5520c4cb4306cd 0x109c1f641559402 0x63e40b880f1036) (w 0x15620aac50702a9 0x205c40a83ab031e 0x6245a18155101e 0x142c27e85090a0e))))) (q (q (q (q (w 0x2dac3ea879682ab 0x2c4c0364189957a 0x63c55e85a4831f 0x76c50f4191836a) (w 0x6545878814832b 0xc43de419586ce 0x251417784bb1036 0x1a5c34887f30cbe)) (q (w 0x302445a878f128e 0x1c3421c83cb0122 0x2fcc24284af13aa 0x1be446a81cb0e0e) (w 0x17ac40b874f0e5a 0x145c091872109a2 0x5540ca84f50a06 0x1ce40e6875a8063))) (q (q (w 0x6f603f87488123 0x1a4051804b035d 0x6f40e687268097 0x2b540da804b00fe) (w 0x1c840488c1107b6 0x242c3e681950246 0x13fc28180310122 0x2d0c0aa8123032a)) (q (w 0x2d340e98b908063 0x1a65a184348097 0x2aac5a681d11721 0x3c40be81ac8123) (w 0x6f6545811e82ab 0xc40da80910456 0x70e5a1806909fe 0x13fc5a182310379)))) (q (q (q (w 0x6d401880690386 0x8b40aa8222837b 0x70e00281ee82ab 0xf5407c85b5044d) (w 0x21c0e181550016 0xe6425888e107ae 0x6f4116822f023e 0x13fc01881b51686)) (q (w 0x2d0c489403180d2 0x25243e440318062 0x7443b140698872 0x2ab43d140878e3a) (w 0xb1a08fc0810106 0x16a4377415585ae 0x225c25f880a837b 0x2d1a0e1c7f10e86))) (q (q (w 0x12242f241cf852e 0x7660b084d283a7 0x1e5a0f7c3bf0f2d 0x7f600a87a303ba) (w 0x21a2111c6d70da5 0x20c2b142279472 0xbfc4518696845b 0x2f3c40a87e3040e)) (q (w 0x1c3a103c737043e 0x1484210840b0f96 0x19ac339868f0d5e 0x2684436424d86fa) (w 0x22e414585c084ff 0xd54484428382ba 0xa2e0ec86990506 0x15240ae8a5b1651))))))))) (q (q (q (q (q (q (q (q (w 0x98450d87b30422 0x8e411e85530516 0x266211cc5d303b2 0x98445c829706b2) (w 0x85c54d89cc8517 0x286c116828b042a 0x8562e981d904c2 0x1a62145c15d0d31)) (q (w 0xa3e1aa8333057a 0x764041828b13a6 0xd544e942938ba6 0xa5c119429f842a) (w 0xb401a42a19262 0xccc16d828f0bfe 0xeda016c3e90366 0x134430182e70b16))) (q (q (w 0x19ac21c869b0976 0x24180837d10b6 0x4c40b2828b1036 0xa841f48b43005a) (w 0x85414981d9053e 0x174c10f823900a6 0x3dc14e87cc805b 0x6c40a7828b1036)) (q (w 0x174c0ec81b5035e 0xd4016888e806b 0x2d0c2e282150526 0x28b4560402d80da) (w 0x2abc49d891711de 0xcd445c80b9006b 0xb414380830b8a 0x29b44e941d98536)))) (q (q (q (w 0x22d42658207049a 0x7940ef818515d6 0xb1405a81ad036a 0x296c19b837506e2) (w 0x57401a40b5843e 0x174c2e280b9016a 0x1fc041829b005a 0x84201ac28703b2)) (q (w 0x19e4526822d02ba 0x203c40d8261117e 0x29e450d828a80ff 0x5740b0832d045a) (w 0x16f44958460816b 0x1bb43c481ed10b6 0x223c448837b0cda 0xd4c16b807f145e))) (q (q (w 0x6bc0da81b30672 0x231439c407f816a 0x2aac26d8b1f0466 0x61415289d2830b) (w 0x1fc1b8811503be 0xce405a81af036a 0x2d633a837680ff 0x1cf424289e1044d)) (q (w 0x223c2d48b190bbe 0x45405a86e4822b 0x196c3c4411589a2 0x206c3f5897d022a) (w 0x84208ac88f1122 0x22fc1328283045a 0x87a0c2c2611436 0x45603f8185022a))))) (q (q (q (q (w 0x8f40c282830d31 0x21a4113869283b3 0x77c0f5895f10b6 0x43c56480d7036a) (w 0x97c49f81611266 0x43e0c2821f03b2 0x229c23e83ad0bb9 0xdf4335866f0d1e)) (q (w 0x81e35588b483b3 0x10cc21c89ef10b5 0xfa40da81a503b2 0x6cc0d7820701ae) (w 0x206c2d48955029e 0xa3412f888f1122 0x4540c2821f021e 0xb414d803500fe))) (q (q (w 0xb603685d30b8a 0xd64a689cf1041 0x246203fc09502f9 0x17145a7409589ea) (w 0x43e117822b0462 0x8ac11885d3169d 0xd044684115845e 0x94c40082b3119a)) (q (w 0x21dc5c785710f66 0x2d0c12c8aab055a 0x151408a87e710e6 0x8bc11587b7021e) (w 0x151c2c8842f0462 0x2bb443b41158a92 0x5f62a483a70a8a 0x5f204ac115012a)))) (q (q (q (w 0x8c45a1836909fa 0x15242a585ff045e 0x1ecc03641159232 0x151408a887702fb) (w 0xaac21841158a92 0x136c4578b8f102e 0xe9c1d182590ba6 0x8ac11782310f3a)) (q (w 0x15242a38591082e 0x174404a886510fe 0x43e08a810f10e6 0x21dc3be804f0b3d) (w 0xa6c38a804b038e 0x8bc11582310556 0x12e04a8865105e 0x2adc5b581a90d4d))) (q (q (w 0x1d6c39c8b4d012e 0x3cc51481db03ba 0x1e742c8804b1556 0x25443285490a8e) (w 0x8bc11581150f6e 0x17142e8810f0462 0x13dc487404b90e6 0x7e402c404f82d6)) (q (w 0x2565f487a280b3 0xd601a894d0fe5 0xcd204bc1df1625 0x3ce025834f03ea) (w 0x1daa087c45112d1 0x12c1d541158096 0x616025890a82d7 0x249a0d2c04b0951)))))) (q (q (q (q (q (w 0x12c4ea41a98096 0x7660258972838f 0x42103c04b13e5 0x12c00640118096) (w 0x1e0258006801b 0xb3a108c04b0f75 0x12c35242158096 0x8b602584ee8457)) (q (w 0x1b82117c04b14cd 0x12c56a42318096 0x9360258adc8473 0x2a6212fc04b1565) (w 0x12c59342658096 0xa2e0258b828507 0x1da2147c04b167d 0x12c4ed42938096))) (q (q (w 0xa8602586e8853f 0x109a155c04b14a5 0x12c11942ad8096 0xb160258c0c8467) (w 0x2cba163c04b0ced 0x12c29242cf8096 0xad602582b485af 0x24e216dc04b15fd)) (q (w 0x12c49242e18096 0xbee025884885db 0x27a13bc04b04ed 0x12c0c0409f8096) (w 0x7d602581f48303 0x2152187c04b15f9 0x12c50843138096 0xc5e0258bee862b)))) (q (q (q (w 0x2762127c04b049d 0x12c32343358096 0xd3e02584f28677 0xfba1aec04b1571) (w 0x12c11b435f8096 0xd8602584aa846f 0x912195c04b0655 0x12c08d42458096)) (q (w 0xd8e025879a8237 0xa21b9c04b0809 0x12c0bb40298096 0x61e025818682ef) (w 0x8b2025c04b0ad1 0xe6c1d2839f0556 0xd0e06f834286ef 0x29921c0c6371481))) (q (q (w 0x1ae21ccc3890716 0xa6c40643a38486 0xa7438441c98392 0x208c0508071074b) (w 0xeae2e88822874f 0x1c40df80a18142 0xad4397829d0e12 0xeb61c48383070a)) (q (w 0xe1403881b90141 0xeb43a883a50712 0xe241c589a48143 0x7242e883a68373) (w 0xe241c280a11056 0x13444d340a18f7e 0xcec4f08751104e 0xe241c181eb056a))))) (q (q (q (q (w 0x12242e2883c8393 0x37c39781c91056 0xe1423b8b57090a 0x1a5405087730712) (w 0x9640dc86d30d42 0x12cc25a41b98756 0xe64420857d0422 0x121423b86910d9e)) (q (w 0x20f41c48383070a 0x75441541c99046 0x13a427a89970ea2 0x78c34b88270cea) (w 0xe241c3838508ee 0x203441185c5107a 0x1fd412c85d11686 0x46a0dcc4d10372))) (q (q (w 0x1224397882b03d6 0x271208dc383091e 0x6e4347899d0db6 0x2034180811b08ee) (w 0x20f41c483851686 0x9642e888230b8a 0x46e41a80a10ee6 0x134419d84b9104d)) (q (w 0x122441589e103d6 0x1cbc34a86a108ee 0x21041cc81bd0da6 0x20f441181c90236) (w 0xe1c1c285c50ba2 0x96441a83890706 0x28641880a10ee6 0xe8427a83950499)))) (q (q (q (w 0x1f6c2e988308237 0x50c0cf40a18142 0xe6c08a407380e6 0x6e65f887168287) (w 0xcc20e4c8a5033d 0x29e403641d588da 0x22fc152824083c7 0xbd617a82c88483)) (q (w 0xa9455d8a5b0465 0x111406542a584c2 0x1c1c0df87708197 0x1cc20dfc3c70e5a) (w 0x5fa1c1c7751606 0x77438543858026 0x21a21c3c82d101e 0x544187438986da))) (q (q (w 0xe564d489108717 0xa5c301827d0515 0x148213ecb7f1222 0x139c2a6428b8916) (w 0x1cc07081e88733 0x93e1ca824e83d3 0x289c03581310549 0x94409443a58f16)) (q (w 0x31c25281f71776 0x9d4308857a84a3 0x2a400c83f1008e 0x239425e81730bea) (w 0x1a6c31586ed033a 0x137c335866d0c5e 0x70427240478142 0x11ea054c2ff01b6))))))) (q (q (q (q (q (q (w 0xe9e205840d1702 0x1b21d5c5a10dcd 0xf4c24143ad941a 0xefe25288ed0a46) (w 0x188a0f0c1e116cd 0x2af21e9c4d711ea 0x226c3c543d5836a 0xa9403643ef92e2)) (q (w 0xfc61d2806c854b 0x7a650a80a103d1 0x1832200c0a1090d 0x28400044058142) (w 0x109605086108003 0x1e62213c0a10c25 0x2841cb442b8142 0x10b6050867a872f))) (q (q (w 0x1a0a218c0a1125d 0x28430544458142 0x11ae0508a4288a3 0x1b12236c0a11335) (w 0x2845ac446f8142 0x38605080e088ef 0x26aa0a3c0a1028d 0x28422f447b8142)) (q (w 0x117e0cb86a28143 0x1612122c2f30489 0x43c22644818a2e 0x46e179811a821f) (w 0xd7a189c2f30625 0x283c489435f86c6 0x139c36143639176 0xde417787d8889b)))) (q (q (q (w 0x11f434b86750cbe 0x120e03e806c88fb 0x2982243c23b00d9 0x7743e0448b8602) (w 0xcea044c089160e 0xa1c12f433b83d6 0xbe44c0425f8006 0x2fea253c3790646)) (q (w 0x129c19c80350236 0x18c431786630cd6 0x1dfc5a1895b033e 0x266444544a99006) (w 0x129a255c341050e 0x18c431786630cd6 0xb7401344a7833e 0x11944ce819306d6))) (q (q (w 0x4c4265844f08d2 0x12a427b84ab094e 0x19c3bf880306c6 0x97c23982eb0522) (w 0x17242ea88190006 0x1401285d30476 0x1ac03e80830576 0x1a013cb430012)) (q (w 0xa4414b818103aa 0x9401382610476 0xb2c1258232804b 0x19e2c683fa804f) (w 0x1f61ed83cf005d 0x222a0c9c52f0ac2 0x75640c8803133e 0x1f45a1824d09a2))))) (q (q (q (q (w 0xe7c1d08aed0aee 0x19c0c981b50012 0x17242ea85d308e6 0x8ec01288bf0576) (w 0x19c0208a8c80cf 0xc4df80270452 0x142ea85d3053a 0x19e11d8025117e)) (q (w 0x2064401895b13f9 0x97e489803500fb 0x2d0c03382b5156a 0x174c14e82530012) (w 0x9411d828d117e 0xc4df8027072a 0x1415d85d308e6 0x19e11d8025117e))) (q (q (w 0x159a130c4f51221 0x14a421d856b07a2 0xad419d825e8597 0x10a41dc802f0082) (w 0x94c0048b430596 0x174c14e8229051a 0x19c13085d50b92 0x1400189bf004e)) (q (w 0xaec11d8025117e 0xbdc16c8038805f 0x8ec004830d040e 0x15bc2bb81d48073) (w 0x80c0da81b3098a 0xa7c27b80390326 0x98401784d1013e 0x17242ea8067087e)))) (q (q (q (w 0xa7415d85d308e6 0x240028b43004e 0x9400188bf137e 0x104440440278476) (w 0x1cac40585c912a6 0x174c444402f8d96 0x10cc27b84ca8073 0x2c6452f895d0eca)) (q (w 0x1f3c2e98bb88083 0xe402087430682 0x35c0ce8a070262 0x2c643c340418d96) (w 0x1b2c02087230f0a 0x18bc34788a70b92 0xbc1be866b0cde 0x9c083810d01fa))) (q (q (w 0xbe11d8025117e 0xe418485d30e75 0x9c07e802f0b92 0x6fa017cb430796) (w 0x41c5a1802f053a 0x8ca013c02701fa 0x174c2018b951222 0x22fc00189bf004e)) (q (w 0xe15d823b004a 0x9619080490645 0x1472013c2e506f5 0x1a3c35784791392) (w 0x2f3a017c66b0ce6 0xa7408985170536 0x2d9400a404180da 0x22ec0da8097153e)))))) (q (q (q (q (q (w 0x10e43e34049886a 0x19e299831d1726 0x1041b3804900d9 0x29ca024c5171686) (w 0x1ef404b809f953e 0x3f621a88bb036a 0x3c43cb80970f79 0x1240ee80fd01ee)) (q (w 0x2d0c1b388bb086a 0x10650080410a2e 0x3ac03384130345 0x1b2024c31d0a66) (w 0x15ba033c1b516ce 0xe342aa82690b16 0x84c10b8285071e 0x9ec13540f7850e))) (q (q (w 0x84c1c7821701ee 0x85c46d869881ef 0x1a6207ec213071e 0x1bb42f785771182) (w 0x20fc51385a90c62 0x17442e2825911d2 0xbb41938730821b 0x4340da89e7036e)) (q (w 0x56c26885150d02 0x27044878131065a 0x174c491839b073a 0x295433480fd120a) (w 0x84c1c7839101ee 0x4c4079817e821b 0x1a434987310d02 0x3ac24481bd13da)))) (q (q (q (w 0x964474883f0872 0x1e8c26b85d10b8a 0x174c49180f70426 0x3f4482810d0f3e) (w 0x3cc340417f832e 0x7d20c9c131026e 0x12142958acd06a2 0xe740ff819300d2)) (q (w 0x1cc407580f70736 0x20fc3cf8439037a 0x24142e888e90b8a 0x84c2e9892301fa) (w 0x714217870a80d3 0x4a20c9c4390d3a 0xccc26a82c905b2 0x1c2c0e286c30672))) (q (q (w 0x14bc0c98131085e 0x22f43e441938b52 0x1a040fb8193090a 0x1a43cb89a30d8e) (w 0x3ac2d481bd0e62 0x23a4088883f0872 0x3dc10985d10b8a 0x4343cf80fd120a)) (q (w 0x174c491817f032e 0xbe450c89a280d3 0x1f2434786db0bbe 0x1cc40fb852b090a) (w 0x10e407585a9037a 0x17442e288e9107e 0x1a426884df0d02 0x1e7c07e890502fe))))) (q (q (q (q (w 0x84c07b8259021a 0x17b2034c5d31246 0x268c3e4810500ce 0x3cc06b81210f2e) (w 0x137c340891711f2 0x6f439881eb09a2 0x23a421c85c5107e 0x19e24289230ba2)) (q (w 0x1bb42f789df106d 0x8fc4694105871e 0x155c4d180d70aaa 0x1a442ed85df0f92) (w 0x121403381050dba 0x20fc2d4838d042e 0x248c2e888e90b8a 0x17744dd82f080cf))) (q (q (w 0x35c36e86591346 0x53c47c810501e6 0x19c2958acd09a2 0xe741c6821703d6) (w 0x20fc0de87310b52 0x23a43cf84390b8a 0x19e49189050ba2 0x20fc03381d30f45)) (q (w 0x1e7c2e885c511d2 0x9640348775120a 0x174c07b8213021a 0x2702033c67d01fa) (w 0x13f45a5404f809e 0x98c5c24069921e 0x3de2be878081e7 0x222a06dc0db1425)))) (q (q (q (w 0xc0c06d40fd9782 0x416335840681b7 0x102206dc2b301b5 0x2164127810d81fa) (w 0x233c4b8411188e6 0x1abc0f44121936a 0x135c3da88810c32 0x103407081a082ff)) (q (w 0x1abc5ff851f0862 0x19cc1be41938c32 0x135c488880a8347 0x8bc17341b789a2) (w 0x114407741d386ca 0x1cc46188a100ea 0x3fc01b82de81df 0x20e041806c83ab))) (q (q (w 0x34e24d82a101a5 0x7762e88a3d1109 0x18f20f4c377038d 0x14e403641f584de) (w 0x7fe2e8867c83ef 0x42404181b50361 0x1c1c0e5874e8213 0x50c0df41b18f9a)) (q (w 0x120c0514143838e 0x175418c40a380ca 0x75409685c70496 0x3fc5a181b5006e) (w 0x4b429788ba825b 0x4b60848b43036a 0x6d4096852f0775 0x219a096c1091686)))))))) (q (q (q (q (q (q (w 0xdc05141d597ce 0x12940d281491176 0x4240048b43036a 0x240a140a3825a) (w 0x28c39083bb025a 0x14aa051c1091686 0x22ec48984a50556 0x245a181b5037e)) (q (w 0x4b605183d70212 0xdc1dd81150e41 0x4240048b43025a 0x4b608a81be806f) (w 0x245a181438e42 0x43c1da42138212 0x33c29584f70556 0x3fc0938009000a))) (q (q (w 0xdc0da8213094a 0x43c06a852a821f 0x3fc25282df024e 0xdc00281b50426) (w 0x49c06782ac81ab 0xeec01b81b501fe 0x42406a88bb0292 0xde05180091686)) (q (w 0x22ec01b849f0559 0x42405180d50776 0x2e7a01bcb430012 0x129402c40a39686) (w 0x7140e08015015e 0xdc5a187970cd2 0x13dc0da897680b3 0x164007812d0146)))) (q (q (q (w 0xd8202cc0a31686 0x2d0c3908913001e 0x33c0dd8668819f 0x28c01b8b4300b2) (w 0x4c5a1831e80b3 0x14ac25281be819f 0x4c06784f7022a 0x2d0c0da80a300b2)) (q (w 0xe3c014852a80b3 0xd72067c4f70992 0x2d0c09181b513c6 0xf943e6879681ab) (w 0x126c0e3804b058a 0x48c4a0803701aa 0x6b407d810b019e 0xeb2025cb43036a))) (q (q (w 0x73400a80af1502 0x5440af868103a2 0xdc5a1804b02c6 0x852025c1b51282) (w 0x3741c881b50986 0x2a040d640cf8096 0x250401b8681039a 0x2ea43e640d5836a)) (q (w 0x3560da80d511ce 0x2bc0e58ba90e0d 0x3543a7879711ce 0x6d44a080371686) (w 0x18741b9833481ab 0x1bd206ec8e709ee 0x37406a40ff81f6 0x12c1c88443019e))))) (q (q (q (q (w 0x2a0437a404b836a 0x1e8c3cb81db06ce 0x6d44a080371686 0x2f3a067c0590096) (w 0x33c07f81b51752 0x33e02c804b1686 0x6ac03b81ef0f45 0x33c0ca843501f6)) (q (w 0x6d44a080371686 0x260a03bc0590096 0x1dc0b1815103de 0x6d402c89410096) (w 0x10d2025c0371686 0x2d0c0ca80fb075a 0x2d7203bc19100b3 0xeb45a180fb0902))) (q (q (w 0x33c2408188819f 0x1dc02c8b43036a 0x7f203bc05916d6 0x2eb45a1803707aa) (w 0x2d0c5e780fb036a 0x2ba02cc05900ee 0x6d416d40778362 0x53403080d2819f)) (q (w 0x259c3cb4061894a 0x14c4252809900c2 0x2d0c0da8505157a 0x6c404c4061806e) (w 0x1da04ccb43094a 0x26429740779686 0x1840674099836a 0x3c0ff40618132)))) (q (q (q (w 0x6d404c8abd00c2 0x12944b14061806e 0x1c2c0eb80af1502 0x2665a1800f101e) (w 0x12944b0807f01c5 0x8840eb80af1502 0x2d0c3cb8015044a 0x6d455e8099006e)) (q (w 0x18603081b5031e 0x5bc05d80b1077d 0x3ec07181ad009a 0xdc0da806100ee) (w 0x12e50080590096 0x3d45dd825115e5 0x1362528037036a 0x19a400a81c50f2d))) (q (q (w 0x5400782b4802b 0x6fc4898037009a 0x2e7c5a1804b085e 0x50a02ccb430096) (w 0x6d457240618706 0x16602c8a3480ef 0x32020c0411029 0x1645cf400d8552)) (q (w 0x2e7a03fcb430096 0x12c5a1807f094a 0x1c840f4805880ff 0x12c03f83bb0706) (w 0x62a025cb43036a 0x96a02cc0cd06a6 0xd5c399809502ae 0x12c01b81b500c6)))))) (q (q (q (q (q (w 0x2d0c45d81490776 0x2d0c45d800d00c7 0x1fe0808310801b 0x5240ab80590019) (w 0x2d0c0da804b0776 0xec125898a801b 0x2540a980590022 0x12c01b81b5001a)) (q (w 0x2d0c45d81490776 0xaf4065400d80c6 0x7cc01d816b0022 0x61c0a980f5018e) (w 0x17c0328095034a 0x22ec1c28063001a 0x2d0c0da83bb0292 0x14ba006c04b006e))) (q (q (w 0x25a2008c4a50136 0x211c58080670a36 0x6d40328011030e 0xd4c00684a5006e) (w 0xe3c0ee40118096 0x443998067044a 0x12c01b81b506a6 0x1664f387748023)) (q (w 0x25bc29583bd0b61 0x12c01b81b50ba2 0x32416f8129007a 0x4402c822501ea) (w 0x129401b8b43036a 0x60c0dd4011801a 0xf603382c906ea 0x4c07a81770471)))) (q (q (q (w 0x14bc18c8779007a 0x25a42e388250a56 0xdc5a181b50baa 0x4400684a50096) (w 0x3d4233823880bf 0x14bc3bc803d0026 0x2d0c4b488250a56 0xec008804b006e)) (q (w 0x34252805f00fe 0x1342974011836a 0x12940088913002a 0x3401b8b43036a) (w 0x460068b4300c2 0x3c00681130285 0x2ba00acb430022 0x10bc006801500ee))) (q (q (w 0x17541ba400d801a 0x55c005835b12d2 0x12c008800d1226 0x3602581f71686) (w 0x213a008c0430649 0x562e885c51472 0xa2a01bc5a90dbd 0x90c29f403b8d5e)) (q (w 0x24243228805150a 0x10b44e586bf172a 0x16a41e183f31122 0x17842d585210b4e) (w 0x195c45386af0bbe 0x21d4335866f0ce6 0xba4203836d09a2 0xf65a1836d0bb2))))) (q (q (q (q (w 0x1f3a021c4170f55 0x11c43e4404b8682 0x102c01d865c809b 0x27da01dc49d166e) (w 0x17e24e82b30826 0x682030ca93177d 0x18e458834516e6 0x185c48d848b08f1)) (q (w 0x10943244065914e 0x1fe403187f280ef 0x3ac031407f81d6 0xe9c3e24063843e) (w 0x4dc34e4095868a 0x26e45283a48133 0x15d2057c9111551 0x4e009838f00ce))) (q (q (w 0x19e3f489eb0e2d 0x2e92004c0090025 0x2ddc3a5401381d6 0x26205dc09d0fc2) (w 0x1fbc3b18b2b01d6 0x2ec20985268133 0x18e434a86a1108a 0x16a42cb86d50da6)) (q (w 0x1d2a05dc4390132 0x137c5b884010026 0x2c544a5401389ba 0x14f429a86b50026) (w 0x26405d845f006a 0xf8438240138872 0x48404e874a8133 0x1c5a05dc3410c12)))) (q (q (q (w 0x31e03681c5053a 0x1b32004c00f0011 0x27d438e400f840a 0x632064c8090f0a) (w 0xe4c00440cb81d6 0x15602a88188013 0x2c92066c29d11b9 0x26d2067c90d135e)) (q (w 0x207c3f788970682 0x35642182b481a7 0xad439a40dd8512 0x20a40cb80d90382) (w 0x9fc20440d99026 0x12440c940e390da 0x1abc28e849900e6 0x19ac33981b70c5e))) (w 0x272c14b89970f26 0x20143c887ff00da 0x1ff43f988090fae 0xe7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,1058469619772547207),(3,98967590600839),(4,1925315),(6,1761313),(7,304924905965439063927566533469037462159494),(8,517281375679174862666744349348436142931985),(9,188591443039491640077439428415788350483109533398073375),(10,128658363392089),(11,581890458266250536891381235826),(14,14564114486),(15,12214255649),(18,1414163272303001611),(19,34759015660898587941011482),(20,557139214373805751035806064792),(21,1058448728514551943),(22,8523359635189951357043),(23,794823699591872109683300106262),(24,9335047882586253582369),(25,12618117929805699014681),(26,1135012671697158205),(27,309521584070576447957741535264),(28,16644497528),(29,19109620051043463112794928457277710358),(30,579392512634789348435573538871),(32,123158187737121),(33,71331087865690260811218976),(35,53337808857393428150824410414122745871),(36,581901642305443158900370497567),(37,309521584070535900715809177632),(38,284753715345052498620337020950),(39,1013430325769355422),(40,1035928528602734689),(41,100067303481398),(42,1927667097238200351),(43,69521499733057129358295071),(44,878307491057991713),(45,8043645193032022056987),(47,19109437506872687577768069291659436054),(48,309514329630174497402702463008),(49,529893346517999926088955068447),(50,1042382087327481035551121268758),(51,86446682424454195242598431),(52,1139531115335729310),(54,174),(55,9335115471219240378523),(57,5030592236878516465504857318752287),(59,1328580582980009990),(60,1013409982253522998),(61,1445724207648178236),(62,569510453373516878580994621472),(63,337597330710364013775281646195888340860959),(65,10671480967),(67,9150287701274698194977),(68,76166901865149464704385041),(71,1855551770315939872),(72,58035080944080241179099169),(73,9150449855604658192552),(74,299610809205206481662254506006),(75,788217356501590155),(76,460557218342005558061866147862),(77,4766829299326549916224033975959583),(78,123707273224246),(79,3894655971277770160843957770207296),(80,517249969361716922252418954640481151582236),(81,15033679905),(84,37783174906860529969782809),(85,2028471242300489109506482273075206),(87,76473229051226426086506526),(89,5821665632542669601245162621075488),(90,238048629981240),(91,19647258430245742634549270),(92,1116995523670302840),(93,306284372701349540659086563992056210128922),(96,9335169523211801641112),(97,126034796605192810220724249),(99,126448199540767),(100,41209840788751249626629652695998480398),(101,819717810182938647),(102,1116988922908631055),(103,9335115475618427633821),(104,65289853400927223210492040),(105,6369300612286909530330409959120922),(106,1135030811692834940),(108,8302016723447221329951),(109,299616248301339463385859964953),(110,76170628377688122214047767),(112,14351814606019314769930),(113,5111781306087595714768413649002522),(116,3689583026114675408906),(119,47521746761528195163645904610094415890),(121,1062978719373975691),(123,139104127008798),(126,1135033564565086301),(129,7158160953350030549130),(130,15201234138100005257248),(134,623991301077676815057850458138),(136,581901339742054953803107786778),(138,1013428126678753425),(141,1139539913442287817),(142,123158188490785),(143,67706930236360894014677025),(144,299616248522722925113529073690),(151,15939103901042480971832),(158,4746623647146921537925900705128480),(163,14942272559708702466054),(165,48060594305462168882036760),(170,851282596369686643),(172,36574286156377732552253472),(182,981871590655615111),(188,11438305414780385902632),(190,129758144512187),(191,71284962740797043295105425112717058071),(192,102816619585711),(194,1139534415615557826),(199,87971601817739),(204,9298023790046486437952),(209,235299850879008),(211,1008889883777048600),(212,1139532216458084546),(216,7084252369418885275673),(220,10552573517245358268442),(222,37783396492984790827851801),(223,864778000075456545),(225,5111781294601472406989464989786182),(228,2398328948755641090062),(231,1008905284322951264),(233,1139520669908115613),(234,1035951072483721249),(236,123709286916290),(240,788217356501598353),(241,873778601589293190),(243,8671010148973494280327),(246,1135035759427559515),(248,9150598470542459920441),(250,4021732510230550741026),(251,14429937823),(253,846825948315481241548315213846),(256,37782916796570231252451357),(259,1013429226861772953),(264,1139539912905294018),(266,1013430876867412128),(267,124804368777350),(271,14362787926),(273,1670888794243072032),(274,873797843311214726),(275,1117021365481447511),(277,9335110974767915237570),(278,1013430876666085536),(280,98968060395688),(281,810744151738220686),(283,1139534415212855456),(288,71032878246906568029356166),(290,139103322202272),(291,309521584070576447957808676896),(292,337597330710339236539262759284722513477661),(294,1013430876934668482),(295,139103993348314),(298,163830185680906),(299,12550774955),(300,1892466),(302,129207784399021),(304,1139539913442287797),(306,106114953109646),(307,76473708734156024967446643),(312,134702188298408),(313,1414190210337841178),(315,12080996520),(316,1117019163707097185),(318,9335169523212002648184),(320,15772237997),(321,842273747646120104),(324,83566574952471),(327,98967590625448),(329,76473708711630331725807810),(330,1384593),(332,1581201),(335,1013431426891710658),(336,8302030247998388715677),(337,102266662166586),(338,129205166882958),(341,1013431425616593053),(344,1139539913509388492),(346,123708078530713),(347,916177787583101432530488442964),(348,11289920813158069854226),(349,1499250),(351,102816485367922),(352,837748702038335546),(353,842273747041992818),(355,1139534415279964320),(359,8080516178031825715357),(360,8486367050805145247832),(361,11409866894),(362,102816753819818),(363,76473229073771364003094643),(368,1013430323420307610),(371,9335043403179238064309),(377,139103322202307),(378,9335043393282626437235),(381,1139534413803233425),(382,173177443942456),(389,986384536400289931),(391,8302021228151058964634),(393,9335065931624144855244),(394,8671014673466661724354),(395,12081062063),(397,2039922),(398,129208120270962),(399,68010157901031067291451425),(405,8301755495981364944926),(407,121510666264714),(413,1013430325702025369),(414,105563720744993),(417,11437526309087280939033),(419,9150449853955188408377),(421,869297544567799922),(422,1558296054712188943),(423,1121520016971808928),(428,1139535512979595432),(429,12550758539),(431,1121520015293808797),(433,864777999537676319),(439,9150422813659485626426),(442,6899902032168378056819),(447,129205166981262),(448,51512615428902368443526764086327394335),(451,1008913531800780833),(452,15705309217),(453,8302021228151058981021),(459,1805998431794724936),(460,309521584070576445756839034909),(465,57729192615942),(468,9335038907827223019674),(469,284745856257174233466464870422),(475,8560329705973458714759),(483,711652313672458273),(484,1058470171877269642),(486,15839338695),(489,309514329630138468605683499040),(495,129205167079578),(497,129207314784426),(500,15705333875),(501,128656552321162),(502,9335110967070192902259),(503,299607786041985620508739362830),(504,86446866914381592246091807),(509,1062978719844090065),(510,931005870987166365753912754266),(511,134705409581170),(513,139103657795805),(514,1787947744971800582),(516,3579082731495297900570),(519,37781108803955435071840278),(525,94905288935630121780789279),(527,15235440754),(529,1139531664017686696),(530,1823976541990764550),(531,1841990940500246534),(533,1012721393541430119660534218762),(534,1824012830304206920),(536,1747451636638908488),(538,1008911880117420065),(544,846853145309220565352855535686),(546,1837523629186318408),(548,15235178610),(550,309520072249075010235386822685),(553,1135035764461805769),(554,129205167005838),(555,1117019165787865203),(556,123324084749819053097779250),(560,70730241085215083955568755),(565,15089702383366206349318),(566,490938543972614188),(567,14942425704640249831496),(568,12654984380961251581974),(569,15436898419),(570,3579439765654531617179110517549393493321203744),(571,15053106169082507141192),(573,123323420671525002857349152),(574,31905163512812197951481212663652155414),(575,309521584070576447957741568032),(579,12282290311),(586,1139540463198052466),(592,9335169523761758765171),(593,70730278001254219290083443),(615,8080637785666051260531),(617,6899902034917157068915),(626,309519768837001462063827255318),(632,1139547059865100403),(636,1139547060267753587),(637,626468390340871114055342456947),(646,11585046203638290464813),(648,1139544861244612796),(653,6936818046562150465651),(666,2900067),(667,1103481976277581939),(669,9334894774494520754291),(671,197919140020264),(679,12885835840),(685,37782326473739374294351901),(690,2398342459004633096206),(694,71032915239485453666476203),(700,8671005642625087955083),(703,309521584070553915114050027549),(707,1884224),(708,788217356501565579),(713,3579082717203458662417),(714,1022573837773095336522956595222),(717,13651113095329869389874),(721,97024930938033243708383254),(725,13872496542212319518776),(733,916113412467674390415538610231),(766,123709823385745),(772,37783396492986989851140125),(775,963870386419859479),(779,3449143),(780,3514655),(781,3547451),(784,3481873),(785,11806479192865622130720),(786,3219733),(787,702640713217089569),(788,3449113),(789,3416349),(790,3514653),(791,3383583),(795,9150593972441799458873),(796,3547423),(799,1441220604597854240),(800,3186983),(801,13651153631026661179442),(810,123709823778905),(811,3383607),(815,3547447),(816,3383611),(817,3416379),(826,3547457),(830,126453636219014),(832,702641815480746012),(834,1116972981198831736),(835,3383631),(836,113643491624268673533354039),(837,3187027),(839,3383639),(842,3514711),(845,3383643),(848,3514715),(855,3514721),(856,2040035),(859,136905037275306),(862,1859767),(864,13909362977973501091862),(865,37783211921949166198521888),(869,14362820694),(871,3416435),(872,3383667),(876,11585118278274758623261),(879,36574286124867380379582496),(881,129757875871889),(883,11806208973589243494429),(886,3416445),(888,63145348291007673556275872826944610333),(890,986375740105891990),(902,14362001441),(914,684627416971264024),(931,1288047087694561297),(964,14020088512500852293692),(969,837768498281513018),(971,864771402066083904),(977,1008886590141939808),(981,71334297747781722267123744),(983,1581229),(993,819734300642762767),(994,12987052816778589241376),(998,702645114417717281),(999,309521584070535900715876286496),(1010,1860034480363323414),(1020,9150593984536695742522),(1061,1139540460647653546),(1101,2629919),(1105,238048629948448),(1107,3449209),(1108,3088705),(1109,26599578134303431016497166),(1111,36574286124865180886564896),(1113,12987052816778924843040),(1114,1116998272919207993),(1116,103366643761299),(1120,15839617219),(1121,10551947470165694996494),(1122,4543789635498434097596882393235481),(1123,788217356300263559),(1125,11437526296992653131814),(1129,1013416029701980302),(1130,8154325639884241059904),(1131,139103993397456),(1133,139103993348298),(1134,1116971880478400527),(1135,2398346963154150539278),(1141,309521584070549423609117614102),(1145,2892097),(1146,1445708812874547232),(1147,123709555286176),(1149,9150296712869919252510),(1151,37781108803955435071840270),(1154,1134987379708313724),(1155,6862904954082770862138),(1158,139102986281117),(1160,139103993299125),(1161,864778000343892001),(1162,2398324448454615703574),(1166,1035930179346604093),(1167,7084369466306188484638),(1168,26296202859679909463449626),(1173,1053962721878532243),(1174,1139539913509134511),(1177,788217906391629963),(1178,720663361889706131),(1179,3579082729848245288992),(1190,1135009371148263485),(1195,2398328948755641057294),(1196,8265123215508995563547),(1197,1035930179481075739),(1199,1135030266030686301),(1200,968361341596418201),(1204,1761394),(1205,9150449851754554531870),(1206,933974),(1208,11806461178467179749408),(1210,9298275992726473170974),(1212,9150404801458388541468),(1213,983126),(1214,1117021363333701687),(1218,1441255788969918496),(1219,96718677800160054364004384),(1220,1116976274834137143),(1222,824246703410585742),(1223,37783396492986988307603485),(1224,129207784136843),(1226,129207784038539),(1227,1441218405574565920),(1228,139103993348266),(1230,139104597401820),(1231,4612172457769041354784),(1238,990912328639144083),(1239,139104060407989),(1242,11585073225236054728730),(1244,129757875929289),(1249,129205234262170),(1251,1013416029702013078),(1253,173),(1256,15772115115),(1257,128654941479084),(1259,864795044787683484),(1262,13872496542762007986201),(1264,1013430876934234265),(1266,36574286205931623916429337),(1271,1053962723422060682),(1277,36574286084320138514333728),(1280,145),(1281,134702725243050),(1284,1581225),(1285,1053965470993203233),(1289,16926990841650492131721238),(1290,1585333595798052896),(1294,554655172902092315284620845070),(1297,916151799441142539984130727986),(1299,10551929453568162258970),(1300,563003285641371677),(1304,14020088505352482938909),(1305,871585959133831136440144814112),(1311,1058466323049701515),(1315,9150548933144977547322),(1320,8265123235304366096417),(1323,74051171000361621890990112),(1324,1013410532143874201),(1325,102816485294234),(1326,9298023808193931870364),(1335,873796744135131270),(1342,309512515282083774287235506198),(1345,36574286124865179275755537),(1346,11437499272096421175334),(1348,9150301219222755262584),(1349,123708548317337),(1351,12617969311018801094687),(1354,26296202859679909463449614),(1358,788217906391597191),(1359,788217906391621767),(1361,1950127362490720288),(1362,711653962940539014),(1363,74962071767705884943982685),(1365,864790096045736000),(1368,986399381686542483),(1370,1013397337601654926),(1376,788217355763310608),(1388,129207784300717),(1391,139104597401788),(1396,1053963273782313164),(1397,1117015867252736089),(1411,1134986279256858705),(1412,702640713217220636),(1414,824246703410618515),(1420,113643639274792352479641625),(1421,114852565094406981922807837),(1423,1116991675178483832),(1426,124806650757288),(1429,9150566931049000927325),(1433,103367622207080622914215958),(1435,11437499272096421175318),(1436,1022419932166848682),(1437,1139513522210095258),(1438,810742502202212376),(1441,193),(1442,963853886832238615),(1443,1008905284121591904),(1446,810742502202146832),(1449,2398346975798534291481),(1450,11585897383967863488556),(1453,1058470171944280203),(1458,720663362091032723),(1464,8043618171438351753274),(1475,8043744286519219970071),(1480,810742502202245148),(1481,111829881506892948957519927),(1482,169),(1485,9150422813660022513722),(1486,9298275991627162722397),(1487,123158188507169),(1493,986388934446801043),(1497,1035947771532107803),(1499,7158178974346951868550),(1500,1035945572240924761),(1502,126453501124623),(1505,1134993977180651535),(1509,8043428983966091452445),(1510,9335169515515353694236),(1511,1008911879848984609),(1514,11807033199947460124704),(1516,1933507),(1517,12483747926),(1518,1022419930287661190),(1519,7158178969948368552070),(1522,1139531116342124698),(1526,824246153520562329),(1531,309512515282083774287235506190),(1533,76473708734158224930390204),(1536,10551803340134145040398),(1540,7084369463005371957271),(1546,1139534415279677597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5c4e58aa7163d 0x1b4436888f0812 0x33c4e58b9081eb 0x102426884d91222) (w 0x174436540cf8afa 0xa5c06787e30092 0x1260a2806d049e 0x102418080150079)) (q (w 0x51402488690fd6 0x2aac26889ae802b 0x272c204857d052e 0x3d400a88151036) (w 0x174c039814500da 0x284c0bf81a2802b 0x135c3f882b30602 0x48201ec1450812))) (q (q (w 0x21bc3f180498682 0x102201ec145007a 0xf440a882109ae 0x1cc0a2801501c6) (w 0xa741b140158ba6 0x1b40cb8015007b 0x1c143178746802b 0xb5c16340738cd6)) (q (w 0x2c9410880cf9222 0x93c14b89cb09f2 0x1b2c08a809881c7 0xad4395828913ca) (w 0x2dc42bf40998fee 0x202c2d480990e9a 0x20143eb834701c6 0x1b43fb87f31012)))) (q (q (q (w 0x223a04cc5d3002a 0x38a07ac83f01c6 0x1cf2071c57d1182 0x25f406d813d056a) (w 0x3d407188370fd6 0x2cac1a640f580da 0x186435082b51186 0x34c05486650e82)) (q (w 0x20fc40f87ef112e 0x18e407740fb828a 0x2ec58d843d0de6 0x1e343f8874b0026) (w 0x5141848301013a 0x1d2c0238bf68027 0x4841bc878d0fe2 0x37205dc145006a))) (q (q (w 0xacc0908a130682 0x51400980bb013a 0xad43a7401381f6 0x208406d898f0e5a) (w 0x3ec009880f0fb2 0x174c04c814501ea 0x1b40cb803d002a 0x1ff403f86ca8027)) (q (w 0x4e0098258802b 0x195c59b85d1170d 0x1f8418089970cd6 0xf642f87fb0ba6) (w 0x1fe0cb80d914a1 0x204c03f803d04b1 0x22a42ed40138026 0x16a42c885570c7e))))) (q (q (q (q (w 0x17c455186f2807b 0x16a41a0803d0aee 0x1064271851e807b 0x2661d484a080ff) (w 0x67450a846b08ed 0x1abc28f86fd0e26 0x103403a80710c5e 0x18fc46f866b0ce6)) (q (w 0x14d415b40bb8682 0x1f5c2e8801481b3 0x2f3448840158ba6 0x1c7446e8b1f0aca) (w 0x2c2447a899681b7 0x180c26884fd0e96 0x3762be8339067e 0x2c244dc81d31699))) (q (q (w 0x1b2a077c4170842 0x147c3e284d10132 0x67c600813101de 0xbba034c19700d2) (w 0xacc18081210336 0x195c35780690f86 0xdec33586730c5e 0x1a606d857d01ba)) (q (w 0x1c450e84fd1221 0xa440348711168e 0x542e98197052e 0x172034c06d0026) (w 0x22c03f861f04da 0x188435780e10642 0x19c433981410cc2 0x18fc06488df0cd6)))) (q (q (q (w 0xacc21085650682 0x1fbc38e88dd112e 0x147a02ec1970f62 0x1abc222808b07ee) (w 0x124c248846b0c42 0x22407386710ce6 0xc040e4895706fa 0x1ed4440871f160e)) (q (w 0x1ad406c40898fe2 0x10b410c868d0856 0x15042368397088a 0x1fc50a814109c2) (w 0x1abc0cf87890be2 0x19cc31786d10dda 0x16a431f866b0cda 0x2ea044c0890682))) (q (q (w 0x1f0c5e180490336 0x12dc0cb805d0112 0x174c00a80690026 0xf1437680a080bb) (w 0x1b0c0ac866d08b6 0xacc4c388ff0f9e 0x18dc03883410b52 0x21b4388886f0fc6)) (q (w 0x54034805d10c6 0x562e98013096e 0x1b8c0d489110545 0x105202ec7f70afa) (w 0x11bc03a841d0762 0x167429a86b5084a 0x132c266843307ba 0x1074236406989a2)))))) (q (q (q (q (q (w 0x267c28f845d04de 0x1fc03489370be6 0x1b4437686af0642 0x50409f86610d0e) (w 0x19ac33686730262 0xd04159863f004e 0x9645008014804f 0x1a607584e4802b)) (q (w 0x1282032c0eb00c9 0x3ac04a40718afa 0x1f642e886cb0912 0x5440a881f0ba6) (w 0x225c46e88fe802b 0x13dc27a829d0ec6 0x1d9409a812080ff 0x1bb43c4880b0fe2))) (q (q (w 0x13d401a837b0cda 0x1d8a044c4d109ee 0x2a42078741056a 0x1b403f827d112e) (w 0x20243f780eb0566 0x1fe3658197009e 0x123427580ab0fc9 0x4cc03a84130cd6)) (q (w 0x25c405b87cf0d86 0x1ffc01a874d07de 0x202c2d480eb0f22 0x289c09884ca80eb) (w 0x1940de86330866 0x1d415a836f0e56 0x1960cb804f1016 0x1944cb805d00e5)))) (q (q (q (w 0x1b2c3eb834701d6 0x174c2e8807f0112 0x275a02ec013002a 0x180c23184cb02ea) (w 0x15f4038899d1222 0x1a43b24065848a 0x1c0a034c74b12f2 0x14a421787c30aca)) (q (w 0x1a409a8121003a 0x104c0e14069806a 0x2d1415984e5152a 0x1a415a8079116a) (w 0x1fc044805d00ca 0x5402785d10d96 0x9642e981970026 0x1a6207874e80bb))) (q (q (w 0x145c25b84f711aa 0x22d4247805e80e7 0x1f64075881f0e5a 0xad4034882080bf) (w 0x1cc0cb804f00ca 0x17c3f987d90566 0x1f642e886cb01d6 0x1fcc00a80130ba6)) (q (w 0x2e7a00ac25900ba 0x73a02ec015032e 0xd8a02fc911121a 0x1960da81970bfa) (w 0x65c027831f09ee 0x56009801500ba 0x1fac434822700c5 0x174c00a85d10d96))))) (q (q (q (q (w 0x206c00a81971416 0x16414f405d802a 0x65c032845309ee 0x20dc14f4059848a) (w 0x17400984f508a6 0x104c23e4063802a 0xacc18083ef01d6 0xce444788050fd6)) (q (w 0x1b2c21984630a22 0x13c42e88ae90946 0x1742e980150026 0x4d43af406580c6) (w 0x223c40287eb0242 0x174c00a8065006a 0x1a62d1837880cb 0x144457484630945))) (q (q (w 0x2242039c4f10ba2 0xce4039880509ca 0xad445a828900d2 0x174009806500f2) (w 0x19603185d3002a 0x210c26481310091 0x1fdc179883f0fba 0x18c0328391071e)) (q (w 0x9642e9805d0026 0x162031c0151036 0x5402e8063036a 0x175402b40138026) (w 0x4c3f4801300af 0x176009880280b3 0x36c43380dd00f9 0xba40cb8297053a)))) (q (q (q (w 0x93c13380591396 0x4c239899904a6 0xa5c147405980ba 0x93c02c84fd1222) (w 0x4c23982671332 0x16600988851396 0x1fa2031c6410861 0xc0424486cb0baa)) (q (w 0x22242d486c3048e 0x196401888b0682 0x21c43d380270fd1 0x219c03280fd00ae) (w 0x16400988031116 0x166009888880af 0x1cea039c0131109 0xcba03ac75d056a))) (q (q (w 0x23045fd86030236 0x2f9203fc2630afa 0xda423183fb02ea 0x267448880710a52) (w 0x844163807f0806 0x236c27c8ad91182 0x11cc2be82671332 0x4aa038c0570026)) (q (w 0x1c4445407f840e 0x20cc03a40718026 0x1c6038807280eb 0x46c13089d717f5) (w 0x1ee03d837880e7 0x282044c3090e75 0x11b40b88273028a 0x177421783c50406))))))) (q (q (q (q (q (q (w 0x198437688a70a52 0x116c2a083f50a56 0x19ac336866f09a2 0x188c361807b090a) (w 0x145c0cb80890096 0xf2044c3410b52 0x82c0fa403d8caa 0x17c42f983f500fa)) (q (w 0x16a431f866d0dda 0x65c18383050682 0x164009807100ba 0x44c0b8807480fb) (w 0x256c21781b88117 0x19ac268862f007a 0x22c03e86230d86 0x16a402e83410112))) (q (q (w 0x15c009819700b2 0xf04236403d80e2 0x4c01e881880af 0x150c2a085f0807b) (w 0x100c24a824c80b3 0x1f618087e880e3 0x169c33a898515bd 0x105c3e288af0d66)) (q (w 0x1b2c244807d0f56 0x2214433857d12d2 0x226009803d0576 0x76411583d90525) (w 0x15f45ec849500e2 0x4c044888500e3 0x222c0098889007a 0x4c401740898026)))) (q (q (q (w 0x2242f5810c805f 0x1740098859028a 0xae45a98074812b 0x192c3288255043a) (w 0x11402384050002 0x106c192820d014e 0x29f433580190cc2 0xaec03e862317ee)) (q (w 0x21640a2809510ce 0xd0401e80131112 0x2da000c05d0112 0x1b2c0658489005e) (w 0xaec03e862312d2 0x4444834110ce 0x4c01e805d0112 0xc3c0fc8bbc8033))) (q (q (w 0x2dc0d0813112b6 0x19ac365862f0196 0xaec03e862312d2 0x2241a080131112) (w 0xf4000804f00ba 0x4c40c8019032e 0x6606a87428003 0x20640008013018d)) (q (w 0x16a442f40018026 0x156a009c59910c2 0x9d402b402f89be 0x147428f8a3107f2) (w 0x18b435786eb02e6 0x156c3328661086e 0x1d7448e8bb30db2 0xf642c84d71006))))) (q (q (q (q (w 0x2c0b183e7099d 0x11624483988017 0x4e1598b930025 0xea023c05300d9) (w 0x1d0c44b80df0606 0x202437888968077 0xa8447b82aa809f 0x8f40364053842a)) (q (w 0x176040806c80af 0x1b2040c28700d9 0x2a7c036408989a6 0x266560806c812b) (w 0x1b2050c26500d9 0x2d6c03640a79266 0x2ee119806c8153 0x1b2063c92d00d9))) (q (q (w 0x231c03640c98302 0x3562b6806c8197 0x1b206cc31700d9 0xac0364017802e) (w 0x36e0f3806c8057 0x1b205cc0b900d9 0x25c03640e197be 0x39e4e9806c812f)) (q (w 0x1b2077c57900d9 0x47c03640f58b12 0x3f6120806c81f7 0x1b207fc1e100d9) (w 0x3cc036409f813e 0x40654e806c81e7 0x1b2001c00300d9 0x38c036409b8136)))) (q (q (q (w 0x336066806c81c7 0x1b2084c30b00d9 0x34386405f80be 0x14cc5c9831c80db) (w 0x43612c88848217 0x1dfa087c009106d 0x219a08acb430002 0x19ac330832101ba)) (q (w 0x266412989971402 0x93c1748457001a 0x200c159858708e6 0x3ec0f140dd9112) (w 0x122402187c481f7 0x19cc35788670087 0x15f42c38301132e 0xba406e8969043e))) (q (q (w 0x189c5b280fa81bb 0x76c0d38a01012a 0x161c433811b836a 0x3bc0048b4301ba) (w 0x37644482e9022a 0x6c055411f9116 0x190c27184930f4e 0x12c2728a85004a)) (q (w 0xc0415980650092 0x19ac36886610cae 0x261c33686ed00b2 0x280438b41238682) (w 0x1102094c421024f 0xf0c218868b0816 0x1a2403084e309c2 0x87c24488b30f8a)))))) (q (q (q (q (q (w 0x1abc02c812312d2 0x19cc34786ed114e 0xd04335866d0cde 0xc04174811f130e) (w 0x219c06e85871006 0x46c500838680c3 0x46e2c380ef01bb 0x18408a8b4305d2)) (q (w 0x1e8c5b2843480c3 0x47e0da80951402 0x186444806110cd 0x79402982b50181) (w 0x1cc12740c1982a 0x2403880c108e6 0x1c608a80611686 0x25404f80f10f2d))) (q (q (w 0x3a613780e8813f 0x14c15a8c09043d 0x1aea091c80f03ca 0x2b429f80c50c4a) (w 0x46412185ad0b5e 0x178423c83af05de 0xcc06f834313ba 0xba410f873b1772)) (q (w 0x2b44198052815b 0x195c34788a70c52 0x222c4c3866b0cde 0xc040b881e50116) (w 0x2ecc26f80108117 0x280419d871710b2 0x90c07440118eba 0xc8403d81590186)))) (q (q (q (w 0xacc2d48a85004a 0x19ac33086570602 0x25c433686ed00b2 0xebc1d983a280b3) (w 0x2ee401983430bc2 0x1cec02c896912da 0x195c180875d0022 0x18ac335868f0cc2)) (q (w 0x19bc453866d0dda 0x22c445883312e2 0x161c401808b129a 0x46030811500e2) (w 0x280403a81d10e2d 0x75c09340338226 0x442c380330e76 0x1662008c88900c2))) (q (q (w 0x1432019c5430a7a 0x2b7a02cc46d0cc2 0x9dc030c3390b6e 0x26641298321172a) (w 0x19c2e3821e80e3 0x1c433286191402 0x22e330808e80cf 0xc841058871004d)) (q (w 0x19c44583410116 0x1dfc17484730566 0x2d0c40188671032 0x9e5a181d50022) (w 0x1dfc42c81450221 0x754013880310ce 0x1841bd40279686 0x19843358b9504ee))))) (q (q (q (q (w 0x1392030c99900e2 0x1d72033c2ff01be 0x15dc07882010dea 0x94c06585710cfa) (w 0x11cc4da83210262 0x22c15982e901de 0x1cec50087170842 0x184445834100ce)) (q (w 0x200c15988671032 0xba45a185c7043e 0x1c601384730022 0x77c04a8b650cf9) (w 0xbfc09483d28117 0x222c01e808b0e76 0xacc433881910b2 0x2d0c038824f1006))) (q (q (w 0xba401380ef08e6 0xf408d8866807b 0xc6c1748b43004e 0x3ac20740278022) (w 0x2403a833b0efe 0xbc03a403d8e76 0x19c01e88590872 0x18444585c7043e)) (q (w 0xba42c388030566 0xc6c23980270022 0x241a7403d8022 0x1d74419835e80c3) (w 0x21641598439005e 0x6b2038c8031116 0x93c038407581ae 0x6d4030806d08e6)))) (q (q (q (w 0xc6c0088027007a 0x77c04f40118022 0xe2a01ec097004f 0x11c4599406183ca) (w 0x94c17e832080e3 0x23cc021408b85a6 0x265a047c21f0087 0x12c3c3857d0086)) (q (w 0x174410f40438912 0x1e1448f8043013f 0x2e7c3bd877105d2 0x141c5ca80ae8087) (w 0xfd402c40ad9396 0x1b0c335845b092e 0x261c1a0804b00f6 0x1c8c056878712ea))) (q (q (w 0x1661598785056a 0x19340bc821b16a9 0x6c056c4250c92 0x4e432b86611196) (w 0xeac090866b0276 0x1643a2833f0dce 0x16615987670f0a 0x244a057ca01078d)) (q (w 0x6d405782b50656 0x1dbc3b8804300b2 0x541748785123e 0x23a00acb430022) (w 0xba42be89970ba2 0x258404a89068087 0x2e6c541405983be 0x1ff4500870500b2)))))))) (q (q (q (q (q (q (q (w 0x2d0c17483471012 0x54407f82c080b3 0x1b7c45784d70ff6 0x1ff402c821f0ff2) (w 0x2d0c17483471012 0xd4226874c80b3 0x10c40585a900b2 0x1ff440487f3068e)) (q (w 0x1665a1801105d2 0xd942688a5715bd 0x1744555821f1222 0x23e17489cb172a) (w 0x2c59b80271811 0x135c37288130cbe 0x16a424486df0bbe 0x23c2e88821043e))) (q (q (w 0xf445a402785d2 0x9e40f82e9004e 0x90c012807702f1 0x39454285e10672) (w 0x186c4538adf01da 0x1ab42d385950cbe 0x147436f86b30d52 0x87c488848909a2)) (q (w 0x272c5ca85d11556 0xf63ca82b305d2 0x20840cc8037043d 0xde174803d0ba2) (w 0x1e5c26080f1017d 0x94c065800b0ae6 0xc8c190813100b6 0x2d0c19c815505c6)))) (q (q (q (w 0x235c1e680d48017 0x155c0d488db1332 0x16642ed88130a66 0x2c56f85a70b36) (w 0x1ab430d86d1114e 0x134428e86b30d52 0x2aac10f89110912 0x272c2be8b950ba2)) (q (w 0xacc00882e91686 0x2084022821e8017 0xdc45a800b0ba2 0x207c40a80270e9e) (w 0x1645a1801105d2 0x42c158400b802a 0x13f428586d110ae 0x10c02f866b043e))) (q (q (w 0xc0417489970ba2 0x2545b28904804f 0x12c01d81df012e 0x12a01bc3010912) (w 0xdc437898708ea 0xba401385d1043e 0x2b2013c3010566 0xeac01280ed01ca)) (q (w 0x1d6432b8661067e 0x10c335821f0f42 0xacc17489970ba2 0x29405640378602) (w 0x2cdc01282090036 0x19ac32b8661150a 0xd401dc9710242 0x441808027006e))))) (q (q (q (q (w 0x5402c82b31686 0x88c08540278016 0xfb442f82b1082e 0x74c26884fd0a16) (w 0x2e5458f897b1222 0x45c3a040379396 0x10840ef847b011a 0x1c740d6842700d6)) (q (w 0x280409880a50116 0x9406982350036 0x198431086af150a 0x19c433980d70cae) (w 0xba431184e50cd6 0xd0443e87b10566 0x24d4342401b912e 0x77c04b80951512))) (q (q (w 0x6e01b801b1312 0x1b44012842708b1 0x19ac07680e50cc2 0xcfc15983790756) (w 0x1c742c9886c806f 0x2c7c48884d11402 0xf63b189cb172a 0x2e7450085930e39)) (q (w 0x21b400d8763007a 0x4402c800b004e 0x2f3a005c0151686 0x10406e811f1402) (w 0x2c08e81b5031e 0x1fea005c0151686 0x18410f85a913ca 0xad4029880b0e56)))) (q (q (q (w 0x5417481e50182 0x244200dc8090016 0x33c3c9402785ae 0x272c27c8b950422) (w 0x1744523403d8016 0x1f3c268848513c2 0xf401a880b0afe 0x1fcc1a3801b0e9a)) (q (w 0x441748b431012 0x204a01ec00b002a 0x48c410872d11d6 0x1c2020c8b5103e) (w 0x6600c886101be 0x124272813100e9 0x1d02021c1e50032 0x104021889700ce))) (q (q (w 0x14c45a8061043e 0xba40f280c1056a 0x244402688d48087 0x1cb46048aab091e) (w 0x1264e585eb05d2 0x2cdc06f80271679 0x1244cb866b0cae 0x87c16381eb03e2)) (q (w 0x13e45ca85d10422 0x9e28b82e91396 0x1cb460486c11631 0x87c409833b116a) (w 0x1d3c41085d1131e 0xc0401d404985d2 0x4401380350092 0x2c01e80430566)))))) (q (q (q (q (q (w 0xda013cb43002a 0x87c16382cd03e2 0x2e542e88211163e 0xba42f589cb09f2) (w 0x37c4bd40378f62 0x1bb4027833b0e82 0x19ac33686610d36 0xdc19f83790756)) (q (w 0x9c40f80430ec6 0x2d0c00a800b007a 0x10e44bd403b8022 0x262419d885f005e) (w 0x1d8c01b88970076 0xacc0218027103e 0x545a18011007a 0x74438240278016))) (q (q (w 0x1fcc00d874d1402 0x10200dc0271686 0xbe06082b500c2 0x6c201bc24501c5) (w 0x204c19d872d1402 0xbc3a78821131e 0xbe03682e9103e 0x37c0d681010295)) (q (w 0xff201dc18f01ae 0x22d400c85a90b76 0xecc0a3401985d2 0x83c29a885f0d6a) (w 0x7ec009801901a6 0x1a5433186cf0db6 0x2cdc32e86590cae 0xad445a80610076)))) (q (q (q (w 0x74438f401385d2 0x2f2c3ab40198eca 0x10650087cc807b 0xc042dd80b50da9) (w 0x28040438019007a 0x4c01a80410676 0x1b400d8037005e 0x2c01381b5001a)) (q (w 0x260048b43002a 0x2600482590021 0x2600485c50021 0x7443af400b910a) (w 0xc4c57440118e32 0x206a009c4f509e2 0x201200acb430012 0x43c040198012))) (q (q (w 0x5e200dc0091686 0x90c1e183f300c6 0xcc2d5851d0f8a 0x229c357812f1196) (w 0x19cc33a86570da2 0x89c1be866b0cde 0x6443483010566 0xba404f8009002a)) (q (w 0xe24004888f0016 0xec02640278012 0x8dc242885b043e 0xad40f28c150052) (w 0x4f2014c83705d2 0xa441b8b430676 0x4f2017c0090602 0xd618080091686))))) (q (q (q (q (w 0xce439e80df00d1 0x87c07383a105ce 0x13d4278801309f6 0xc04014802f006a) (w 0x2441b89cb05d2 0x5400c80270036 0x8b2009c009111e 0x10417d84ad0062)) (q (w 0x223c16383010052 0x6c00981b5106e 0x540048019004e 0x6e004810c8027) (w 0x4e00585c50026 0x223a014c2b51225 0x1744005402f8602 0xfd424680aa8063))) (q (q (w 0x1e24025864300f6 0xcc104888f0b52 0x1bb454289b5004a 0x3b432b86610da2) (w 0x188c272866b0cda 0xbc1a082b30012 0xba44488031043e 0x6400a80090026)) (q (w 0x2c01382588027 0x4e009801a802b 0xad438c81d70e79 0x2d0c500881b0022) (w 0x4c0048015106e 0x402004c00b0b8a 0x174c3b6400b820e 0x4540048b430002)))) (q (q (q (w 0x4600487e88003 0x5600080138b92 0x245a185d30fb1 0x542e280008033) (w 0x206403288668003 0x1bc0d9401592be 0x2040818b950176 0x93c46d899901e6)) (q (w 0x6e00089cb0afa 0x219c44580450eb9 0x1bd436588031112 0x9600880f90baa) (w 0x2a24013c0510f45 0x77c5f68095161a 0x9400a80f901ea 0x231200ac0111686))) (q (q (w 0x222c39d83410b52 0x2d0c40c88031112 0x6c00a80110baa 0x2214000801108e6) (w 0x5600480468023 0x4600880010ba6 0x6e0f2815105c1 0x665a180191031)) (q (w 0xc2424787cf1115 0x1cec3658073067e 0x175444288030eba 0x5400d833b1686) (w 0x174c00c80010022 0x5401c8001002a 0x63c33e401b8002 0x40f28b0d0016))))))) (q (q (q (q (q (q (w 0x2403c85d30022 0x10e45ed40118022 0x1d74127888b0c12 0x11cc442880310b2) (w 0x400d80150ba6 0xe43f740118022 0x1c92008c0090022 0x1e5c04c82b503ae)) (q (w 0x2c340c781e301f6 0x2400f800b1686 0x26200ac1b50002 0x2eac34081e303a2) (w 0x6e0da800b0212 0x9600a8b430239 0xfc058830d0249 0x272c5ca816f0122))) (q (q (w 0x2964545898d00ba 0x9450087cd01f2 0x2c00a80190036 0x7c0da80011686) (w 0x4a005c0090022 0x2005c00b0b8a 0xaea000c009008e 0x20ca000c0010016)) (q (w 0x400487dd0ba6 0xdd426282f48003 0x17ec4d640098002 0x400488b9017a) (w 0x2e15e80008013 0x2008c2bf0001 0xd4c000401386aa 0x664e88000802b)))) (q (q (q (w 0x200dc1690001 0x56c000401f82ce 0xbe0b28000804b 0x2018c1610001) (w 0x5740004033829e 0xde1988000806b 0x201cc3330001 0x95c000403b866e)) (q (w 0xfe1ad8000807b 0x2020c3290001 0x280c000404386ae 0x1260448000808b) (w 0x2025c3c90001 0xb54000404d86fe 0x1461418000809f 0x2029ca3f0001))) (q (q (w 0x2cec00040599562 0x17659c800080b7 0x202fcbdd0001 0x146c00040638586) (w 0x19e4e1800080cb 0x2034c3df0001 0x24ac000406d84ba 0x1c6167800080df)) (q (w 0x2039c84b0001 0x31c000407582fa 0x1e622a800080ef 0x2040c3590001) (w 0x14ec00040878192 0x22e1a580008113 0x200bc0170001 0x36c000402b8056))))) (q (q (q (q (w 0x23e52d8000811b 0x2048c0b90001 0x7dc000409581c2 0xb60168000812f) (w 0x204ccbb70001 0xa94000409f81fa 0x2ae1f88000814b 0x204dc09b0001)) (q (w 0x2e54147400180aa 0x2212009c01300ab 0x16a403d40ad8032 0x2224445881900fa) (w 0xdc19c8b4300f7 0x11cc03a857700ee 0x2be04780d880fb 0x20643ae834900f5))) (q (q (w 0x2bc0128b431116 0x1d403b857700fa 0x266203dc0ad08e6 0x289c3b8407d8102) (w 0x19d431c837b0fb2 0x18dc04d88148163 0x1acc51987e30ef6 0x1f44b4821f0162)) (q (w 0x945a18a01172a 0xdc01d83390262 0x2c600880d88137 0x2214056807b0136) (w 0x2bc034407b8146 0x226c055409b8032 0x7440c877f06f6 0xdc4022804f0bd2)))) (q (q (q (w 0x11600c821f0672 0x121444582d110cd 0x19401b85370bd2 0x9400f8b43008a) (w 0x28c03b858b0136 0x171c4e580190d6e 0x221403d831b0d62 0x1960438068808b)) (q (w 0x894015848705ed 0xdc03e8371009e 0x6c00f89cb00a2 0x645ca807100ca) (w 0x16423040519686 0x13c401f801307d6 0x114028888480b3 0x9e0138684808b))) (q (q (w 0x12a032c9910095 0x292024c0650092 0x6740d0813100d6 0x126239804880d7) (w 0x87c05586190001 0x2d0c3f4804912d2 0x2d0c5cf80450efe 0x26540524001910a)) (q (w 0x114239804b00ca 0x644280010576 0x116000809708ad 0x292038c0491109) (w 0x5e07780170106 0x4022802f110a 0xa04197860480ef 0x441ff8b250b06)))))) (q (q (q (q (q (w 0x28a2008c081006e 0x2064444875d0912 0x445a188671116 0x19410b808300f2) (w 0x3bc00b8033006a 0x404b821f0032 0x464428077008a 0x9e408380830365)) (q (w 0x121c02688848067 0xc401a80270106 0x4400088670066 0x1b45ca82308023) (w 0x5c034808f08e6 0x2214000802f0032 0x9e02480168003 0x400880490635))) (q (q (w 0x37c48a4001910a 0x442e480008067 0x14c20f80a88003 0x11604d88848023) (w 0x1d2c3f8834906f5 0x14a2029c7d9013a 0x162c2c68457062a 0x42ba8075098a)) (q (w 0x114056888508e6 0x289c3e1407780e2 0x2f542a74079833e 0xa24035862f0cd6) (w 0x14b4103820280d7 0x1d4262858d0a52 0x2d0c1f180250aea 0x13203ac0191402)))) (q (q (q (w 0x1f62010c0210046 0x1dfc45a806b016e 0xce4010807f0c1e 0x2c9401b802b05c6) (w 0x1d402e8449042e 0x7c1f18b43172a 0x6402281310036 0x1dc00089691396)) (q (w 0x5b4552809e8047 0x28045ca8b25002a 0x8c0328449006e 0x1dc02280191396) (w 0x1c0424023910a 0x28243d7808b0142 0x44012833d0532 0x8c00684570136))) (q (q (w 0x46024800d8032 0x1a422489950095 0x126008800d014a 0x1ebc04582a71649) (w 0xa540df406b8032 0x10c02e8b25024a 0x10e0da801502f6 0x8402180b1006d)) (q (w 0x1ac19e805f0056 0x34008804900ca 0x6fa006c0230032 0x2212008ca010052) (w 0x1d4442400d801a 0x1c42398001008a 0x112006c00d0636 0x1cea011c00d005e))))) (q (q (q (q (w 0x2ad411a88190066 0x20c015804d11a6 0x5c0258035042e 0x87c00080ef008e) (w 0x8c03b800d012e 0x1a44424017910a 0x6b40d7808314de 0x5c0da800d014e)) (q (w 0x85c01581008047 0xc401a88850096 0x5c0da8023005e 0x271c52e4017801a) (w 0x184041800914de 0x1b4052806900ce 0x1adc18d80ef004e 0x3400086b10aea))) (q (q (w 0x192004c019002e 0x343588009005e 0x2652004c885002e 0x1a4031809908e6) (w 0x240008003014a 0x1af403240018032 0x2214004800100a2 0xe1c087e28003)) (q (w 0x208440a819908fd 0x1fc4124874a8013 0x1744230400d8fde 0x5e00c803f0002) (w 0x33434b88a30011 0x22d457588ab151e 0x340758a01001e 0x5404983390f02)))) (q (q (q (w 0x645ca828f05c6 0x206a006c21f007a 0x22ac33a80cd12e2 0x7454780eb0d2e) (w 0x114c14f824d090a 0x111c225821f001a 0x10cc00b800500de 0xf400089ef0026)) (q (w 0x2d0c19c8781007e 0x16c02a40058032 0x7b43c4400d807a 0x19b4376885b1122) (w 0x1fac447881b12e2 0xe419c8005002a 0x345ca828f1686 0xeda002c03d0032))) (q (q (w 0x22cc4ac400d8abe 0xc0445189210d66 0x1fac44780f71036 0x15c006818503a6) (w 0x2c2ff84d1012a 0x16414782710846 0x42e8821f172a 0x2d0c00c83e9007a)) (q (w 0x360028041055e 0x228c36a859b10b5 0x16a440d87eb0602 0x223c1578b431122) (w 0x2c00b85d1043e 0xf40008b95051e 0x1600c800d000a 0x145a180110711))))))))) (q (q (q (q (w 0x2e01d80058032 0x9640058005015d 0x18bc08240058002 0x87c5a1878100f2) (w 0x4c400085d11402 0x3600c800b800a 0x3e5a18011173d 0x154c026400d801a)) (q (w 0x15f40398b248023 0x2140f140139332 0x16a403f80b2802f 0xb8c1bd88210012) (w 0x26317866b0672 0x14c03f88b51241 0xdc15782d90006 0x19ac3548a330012))) (q (q (w 0x1e4319862f0c2e 0x3441264003809e 0x139c24288fb0ef6 0x15fc1a489fb09a2) (w 0x25d43a2877112d6 0x87c001876d0f0e 0xb4c02780910ba2 0x15c0158021000e)) (q (w 0x28044e58013002e 0x7c00d83e31686 0x2e540028131004a 0x4a001c001001a) (w 0x2a9400840078112 0x1400180651402 0x265c3b840098002 0x19d431c80790eda)))) (q (q (w 0xdc1578a230daa 0x1744592821f002a 0x2d0c16989cb0122 0x24046805702da) (w 0xc0328533000e 0x345ca80050262 0x964007800b0002 0x171400085d30002)) (q (w 0x272c01640038002 0x9640018001012e 0x10f0002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h88 h95 h120 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4058,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z823,(R u98 Z1942 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z340,Z4151,Z340,Z340⟩,(R u88 (R u82 Z1115 82) 88),(R u123 Z2204 123),Z3639⟩,⟨Z548,Z1401,Z2368,(R Z3900 u23 23)⟩,⟨Z706,(R (R Z1655 u95 95) u128 128),(R u120 Z2783 120),(R Z3976 u53 53)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4078,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z901 82),(R u39 Z2020 39),Z3395⟩,⟨(R u88 Z399 88),(R u120 (R u88 Z1223 88) 120),Z2254,Z3739⟩,⟨Z595,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3918⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1736 98),Z2947,Z3999⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4101,(R Z193 u66 66),(R Z193 u66 66)⟩,Z967,Z2089,Z3495⟩,⟨Z459,Z1273,Z2307,Z3800⟩,⟨Z632,Z1504,(R u34 (R u18 Z2560 18) 34),Z3938⟩,⟨Z783,(R u34 Z1810 34),Z3016,(R Z4021 u23 23)⟩⟩,⟨⟨⟨Z282,Z4132,Z282,Z282⟩,Z1064,(R u98 Z2148 98),Z3589⟩,⟨Z524,(R u82 Z1329 82),Z2341,Z3861⟩,⟨Z658,Z1540,(R u120 Z2680 120),Z3958⟩,⟨Z805,(R u39 Z1867 39),(R (R Z3096 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R u1 Z833 1) 18),(R u55 (R u39 Z1961 39) 55),Z3318⟩,⟨⟨Z353,(R Z4156 u51 51),Z353,Z353⟩,(R u88 Z1161 88),Z2229,Z3683⟩,⟨Z556,Z1413,Z2374,Z3904⟩,⟨Z716,(R u34 (R u1 Z1668 1) 34),Z2804,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z907 82),(R u120 Z2054 120),Z3434⟩,⟨(R u1 Z421 1),(R u120 (R u88 Z1227 88) 120),Z2258,Z3758⟩,⟨Z614,Z1478,(R (R Z2482 u111 111) u128 128),Z3923⟩,⟨(R Z771 u95 95),(R u98 Z1742 98),Z2966,(R Z4006 u51 51)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4116,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 (R u82 Z997 82) 88),Z2102,Z3505⟩,⟨Z488,Z1285,(R Z2324 u111 111),Z3823⟩,⟨Z638,Z1516,(R u98 (R u82 Z2586 82) 98),(R Z3943 u23 23)⟩,⟨Z787,(R u34 Z1815 34),(R u127 (R u123 Z3051 123) 127),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4136 u53 53),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1074,(R u98 Z2157 98),Z3613⟩,⟨Z530,Z1341,Z2348,Z3868⟩,⟨Z664,Z1547,Z2732,Z3962⟩,⟨Z809,(R Z1900 u103 103),(R Z3123 u128 128),(R Z4044 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z859 65) 82),(R u55 (R u39 Z1974 39) 55),Z3325⟩,⟨⟨Z383,(R Z4161 u53 53),Z383,Z383⟩,(R u120 (R u88 Z1212 88) 120),Z2235,Z3718⟩,⟨Z564,Z1428,Z2379,Z3909⟩,⟨Z721,(R u98 (R u65 Z1694 65) 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3985⟩⟩,⟨⟨⟨Z146,(R Z4091 u51 51),Z146,Z146⟩,(R u82 Z914 82),(R Z2059 u103 103),Z3462⟩,⟨(R u65 Z437 65),Z1236,Z2267,Z3763⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),(R Z2487 u128 128),Z3927⟩,⟨(R (R Z775 u95 95) u111 111),(R u39 Z1753 39),Z2991,Z4013⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1010 82),Z2115,Z3559⟩,⟨Z501,(R u18 Z1299 18),Z2329,Z3837⟩,⟨Z648,Z1530,(R u123 Z2634 123),Z3947⟩,⟨Z791,(R u98 Z1828 98),(R u127 (R u123 Z3061 123) 127),(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z4141 u51 51),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z1093 18),(R u98 Z2163 98),Z3617⟩,⟨Z539,(R (R Z1366 u31 31) u59 59),Z2356,Z3876⟩,⟨Z671,Z1552,(R (R Z2748 u119 119) u125 125),Z3966⟩,⟨Z813,(R u34 Z1911 34),(R (R Z3199 u61 61) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4073 u51 51),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z886 18),(R u39 Z2013 39),Z3337⟩,⟨(R u88 Z391 88),(R u88 Z1216 88),Z2247,Z3730⟩,⟨Z588,Z1442,Z2450,(R Z3913 u53 53)⟩,⟨Z729,(R u98 Z1730 98),(R (R Z2934 u59 59) u61 61),Z3992⟩⟩,⟨⟨⟨Z176,Z4097,Z176,Z176⟩,Z950,Z2076,Z3467⟩,⟨(R u65 Z449 65),Z1259,(R (R Z2297 u47 47) u61 61),Z3793⟩,⟨Z624,Z1500,Z2538,Z3933⟩,⟨Z779,(R Z1793 u103 103),Z3010,(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z261,(R Z4127 u51 51),Z261,Z261⟩,Z1053,(R u34 Z2125 34),Z3574⟩,⟨Z516,(R u82 Z1322 82),Z2333,Z3854⟩,⟨Z653,Z1535,Z2667,Z3952⟩,⟨Z795,(R u98 Z1839 98),Z3071,Z4035⟩⟩,⟨⟨⟨Z329,Z4147,Z329,Z329⟩,(R u82 Z1107 82),(R (R Z2193 u47 47) u59 59),Z3632⟩,⟨Z544,Z1394,Z2361,Z3896⟩,⟨Z702,(R (R Z1629 u31 31) u64 64),Z2773,Z3971⟩,⟨Z818,(R u34 Z1924 34),Z3222,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4059 u51 51),(R u65 Z24 65),(R u65 Z24 65)⟩,Z824,(R u98 Z1943 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z343,Z4152,Z343,Z343⟩,(R u82 Z1119 82),(R Z2218 u111 111),Z3641⟩,⟨Z550,Z1404,Z2369,Z3901⟩,⟨Z707,Z1659,Z2788,Z3978⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z902 82),(R u120 Z2051 120),Z3399⟩,⟨Z401,(R u120 (R u88 Z1224 88) 120),Z2255,Z3741⟩,⟨Z607,(R (R Z1470 u31 31) u61 61),Z2472,Z3919⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1737 98),(R u123 Z2952 123),Z4000⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4102,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z974 18),Z2091,Z3496⟩,⟨Z471,Z1274,Z2309,Z3813⟩,⟨Z633,Z1506,(R u34 (R u18 Z2561 18) 34),Z3939⟩,⟨Z784,(R u34 Z1811 34),(R u127 (R u123 Z3045 123) 127),(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z287,Z4133,Z287,Z287⟩,Z1065,(R u98 Z2151 98),Z3591⟩,⟨Z525,(R u82 Z1331 82),Z2343,Z3863⟩,⟨Z659,Z1542,(R u120 Z2690 120),Z3959⟩,⟨Z806,Z1886,(R u123 Z3105 123),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z836 1) 18),(R u55 (R u39 Z1964 39) 55),Z3319⟩,⟨⟨(R Z377 u24 24),(R Z4157 u51 51),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1167,Z2230,Z3697⟩,⟨Z557,Z1414,Z2375,Z3905⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),(R u120 (R u88 Z2898 88) 120),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4085,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z909 82),Z2055,Z3452⟩,⟨(R u1 Z424 1),(R u120 (R u88 Z1228 88) 120),Z2261,Z3759⟩,⟨Z615,Z1479,(R (R Z2484 u111 111) u128 128),Z3924⟩,⟨(R Z772 u111 111),(R u98 (R Z1745 u66 66) 98),Z2968,(R Z4008 u53 53)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4117,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 (R u82 Z1007 82) 88),Z2103,Z3521⟩,⟨Z489,Z1286,(R (R Z2325 u111 111) u125 125),Z3830⟩,⟨Z645,Z1527,(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨Z788,Z1824,(R u127 (R u123 Z3055 123) 127),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,Z1075,(R u98 Z2158 98),Z3614⟩,⟨Z531,Z1344,Z2349,Z3873⟩,⟨Z665,Z1548,Z2736,(R Z3963 u23 23)⟩,⟨Z810,(R Z1901 u103 103),Z3177,(R Z4045 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R u65 Z862 65) 82),(R u55 (R u39 Z1977 39) 55),Z3327⟩,⟨⟨(R u88 Z385 88),Z4165,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u88 Z1213 88),Z2240,Z3719⟩,⟨Z565,Z1432,Z2380,Z3910⟩,⟨Z722,(R u98 (R u65 Z1695 65) 98),Z2912,Z3986⟩⟩,⟨⟨⟨Z158,(R Z4092 u51 51),Z158,Z158⟩,(R u82 (R Z916 u66 66) 82),Z2064,Z3463⟩,⟨(R u65 Z443 65),Z1248,Z2270,Z3764⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),Z2488,Z3929⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z1764 39),Z2997,Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1023,Z2117,Z3560⟩,⟨(R Z509 u66 66),Z1311,Z2330,Z3840⟩,⟨Z650,Z1532,(R u123 Z2635 123),Z3948⟩,⟨Z792,(R u98 Z1829 98),(R u127 (R u123 Z3062 123) 127),(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u39 Z315 39),(R Z4142 u51 51),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z1094 18),Z2170,Z3618⟩,⟨Z541,Z1381,Z2357,Z3879⟩,⟨Z695,Z1606,(R (R Z2750 u119 119) u125 125),Z3967⟩,⟨Z814,(R u34 Z1916 34),(R (R Z3200 u61 61) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4074 u53 53),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z890 18),(R u39 Z2015 39),Z3339⟩,⟨Z392,(R u120 (R u88 Z1217 88) 120),Z2250,Z3733⟩,⟨Z590,Z1443,(R (R Z2456 u47 47) u64 64),Z3915⟩,⟨Z735,(R u98 Z1731 98),(R (R Z2935 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨Z184,Z4098,Z184,Z184⟩,Z960,Z2080,Z3488⟩,⟨(R u65 Z450 65),Z1262,(R (R Z2299 u47 47) u61 61),Z3794⟩,⟨Z626,Z1501,Z2539,(R Z3934 u51 51)⟩,⟨Z780,(R Z1794 u103 103),Z3012,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z262,(R Z4128 u53 53),Z262,Z262⟩,Z1057,(R u34 Z2128 34),Z3575⟩,⟨Z518,(R u82 Z1323 82),Z2335,Z3858⟩,⟨Z654,Z1536,(R (R Z2670 u51 51) u56 56),Z3954⟩,⟨Z796,(R u98 Z1840 98),(R (R Z3092 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨Z331,Z4148,Z331,Z331⟩,(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3633⟩,⟨Z545,Z1397,Z2363,Z3897⟩,⟨Z703,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R Z2776 u53 53) u56 56),Z3972⟩,⟨Z819,(R u98 Z1932 98),Z3223,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,Z827,(R u98 Z1944 98),(R Z3228 u125 125)⟩,⟨⟨(R Z348 u103 103),(R (R Z4153 u51 51) u53 53),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u88 Z1156 88),Z2223,Z3656⟩,⟨Z551,Z1407,Z2370,Z3902⟩,⟨Z713,(R u34 (R u1 Z1663 1) 34),(R u120 Z2793 120),Z3979⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z903 82),Z2052,Z3413⟩,⟨(R u1 Z417 1),(R u88 Z1225 88),Z2256,Z3745⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),Z2476,Z3921⟩,⟨Z751,(R u98 Z1739 98),(R u123 Z2953 123),Z4004⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4114,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z984 18),Z2094,Z3498⟩,⟨(R Z484 u2 2),Z1280,Z2311,Z3816⟩,⟨Z634,Z1510,(R u98 (R u82 Z2577 82) 98),Z3940⟩,⟨Z785,(R u34 Z1813 34),(R u127 (R u123 Z3049 123) 127),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z288,Z4134,Z288,Z288⟩,Z1069,(R u98 Z2152 98),Z3595⟩,⟨Z528,(R u82 Z1332 82),Z2344,Z3864⟩,⟨Z660,Z1545,(R u120 Z2692 120),Z3960⟩,⟨Z807,Z1887,Z3111,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4065,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z838 1) 18),(R u55 (R u39 Z1968 39) 55),Z3321⟩,⟨⟨(R Z378 u24 24),(R Z4159 u53 53),(R Z378 u24 24),(R Z378 u24 24)⟩,(R (R Z1181 u95 95) u119 119),Z2231,Z3703⟩,⟨Z558,Z1423,Z2377,Z3907⟩,⟨Z719,(R u98 (R u65 Z1689 65) 98),(R u120 (R u88 Z2901 88) 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4086,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z910 82),(R u120 Z2056 120),Z3456⟩,⟨(R u1 Z426 1),(R u88 Z1229 88),Z2262,Z3760⟩,⟨Z616,Z1481,(R (R Z2485 u111 111) u128 128),Z3925⟩,⟨(R (R Z773 u95 95) u111 111),Z1746,Z2977,Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4118 u51 51),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 (R u82 Z1008 82) 88),Z2112,Z3524⟩,⟨Z497,Z1288,(R (R Z2326 u111 111) u125 125),Z3833⟩,⟨Z646,Z1528,(R u123 Z2622 123),Z3945⟩,⟨Z789,(R u98 Z1826 98),(R u127 (R u123 Z3056 123) 127),(R (R Z4028 u23 23) u51 51)⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4139,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u18 Z1082 18),(R u98 Z2160 98),Z3615⟩,⟨Z532,(R (R Z1363 u31 31) u59 59),Z2351,Z3874⟩,⟨Z666,Z1549,Z2745,Z3964⟩,⟨Z811,Z1905,Z3196,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4070,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 (R u65 Z864 65) 82),(R (R u39 Z1980 39) u47 47),Z3328⟩,⟨⟨Z386,Z4166,Z386,Z386⟩,(R u88 Z1214 88),Z2242,Z3722⟩,⟨Z571,Z1437,Z2381,Z3911⟩,⟨Z723,(R u34 Z1719 34),Z2922,Z3987⟩⟩,⟨⟨⟨Z159,(R Z4093 u53 53),Z159,Z159⟩,Z917,Z2067,Z3464⟩,⟨(R u65 Z446 65),Z1251,Z2273,Z3773⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R (R Z2511 u51 51) u53 53),Z3930⟩,⟨Z777,Z1781,Z2998,Z4015⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4123,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1046 u23 23) u53 53),(R u34 Z2119 34),Z3564⟩,⟨(R Z510 u66 66),(R u82 Z1316 82),Z2331,Z3841⟩,⟨Z651,Z1533,(R Z2643 u119 119),Z3950⟩,⟨Z793,(R u98 Z1836 98),(R u127 (R u123 Z3063 123) 127),(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R u39 Z318 39),(R Z4143 u53 53),(R u39 Z318 39),(R u39 Z318 39)⟩,(R u18 Z1095 18),Z2174,Z3619⟩,⟨Z542,(R u123 Z1382 123),Z2358,Z3881⟩,⟨Z700,Z1618,(R (R Z2752 u119 119) u125 125),Z3968⟩,⟨Z815,(R u34 Z1922 34),(R (R Z3201 u61 61) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z894 18),(R u39 Z2016 39),Z3341⟩,⟨(R u88 Z395 88),(R u120 (R u88 Z1218 88) 120),Z2252,Z3735⟩,⟨Z593,Z1445,(R (R Z2458 u47 47) u64 64),Z3916⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1732 98),(R (R Z2938 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z185,Z4099,Z185,Z185⟩,Z962,Z2083,Z3489⟩,⟨(R u65 Z452 65),Z1267,(R (R Z2300 u47 47) u61 61),Z3795⟩,⟨Z628,Z1502,(R u34 (R u18 Z2551 18) 34),(R Z3935 u53 53)⟩,⟨Z781,(R Z1795 u103 103),Z3013,(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4130,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1058,(R u34 Z2131 34),Z3578⟩,⟨Z519,(R u82 Z1325 82),Z2337,Z3859⟩,⟨Z656,Z1538,(R u120 Z2678 120),(R Z3955 u51 51)⟩,⟨Z797,Z1852,(R (R Z3093 u59 59) u64 64),Z4037⟩⟩,⟨⟨⟨Z332,Z4149,Z332,Z332⟩,(R u88 (R u82 Z1113 82) 88),(R (R Z2196 u47 47) u59 59),Z3635⟩,⟨Z546,Z1399,Z2365,Z3898⟩,⟨Z704,(R (R (R Z1631 u24 24) u31 31) u64 64),(R u120 Z2781 120),Z3974⟩,⟨Z821,(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,Z829,(R u98 Z1948 98),Z3317⟩,⟨⟨(R Z349 u103 103),(R Z4155 u51 51),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u88 Z1158 88),Z2226,Z3680⟩,⟨Z555,Z1412,Z2371,Z3903⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),(R u120 Z2794 120),Z3980⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z906 82),(R u120 Z2053 120),Z3424⟩,⟨(R u1 Z420 1),(R u120 (R u88 Z1226 88) 120),Z2257,Z3756⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),Z2479,(R Z3922 u23 23)⟩,⟨Z752,(R u98 Z1740 98),Z2965,(R Z4005 u51 51)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4115,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z985 18),Z2097,Z3500⟩,⟨Z486,Z1283,(R (R Z2323 u111 111) u125 125),Z3817⟩,⟨Z637,Z1514,(R u98 (R u82 Z2583 82) 98),Z3942⟩,⟨Z786,(R u34 Z1814 34),(R u127 (R u123 Z3050 123) 127),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4135 u51 51),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1070,(R u98 Z2154 98),Z3596⟩,⟨Z529,Z1337,Z2345,Z3866⟩,⟨Z663,Z1546,Z2697,Z3961⟩,⟨Z808,Z1898,Z3113,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4066,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R u1 Z840 1) 18),(R u55 (R u39 Z1970 39) 55),Z3323⟩,⟨⟨(R Z379 u24 24),(R Z4160 u53 53),(R Z379 u24 24),(R Z379 u24 24)⟩,(R u88 Z1210 88),Z2233,Z3716⟩,⟨Z562,Z1426,Z2378,Z3908⟩,⟨Z720,(R u98 (R u65 Z1692 65) 98),(R u120 (R u88 Z2904 88) 120),Z3984⟩⟩,⟨⟨⟨Z139,Z4090,Z139,Z139⟩,(R u82 Z912 82),(R u120 Z2057 120),Z3460⟩,⟨(R u65 Z434 65),Z1235,Z2266,Z3762⟩,⟨Z617,(R Z1494 u95 95),(R (R Z2486 u111 111) u128 128),Z3926⟩,⟨(R (R Z774 u95 95) u111 111),(R u39 Z1751 39),Z2978,Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4119 u53 53),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 (R u82 Z1009 82) 88),Z2114,Z3525⟩,⟨Z498,(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3835⟩,⟨Z647,Z1529,(R u123 Z2628 123),Z3946⟩,⟨Z790,(R u98 Z1827 98),(R u127 (R u123 Z3057 123) 127),(R (R Z4029 u23 23) u53 53)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4140,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u18 Z1083 18),(R u98 Z2161 98),Z3616⟩,⟨Z536,(R (R Z1364 u31 31) u59 59),Z2354,Z3875⟩,⟨Z669,Z1550,(R (R Z2747 u119 119) u125 125),Z3965⟩,⟨Z812,(R u34 Z1906 34),(R (R Z3198 u61 61) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 (R u65 Z866 65) 82),Z2011,Z3333⟩,⟨⟨(R u88 Z389 88),Z4167,(R u88 Z389 88),(R u88 Z389 88)⟩,(R u120 (R u88 Z1215 88) 120),Z2243,Z3724⟩,⟨Z574,Z1439,Z2435,(R Z3912 u51 51)⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨Z172,(R Z4094 u53 53),Z172,Z172⟩,(R (R Z940 u23 23) u51 51),Z2070,Z3465⟩,⟨(R u65 Z447 65),Z1256,Z2276,Z3774⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),Z2525,Z3931⟩,⟨Z778,Z1782,Z3004,Z4016⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4124,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1051,(R u34 Z2122 34),Z3572⟩,⟨Z512,(R u82 Z1319 82),Z2332,Z3849⟩,⟨Z652,Z1534,Z2647,Z3951⟩,⟨Z794,(R u98 Z1838 98),(R u123 Z3068 123),Z4034⟩⟩,⟨⟨⟨Z328,(R Z4144 u53 53),Z328,Z328⟩,(R u88 (R u82 Z1103 82) 88),(R (R Z2191 u47 47) u59 59),Z3620⟩,⟨Z543,(R Z1388 u95 95),Z2359,Z3895⟩,⟨Z701,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2753,Z3970⟩,⟨Z816,(R u34 Z1923 34),Z3220,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4077,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 (R Z900 u2 2) 18),(R u39 Z2018 39),Z3372⟩,⟨(R u88 Z398 88),(R u88 Z1222 88),Z2253,Z3737⟩,⟨Z594,Z1447,(R (R Z2459 u47 47) u64 64),Z3917⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1735 98),(R u123 Z2941 123),Z3998⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4100,(R Z190 u66 66),(R Z190 u66 66)⟩,Z964,Z2086,Z3491⟩,⟨Z455,Z1268,(R (R Z2302 u47 47) u61 61),Z3799⟩,⟨Z630,Z1503,(R u34 (R u18 Z2557 18) 34),Z3937⟩,⟨Z782,Z1799,Z3015,(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z275,Z4131,Z275,Z275⟩,Z1063,(R u98 Z2145 98),Z3579⟩,⟨Z522,(R u82 Z1328 82),Z2339,Z3860⟩,⟨Z657,Z1539,(R u120 Z2679 120),(R Z3956 u53 53)⟩,⟨Z804,(R u39 Z1854 39),(R (R Z3094 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨Z334,Z4150,Z334,Z334⟩,(R u88 (R u82 Z1114 82) 88),(R u123 Z2199 123),Z3637⟩,⟨Z547,Z1400,Z2367,Z3899⟩,⟨Z705,(R (R Z1632 u24 24) u64 64),(R u120 Z2782 120),(R Z3975 u51 51)⟩,⟨Z822,(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
