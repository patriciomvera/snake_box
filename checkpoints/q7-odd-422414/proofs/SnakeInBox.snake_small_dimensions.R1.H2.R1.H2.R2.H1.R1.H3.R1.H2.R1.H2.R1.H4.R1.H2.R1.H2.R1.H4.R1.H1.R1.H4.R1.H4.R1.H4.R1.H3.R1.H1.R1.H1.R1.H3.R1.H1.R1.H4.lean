import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15435874339) (lf 90119) (lf 90119)) (lf 1482925) (lf 14564270279) (lf 2007277)) (node (node (lf 9887797121271134789642) (lf 15704342592) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315267629) (lf 114912656949392) (lf 3326251)) (node (node (lf 12013723795) (lf 16242221170) (lf 12013723795) (lf 12013723795)) (lf 7852171285) (lf 119311441764505) (lf 3228003)) (node (lf 50029859676187) (lf 11658617006051033448476) (lf 108807456308923179341512744) (lf 10201071640))) (node (node (node (lf 2617319431) (lf 117659421818926) (lf 2617319431) (lf 2617319431)) (lf 127004935774343) (lf 129206375243915) (lf 3260675)) (node (node (lf 43433863536647) (lf 15705071722) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899384334) (lf 7852433491) (lf 3244349)) (node (lf 17044108140563) (lf 101717107957911) (lf 53332555817037) (lf 3285391)) (node (lf 51129237069845) (lf 1630403) (lf 129758144512202) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 12214550582) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 15906513101) (lf 3457297)) (node (node (lf 113811198697607) (lf 13825409102) (lf 113811198697607) (lf 113811198697607)) (lf 35737416572945) (lf 14832803989) (lf 3211591)) (node (lf 100615985504407) (lf 66524816023605) (lf 106993846205060452603936802) (lf 3506553)) (node (lf 157232243326990) (lf 56630687899719) (lf 7852679267) (lf 10603749406))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 1712209) (lf 3440927)) (node (node (lf 7674638247921714299016) (lf 16241279066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213615283) (lf 118761685926086) (lf 3490135)) (node (lf 7896026205551489900678) (lf 103916399648939) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 417827) (lf 127008023044231) (lf 16443662549) (lf 12215148598)))) (node (node (node (node (lf 1138823) (lf 917539) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 15638077641) (lf 1941693)) (node (node (lf 918828891648401546) (lf 13825065027) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686315) (lf 63228026216531) (lf 3506479)) (node (node (lf 14161436819) (lf 15435956326) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 119311374549144) (lf 3424615)) (node (lf 32437673615371) (lf 12685058205) (lf 128108541542600) (lf 10201284632))) (node (node (node (lf 2617434119) (lf 15369355310) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 1679437) (lf 3326211)) (node (node (lf 113809185431691) (lf 16241942642) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 7852499029) (lf 3408193)) (node (lf 47832447000599) (lf 101167352135846) (lf 53332555702301) (lf 3482023)) (node (lf 10478164980977407000588) (lf 696397) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 9740205152083657170950) (lf 126456051843126) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416589993) (lf 1695823) (lf 3277077)) (node (node (lf 7600842263877932630150) (lf 15369683030) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524493969) (lf 48934106587207) (lf 3342667)) (node (lf 118209782161559) (lf 101717107875993) (lf 8929260084949279064226) (lf 3342715)) (node (lf 10671546511) (lf 98530627489893313900199942) (lf 134706483716275) (lf 10603937822))) (node (node (node (lf 11476770955) (lf 12483166266) (lf 11476770955) (lf 11476770955)) (lf 129204361715851) (lf 62128917192783) (lf 3178789)) (node (node (lf 3422724115) (lf 15435874400) (lf 3422724115) (lf 3422724115)) (lf 133603213598867) (lf 1777753) (lf 3391835)) (node (lf 31337759285257) (lf 846779546229620890) (lf 127008828350631) (lf 126453501706256)) (node (lf 1466531) (lf 1646665) (lf 1693419988130267224) (lf 1335360)))) (node (node (node (node (lf 1204363) (lf 983075) (lf 1204363) (lf 1204363)) (lf 88858040197222780681601030) (lf 8560262142083443769480) (lf 15906611389)) (node (node (lf 25840603766799) (lf 737347) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 118211795902611) (lf 3309875)) (node (node (lf 29139004497941) (lf 133056611369066) (lf 29139004497941) (lf 29139004497941)) (lf 12685058197) (lf 51133398212635) (lf 3211625)) (node (lf 102815008792731) (lf 175926223011896) (lf 7315742819) (lf 128653061865496))) (node (node (node (lf 10134560903) (lf 133052584837166) (lf 10134560903) (lf 10134560903)) (lf 8486322021408760414342) (lf 7315529805) (lf 3482023)) (node (node (lf 96217938927759) (lf 13825163342) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 14564368595) (lf 3522881)) (node (lf 47830836371463) (lf 100617260679318) (lf 121510263619740) (lf 3277173)) (node (lf 14832345243) (lf 1679561) (lf 15906480301) (lf 10469900316))) (node (node (node (lf 110512261111943) (lf 12214796342) (lf 110512261111943) (lf 110512261111943)) (lf 15637749897) (lf 1504245711217672206) (lf 3375385)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 97318323159184) (lf 12617969311018801217558) (lf 3490127)) (node (lf 100615985488007) (lf 101716906541208) (lf 893029) (lf 85771570872336)) (node (lf 10671595665) (lf 127007486189767) (lf 134156727894194) (lf 126454441230366))) (node (node (node (lf 13624270987) (lf 1597504) (lf 13624270987) (lf 13624270987)) (lf 8633913991695749628042) (lf 62127843418129) (lf 3309861)) (node (node (lf 3422773267) (lf 983136) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 53332287348761) (lf 3375457)) (node (lf 14563877013) (lf 846779546229620890) (lf 127008761233574) (lf 9664659472)) (node (lf 434221) (lf 4899528713) (lf 13872496542763149099064) (lf 13825761358)))) (node (node (node (node (lf 1597587) (lf 11677466670) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 50033081278475) (lf 3195139)) (node (node (lf 43432789794827) (lf 1876163) (lf 43432789794827) (lf 43432789794827)) (lf 1433647) (lf 1089987672217763986) (lf 3424567)) (node (node (lf 954862087250813074) (lf 16241328242) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501828630) (lf 6107521051) (lf 3178861)) (node (lf 102815008776331) (lf 581699) (lf 130307900334283) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 14832738507) (lf 3211529)) (node (node (lf 113810124955787) (lf 126457662455886) (lf 113810124955787) (lf 113810124955787)) (lf 35737416622097) (lf 14832836821) (lf 3227973)) (node (lf 87421443301523) (lf 35737953558553) (lf 193520556802128) (lf 3375481)) (node (lf 1302559) (lf 1876173) (lf 1657386792527921200) (lf 95668115193886))) (node (node (node (lf 1138699) (lf 113262180548666) (lf 1138699) (lf 1138699)) (lf 90068884532266470469812234) (lf 114363102478534) (lf 3244315)) (node (node (lf 9731956877) (lf 1876058) (lf 9731956877) (lf 9731956877)) (lf 92487031319405306755432466) (lf 119311441748167) (lf 3391829)) (node (lf 6715326495144419672198) (lf 4094124059) (lf 1941733) (lf 100065222246416)) (node (lf 10604478608) (lf 127007083520135) (lf 2007157) (lf 10604183582))) (node (node (node (lf 1155085) (lf 786496) (lf 1155085) (lf 1155085)) (lf 3020251149) (lf 62128917192721) (lf 3309863)) (node (node (lf 10403094675) (lf 15705350250) (lf 10403094675) (lf 10403094675)) (lf 4094107701) (lf 66526963769417) (lf 3490145)) (node (lf 1269787) (lf 35738222026797) (lf 62129454243881) (lf 10939990040)) (node (lf 1482915) (lf 7047159881) (lf 876635) (lf 1335386))))) (node (node (node (node (node (lf 155655) (lf 15436374118) (lf 155655) (lf 155655)) (lf 1876141) (lf 15638012103) (lf 2007261)) (node (node (lf 86321394720907) (lf 917568) (lf 86321394720907) (lf 86321394720907)) (lf 4094009357) (lf 1728595) (lf 3359023)) (node (node (lf 14161207443) (lf 983141) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337364) (lf 119311441666201) (lf 3309923)) (node (lf 50031738724379) (lf 12685107381) (lf 108807751456828358694338600) (lf 13087473688))) (node (node (node (lf 1543626759) (lf 11677679662) (lf 1543626759) (lf 1543626759)) (lf 100617059360903) (lf 129206509461643) (lf 3285391)) (node (node (lf 43433863667727) (lf 917571) (lf 43433863667727) (lf 43433863667727)) (lf 1360112928808026126) (lf 6241853525) (lf 3277117)) (node (lf 17044108140551) (lf 101717107859607) (lf 53332555816989) (lf 3375473)) (node (lf 51131384569883) (lf 1663171) (lf 129758144512170) (lf 10469507100))) (node (node (node (lf 7305658333200028598407) (lf 12214599734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 15906611405) (lf 3490065)) (node (node (lf 113811198828687) (lf 14362034262) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446953) (lf 16443416725) (lf 3260743)) (node (lf 118208171548823) (lf 66524816023593) (lf 106994141370980030466244642) (lf 3539321)) (node (lf 1288046537603203086) (lf 56630687948871) (lf 7852679251) (lf 13087522846))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 129204227498123) (lf 62127843434573) (lf 3473695)) (node (node (lf 1204243) (lf 983130) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 118761685926038) (lf 3539287)) (node (lf 7896026205551422750854) (lf 103916399648923) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 811043) (lf 7896134315035445444742) (lf 16443662517) (lf 12482723875)))) (node (node (node (node (lf 1204359) (lf 1335408) (lf 1204359) (lf 1204359)) (lf 30239724199943) (lf 14027399305) (lf 1810621)) (node (node (lf 918828892453707914) (lf 13826023502) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992683) (lf 50033618214931) (lf 3522863)) (node (node (lf 7748434236364146507923) (lf 133056342933606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 119311240331416) (lf 3457383)) (node (lf 50029859659787) (lf 12684992669) (lf 128108541542568) (lf 10201333784))) (node (node (node (lf 4764917767) (lf 126455514972206) (lf 4764917767) (lf 4764917767)) (lf 6715398561535624495238) (lf 6241755211) (lf 3350935)) (node (node (lf 87420906365063) (lf 983107) (lf 87420906365063) (lf 87420906365063)) (lf 96768768688294) (lf 6241820693) (lf 3440961)) (node (lf 30238650327059) (lf 101167352135830) (lf 12839352759550854397980) (lf 3506545)) (node (lf 10478164998020038606868) (lf 11953940565911115726914) (lf 13429720636300764741676) (lf 10469720092))) (node (node (node (lf 84122371432583) (lf 128655075131446) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 1504246261309063238) (lf 3293461)) (node (node (lf 7600842271574581174410) (lf 126458199326806) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318457409704) (lf 48934106587159) (lf 3359055)) (node (lf 100615985488019) (lf 101717040857256) (lf 8929278099347788546210) (lf 3416479)) (node (lf 87421577519247) (lf 98531217785703672605851654) (lf 134706483585203) (lf 10603986974))) (node (node (node (lf 13624254603) (lf 133053390143546) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 53331750412305) (lf 3195173)) (node (node (lf 1812127763) (lf 15704342624) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 53332287348821) (lf 3539291)) (node (lf 10330573028832560988180) (lf 103366643826858) (lf 127558852821190) (lf 128652524994576)) (node (lf 1859747) (lf 5436416071) (lf 1693419988130267192) (lf 1335363)))) (node (node (node (node (lf 1335435) (lf 1335416) (lf 1335435) (lf 1335435)) (lf 88859811084653856798556166) (lf 1663051) (lf 134156258083004)) (node (node (lf 43432789811215) (lf 1597530) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 133604958691475) (lf 3326259)) (node (node (lf 46731190542357) (lf 15704457322) (lf 46731190542357) (lf 46731190542357)) (lf 16443220149) (lf 6241869851) (lf 3228009)) (node (lf 102814874558611) (lf 175926223011888) (lf 7315742795) (lf 10201464856))) (node (node (node (lf 11208302727) (lf 11677925422) (lf 11208302727) (lf 11208302727)) (lf 8486322024707295297670) (lf 5436448781) (lf 3514795)) (node (node (lf 113810124972175) (lf 13825212494) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 14832804051) (lf 3547567)) (node (lf 47832447049751) (lf 1515577) (lf 53332555800657) (lf 3309941)) (node (lf 12684861589) (lf 1745097) (lf 1067481769849749676) (lf 133051376877596))) (node (node (node (lf 92919001391241) (lf 12482773050) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 114912858300615) (lf 3424537)) (node (node (lf 10035389090457605750796) (lf 14362280022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1466419) (lf 1540279456911474710) (lf 3539279)) (node (lf 118208171532423) (lf 1531963) (lf 958565) (lf 86871082516496)) (node (lf 10671562897) (lf 113812943986823) (lf 134156727763122) (lf 128653464518686))) (node (node (node (lf 11476885643) (lf 13825065024) (lf 11476885643) (lf 11476885643)) (lf 1417261) (lf 62128917192777) (lf 3326245)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 66526426882121) (lf 3408225)) (node (lf 14563877001) (lf 102816283967642) (lf 1908841) (lf 85772107743256)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 942187) (lf 14362001443)))) (node (node (node (node (lf 873787397950750854) (lf 11677491246) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005338443943) (lf 99740291233316286277107722) (lf 3219847)) (node (node (lf 43433863536651) (lf 15435874371) (lf 43433863536651) (lf 43433863536651)) (lf 26941189316623) (lf 1744981) (lf 3473719)) (node (lf 954862087519248530) (lf 1396146674501730326) (lf 12765561280206010400794) (lf 3244397)) (node (lf 711654513434574986) (lf 614467) (lf 130307900334251) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (lf 2751782921) (lf 15906480331) (lf 3293449)) (node (node (lf 113811198697611) (lf 128656685744206) (lf 113811198697611) (lf 113811198697611)) (lf 62126769446959) (lf 16443449557) (lf 3293509)) (node (lf 100615582834835) (lf 66524816023607) (lf 193520556769360) (lf 3424633)) (node (lf 1288046537603203086) (lf 1026937276964864194) (lf 1657386792527724592) (lf 100066161770526))) (node (node (node (lf 2885787659) (lf 117660227125306) (lf 2885787659) (lf 2885787659)) (lf 102816082665643) (lf 114363102478478) (lf 3391773)) (node (node (lf 14026940559) (lf 15435874394) (lf 14026940559) (lf 14026940559)) (lf 102816619602099) (lf 119311441748119) (lf 3359063)) (node (lf 7895918115861830975622) (lf 3959840811) (lf 2007269) (lf 102264245534736)) (node (lf 10470228112) (lf 127008023109831) (lf 66528306159701) (lf 11677319203))) (node (node (node (lf 15944059559947) (lf 827456) (lf 15944059559947) (lf 15944059559947)) (lf 7315234859) (lf 101553901283135817486237712) (lf 3162411)) (node (node (lf 12013707411) (lf 917605) (lf 12013707411) (lf 12013707411)) (lf 3825639445) (lf 53332287234073) (lf 3514795)) (node (lf 17044376608787) (lf 35738222026781) (lf 66527500755017) (lf 95667712540696)) (node (lf 1417385) (lf 5973286921) (lf 876603) (lf 786467))))) (node (node (node (node (node (lf 155659) (lf 15704342563) (lf 155659) (lf 155659)) (lf 1876149) (lf 13490512009) (lf 2007229)) (node (node (lf 112711552868493) (lf 16241279040) (lf 112711552868493) (lf 112711552868493)) (lf 7315365933) (lf 50033618231379) (lf 3440943)) (node (node (lf 12013756563) (lf 1876088) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 119311374647496) (lf 3342691)) (node (lf 32437673615379) (lf 12685107373) (lf 108807751488355205353373736) (lf 113259898847256))) (node (node (node (lf 2617368583) (lf 11677728814) (lf 2617368583) (lf 2617368583)) (lf 127005875364007) (lf 927853687049044106) (lf 3293443)) (node (node (lf 87420906365067) (lf 1597552) (lf 87420906365067) (lf 87420906365067)) (lf 97318524510375) (lf 7852466261) (lf 3350935)) (node (lf 30238650343447) (lf 100617327796375) (lf 51133398229021) (lf 3441009)) (node (lf 51129237020685) (lf 1728707) (lf 129758144315562) (lf 13087506460))) (node (node (node (lf 40133852274697) (lf 12214640694) (lf 40133852274697) (lf 40133852274697)) (lf 12416524455) (lf 14832738445) (lf 3522833)) (node (node (lf 6420178585566483398790) (lf 14362083414) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446929) (lf 9003002018649834406036) (lf 3293511)) (node (lf 100615582834823) (lf 66524816023577) (lf 133606435250403) (lf 3187075)) (node (lf 10671579287) (lf 47834057990151) (lf 7852679219) (lf 113260301500446))) (node (node (node (lf 2885902347) (lf 126456320278586) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 53331750412361) (lf 3490079)) (node (node (lf 1543675923) (lf 827488) (lf 1543675923) (lf 1543675923)) (lf 133603213631667) (lf 118761685827734) (lf 3211609)) (node (lf 1253401) (lf 103916399583387) (lf 1612345848116068390) (lf 9664413712)) (node (lf 1368227) (lf 8486430125394151096454) (lf 1103514964915290292) (lf 12483584058)))) (node (node (node (node (lf 1335431) (lf 16241279011) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 15638143177) (lf 16443613405)) (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (lf 11611234445) (lf 102158438020455122562727954) (lf 3162419)) (node (node (lf 1220629) (lf 15436021862) (lf 1220629) (lf 1220629)) (lf 12685090997) (lf 6241869907) (lf 3506535)) (node (lf 50031738740763) (lf 35738222010417) (lf 128108407095464) (lf 10201374744))) (node (node (node (lf 4765048839) (lf 128654538260526) (lf 4765048839) (lf 4765048839)) (lf 8486322024707362447522) (lf 5167996941) (lf 3416479)) (node (node (lf 96216999387271) (lf 1597560) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 7852433429) (lf 3473729)) (node (lf 47830836371475) (lf 828762948696850582) (lf 14832803997) (lf 3539313)) (node (lf 10478164998020038606860) (lf 1646787) (lf 15906726093) (lf 126454307012636))) (node (node (node (lf 92918464454791) (lf 12214730806) (lf 92918464454791) (lf 92918464454791)) (lf 12416524425) (lf 1504246261309063182) (lf 3211543)) (node (node (lf 7600842271574581174406) (lf 128657222615126) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 97318457409680) (lf 47834326425623) (lf 3440975)) (node (lf 118208171532435) (lf 101717040857240) (lf 827491) (lf 3383707)) (node (lf 87421510402190) (lf 98531217821732469624815622) (lf 133605898215603) (lf 10604027934))) (node (node (node (lf 10403045515) (lf 12483231802) (lf 10403045515) (lf 10403045515)) (lf 6862972516324592599178) (lf 62127843434513) (lf 3227941)) (node (node (lf 3422740499) (lf 917600) (lf 3422740499) (lf 3422740499)) (lf 8929043885775664726162) (lf 66526426882133) (lf 3244381)) (node (lf 10330573028832560988168) (lf 103366643826842) (lf 127558852821158) (lf 9664593936)) (node (lf 368681) (lf 5973286983) (lf 1693419988130136120) (lf 1597603)))) (node (node (node (node (lf 1597579) (lf 100067235512366) (lf 1597579) (lf 1597579)) (lf 88859811120682653817520134) (lf 50033081294923) (lf 3162371)) (node (node (lf 43433863553039) (lf 786499) (lf 43433863553039) (lf 43433863553039)) (lf 15906349229) (lf 133605092909203) (lf 3424565)) (node (node (lf 10182981059645553156114) (lf 16241279088) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1499191) (lf 6107586635) (lf 3309929)) (node (lf 102814874558603) (lf 175926222979120) (lf 7315742763) (lf 133051108442136))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 7315628109) (lf 3547567)) (node (node (lf 113811198713999) (lf 13825253454) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622125) (lf 16443416787) (lf 3178821)) (node (lf 84022336846697872777953286) (lf 35737953558581) (lf 1585320401323098192) (lf 3342709)) (node (lf 14832607389) (lf 1876169) (lf 62129454063665) (lf 10469965852))) (node (node (node (lf 110511187435657) (lf 12482797626) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 114912858300559) (lf 3490073)) (node (node (lf 10035389090457605750792) (lf 786522) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225475784723) (lf 1540279456911376406) (lf 3178833)) (node (lf 118209782210711) (lf 4094124083) (lf 1876195) (lf 10939924496)) (node (lf 10537345169) (lf 127008023060679) (lf 1099011914909499570) (lf 10604118046))) (node (node (node (lf 13624369291) (lf 14362001472) (lf 13624369291) (lf 13624369291)) (lf 3288703019) (lf 53331750363153) (lf 3162407)) (node (node (lf 5570453523) (lf 15436914790) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 66526426882073) (lf 3440993)) (node (lf 14564139161) (lf 1548349) (lf 66528037642343) (lf 86871619387416)) (node (lf 1384611) (lf 7047094345) (lf 942171) (lf 14362632278)))) (node (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 129206509478091) (lf 3227907)) (node (node (lf 25840603750407) (lf 15436636262) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417126) (lf 5973385299) (lf 3506487)) (node (lf 954862087519273109) (lf 1396146124410372118) (lf 1810525) (lf 3309933)) (node (lf 837755303000948874) (lf 680003) (lf 130307900137643) (lf 95667980976156))) (node (node (node (lf 11208417415) (lf 113261912113206) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 13758980237) (lf 3326217)) (node (node (lf 96217938911367) (lf 13825343566) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688721) (lf 14564368533) (lf 3342661)) (node (lf 118207768879251) (lf 66524279136281) (lf 1585320401323098192) (lf 3449251)) (node (lf 157232243359766) (lf 1630279) (lf 1657386792259289136) (lf 102265185058846))) (node (node (node (lf 5033271307) (lf 12482986042) (lf 5033271307) (lf 5033271307)) (lf 129204361732267) (lf 114363102445710) (lf 3359007)) (node (node (lf 14026940557) (lf 15704342618) (lf 14026940557) (lf 14026940557)) (lf 133602945179827) (lf 119311441649815) (lf 3424599)) (node (lf 7896026205551489900690) (lf 3959840795) (lf 1892455) (lf 9664200720)) (node (lf 319523) (lf 118211393151111) (lf 13724918087124272316468) (lf 11678277678))) (node (node (node (lf 24740957921293) (lf 1876032) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 114912858316945) (lf 3244331)) (node (node (lf 14161191059) (lf 1876080) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 66526963769369) (lf 3539297)) (node (lf 17044376608779) (lf 35738221977629) (lf 66528037642313) (lf 100065759117336)) (node (lf 1482921) (lf 7047028745) (lf 745531) (lf 1335392))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704809578) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1026919682631073954) (lf 14564335817) (lf 1941725)) (node (node (lf 918820095555379338) (lf 983104) (lf 918820095555379338) (lf 918820095555379338)) (lf 7315234829) (lf 47834460741651) (lf 3457327)) (node (node (lf 14161240211) (lf 128658296356966) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 119311374647448) (lf 3359079)) (node (lf 50029859659795) (lf 12685107357) (lf 128108608430249) (lf 117657945423896))) (node (node (node (lf 4764852231) (lf 11677769774) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 1053954476615417994) (lf 3318163)) (node (node (lf 96216999387275) (lf 16241279043) (lf 96216999387275) (lf 96216999387275)) (lf 97318524477583) (lf 5973385237) (lf 3375425)) (node (lf 47830836387863) (lf 828762948696850582) (lf 53332555767837) (lf 3457393)) (node (lf 51131384569877) (lf 1859779) (lf 129207784521898) (lf 113260167282716))) (node (node (node (lf 9740205152083120300038) (lf 15369420854) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637749927) (lf 8707854109071898132620) (lf 3391763)) (node (node (lf 7600770206283894702214) (lf 14362124374) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97318524526737) (lf 1761367) (lf 3162443)) (node (lf 118207768879239) (lf 101717107974297) (lf 8634112179769926238370) (lf 3219847)) (node (lf 10671579279) (lf 56630151012359) (lf 134706483716307) (lf 117658348077086))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 62127843434569) (lf 3522847)) (node (node (lf 1812111379) (lf 1876064) (lf 1812111379) (lf 1812111379)) (lf 133602945163411) (lf 118211594469526) (lf 3359067)) (node (lf 31337759301641) (lf 102816351084699) (lf 1612345298024710182) (lf 9664462864)) (node (lf 1400995) (lf 8486466154191170060422) (lf 66527500640313) (lf 524323)))) (node (node (node (node (lf 1597575) (lf 16241680498) (lf 1597575) (lf 1597575)) (lf 56628003266567) (lf 14564270217) (lf 16443613373)) (node (node (lf 25839664226315) (lf 14362894422) (lf 25839664226315) (lf 25839664226315)) (lf 15906218155) (lf 133605092925651) (lf 3277107)) (node (node (lf 15944596496403) (lf 15704391786) (lf 15944596496403) (lf 15944596496403)) (lf 16443187381) (lf 6241869899) (lf 3539303)) (node (lf 85232590957988797898440714) (lf 1441187618913452080) (lf 1925227) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 11677859886) (lf 9597689991) (lf 9597689991)) (lf 8486285992611741450374) (lf 6241787981) (lf 3449251)) (node (node (lf 113809185431687) (lf 117661569302606) (lf 113809185431687) (lf 113809185431687)) (lf 96768768655502) (lf 102762974726248130400632852) (lf 3506497)) (node (lf 30238650327047) (lf 101167352037526) (lf 14832738461) (lf 3178869)) (node (lf 10537361557) (lf 1745091) (lf 15906726061) (lf 128653330300956))) (node (node (node (lf 92919001325703) (lf 133053121708086) (lf 92919001325703) (lf 92919001325703)) (lf 15637881001) (lf 1504246261309030414) (lf 3277079)) (node (node (lf 7600842271574514024582) (lf 14362214486) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 97318457376912) (lf 1540279456911474758) (lf 3457359)) (node (lf 118209782145171) (lf 101717040758936) (lf 860261) (lf 83572547584016)) (node (lf 10671595673) (lf 118211393167559) (lf 134156727894226) (lf 15369224222))) (node (node (node (lf 11476787339) (lf 548928) (lf 11476787339) (lf 11476787339)) (lf 8633859947400709554314) (lf 62128917192781) (lf 3260709)) (node (node (lf 5570224147) (lf 16241279072) (lf 5570224147) (lf 5570224147)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3318163)) (node (lf 14563877015) (lf 103366643761306) (lf 127558852591782) (lf 133050571571216)) (node (lf 434217) (lf 7047028807) (lf 1693419987324829752) (lf 13825064995)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 58829174317131) (lf 3187075)) (node (node (lf 25840603750411) (lf 1597536) (lf 25840603750411) (lf 25840603750411)) (lf 8707709976289488486540) (lf 963886882651390098) (lf 3359031)) (node (node (lf 117108525703317) (lf 983152) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828646) (lf 6107586587) (lf 3342697)) (node (lf 102815008776339) (lf 1597507) (lf 7181262891) (lf 10201530392))) (node (node (node (lf 10134610055) (lf 12214337590) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 14027432139) (lf 3383707)) (node (node (lf 96217938911371) (lf 15369617486) (lf 96217938911371) (lf 96217938911371)) (lf 35737416622121) (lf 14295916693) (lf 3195205)) (node (lf 84023517546404981246148614) (lf 35737953558569) (lf 193520556802136) (lf 3252619)) (node (lf 8117414155484147122316) (lf 1745101) (lf 1657386792527921232) (lf 10940039198))) (node (node (node (lf 110512261177481) (lf 13087752250) (lf 110512261177481) (lf 110512261177481)) (lf 32438747504683) (lf 113813078204559) (lf 3522841)) (node (node (lf 10035389090457605734408) (lf 827482) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 63225610002451) (lf 1540278906820018198) (lf 3342675)) (node (lf 118209782145159) (lf 4094124075) (lf 1908965) (lf 95667175669776)) (node (lf 10604478616) (lf 118210990497927) (lf 133605831098546) (lf 133051511095326))) (node (node (node (lf 13624500363) (lf 737344) (lf 13624500363) (lf 13624500363)) (lf 4094009387) (lf 62127843385361) (lf 3211559)) (node (node (lf 82814444134824463330082835) (lf 15704342629) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852171315) (lf 66526963769429) (lf 3473761)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 62129454243913) (lf 10200834072)) (node (lf 1417379) (lf 5436416009) (lf 942139) (lf 737315)))) (node (node (node (node (lf 1006706695) (lf 113261375242286) (lf 1006706695) (lf 1006706695)) (lf 127005875314855) (lf 113813212455051) (lf 3252619)) (node (node (lf 43432789794823) (lf 15704342595) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417102) (lf 6241820755) (lf 3522871)) (node (lf 1237015) (lf 101717107957927) (lf 53332555817045) (lf 3342701)) (node (lf 1286173) (lf 811075) (lf 129207851638955) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 14832771277) (lf 3293453)) (node (node (lf 113810124955783) (lf 133054732320846) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446957) (lf 16443482325) (lf 3162439)) (node (lf 87421443301511) (lf 35737953542169) (lf 1859683) (lf 3473785)) (node (lf 157232243359758) (lf 56630151028807) (lf 1990771) (lf 10603724830))) (node (node (node (lf 1812062219) (lf 12483035194) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 113813011087502) (lf 3408159)) (node (node (lf 14027202705) (lf 917594) (lf 14027202705) (lf 14027202705)) (lf 102816485367955) (lf 118211661586583) (lf 3473751)) (node (lf 7896026202252887867526) (lf 3959775259) (lf 57731273252903) (lf 13087408144)) (node (lf 352291) (lf 127007486173319) (lf 13724904574675183108148) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 15435874368) (lf 42333143965709) (lf 42333143965709)) (lf 3288702989) (lf 114912858284177) (lf 3309867)) (node (node (lf 10403111059) (lf 16241279077) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 103972048106303450790821912) (lf 3162467)) (node (lf 32437673631771) (lf 35738221912093) (lf 66528037642281) (lf 102264782405656)) (node (lf 1876137) (lf 14027399367) (lf 1702423338423107642) (lf 1876131))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206248dc5510b55 0x1d7248ec2bd058a 0x247e48e87570576 0x16dc2de82810b55) (w 0x248e234844a9243 0x24862db85511241 0x52419585cb09c5 0x13bc3c9884d119e)) (q (w 0xccc1a2833b09d2 0x245c44185eb0bd2 0x78c2b149258bb2 0x101c1dd492783ba) (w 0x117c22e841d1253 0x2484230845a9257 0x116a496c429083a 0x1dc2497c45f07fe))) (q (q (w 0x118423f85bd058a 0x24ce1de85609263 0x24b41dd893108ba 0x24b645687270e16) (w 0x139424a81470035 0x10741dd83cf09c2 0x247c2de49318846 0x1c2c2b08909126b)) (q (w 0x158448649378e4e 0x24ee048829e9273 0x15843e8882b0ed2 0x1c8c31b86830e0e) (w 0x23b249ec91f0b7a 0x18c439f893d124a 0x1d343834925926e 0x159c49fc6a7126f)))) (q (q (q (w 0x179c10682b9072a 0x2424426882f0eda 0x1d3432e4941922e 0x6f44a2c6a71287) (w 0x21940c68395128f 0x179c2ba88db0fa2 0x252e39e86849293 0x253e14e894d8e12)) (q (w 0x2144419820d0ace 0x247c4a48951921a 0x11f449289419282 0x9a4135845b08c2) (w 0x4f40a1801b00de 0xf741ed83bd0292 0x47c29f85a504aa 0x10742d085c709c6))) (q (q (w 0x156c2f083cf0776 0x76a492c4e90c02 0x46422d81b708fa 0x44037807300d2) (w 0x111c23e89409293 0x3fc1b6826d051a 0x9544a4801b029a 0x15d44784941823e)) (q (w 0x13f43c7495391d2 0x1a9a4abc57512ab 0x25141c949598e9a 0x6341bd895b837a) (w 0x238c3ec886d0f6a 0x257648f895312ae 0x245c47684fd0f25 0x6dc23e895c92bf))))) (q (q (q (q (w 0x1cc135806908b6 0x55408c801b00de 0x14fc2d28941029e 0x257c08f841d0b42) (w 0x25060c681bc8233 0x257647187d910da 0x24f24b0c06f0189 0x9544b0845b08c2)) (q (w 0x252400d493d92be 0x3fc1b64949829a 0x21400d826d12c7 0x11f422d844700de) (w 0x168429f8119127a 0x21620e85a51292 0x2d408cc47d08b5 0x17ac318873e927b))) (q (q (w 0x158419d89658e16 0x259e47488f11086 0xe544b4c6350d61 0xb144b6c70f12d7) (w 0x1df43a785610676 0x19824b7c4fd0f1e 0x24e44ae87090e7a 0x23a249cc96712de)) (q (w 0x1aba4aac90d12aa 0x25be33283950c66 0x1dc44ae8339058a 0x24e42ba88510f2e) (w 0x6c0a7893d12aa 0x2524042826904ce 0x138c08f892512be 0x168429f85c70b92)))) (q (q (q (w 0xf741dd841d0b4a 0x156c1de83db079e 0x181430186010bb2 0x21627485e30bc2) (w 0x2574492c17906d9 0x1a9c31b865d037a 0x1dc419c82c5072a 0x24e642887d90f2e)) (q (w 0x1aac4b8c73d0e75 0xe544bac5eb12e7 0x1df43a7833b058a 0x25de49c857509fa) (w 0x25e639d873d0e49 0xb142f5897b8b7a 0x210c3b389530676 0x118423f897711e2))) (q (q (w 0x54c2b8845d12aa 0x257c01e8157006e 0x1074498801b0776 0x171c08f85a10846) (w 0x138427284950b96 0x17642ad84e9010a 0x2162f086050c02 0x11fc3b382c50729)) (q (w 0x217a4bbc03708ba 0xdb40de897d831a 0x6c0a680ff0f96 0x107446a83bb12ee) (w 0x142a4bfc11f0846 0x11642e384e1080e 0x26062f086010b42 0x199c2f686350e85)))))) (q (q (q (q (q (w 0x25dc00d810112fe 0xeec21183450bb2 0x15aa4bbc55b083a 0x15cc4a989838a8a) (w 0x125400d498591da 0x117427084e5006e 0xa7a4c3c409081a 0x3040578825123e)) (q (w 0x24ac24a808d0036 0x9544bb84e509ce 0x23b430286010b46 0x1aac39c86370d06) (w 0x26142f8873b0c5e 0x2143c583450bb2 0x108c2ad85e111e2 0x25fc27349779302))) (q (q (w 0x1aac4bb85c70b92 0x1cec31b862f0cba 0xd144c085f10e72 0x18142ec855b0f16) (w 0x23c447680850bc2 0x1bc2d24977930a 0x51c1dd801b083a 0x139c281892b027a)) (q (w 0x140c1dd497f89c2 0x168420e89311313 0x18042ad897f0b8e 0x1d34341497f8bc2) (w 0x17a414f87391317 0x26363c7877b0aea 0xa7c2f885751055 0x18dc31786830e76)))) (q (q (q (w 0xd141ca86a70d56 0x49449c498d931a 0x263442887d90f2e 0x250c39c498f923e) (w 0x264e2f681c11323 0x1f543c9833b024a 0xcc44c78917109a 0x30405780bf0072)) (q (w 0x156c49584db011a 0x1cf437a498f8bb2 0x14ec4cbc73b132b 0xcec4cdc5ed1333) (w 0x245c4cfc84d133b 0x268e37a853a9343 0x1dd42ba83450be1 0x15d42f445f18fa2))) (q (q (w 0x236c0c68864934b 0x6f40bc836d134a 0x14ec37886370cba 0x268c317873b0be2) (w 0x118423f89a11272 0xc40ab81530822 0x6c4c784e5023e 0x18142ec84950b96)) (q (w 0x261c2b58977010a 0x156c2f0841d0776 0x9544bf89810846 0x6a2f8c6010b46) (w 0x24ac0808939806e 0x17c427084e70bae 0x260421185e10ab6 0x250c37845f192fe))))) (q (q (q (q (w 0x14ec4c7c1c112ef 0x26924d3c7d11347 0x17f443649a99332 0x26944d6c8e31357) (w 0x213419d85ec935f 0x18dc39c89af122e 0x1ef24d7c1c10cba 0x26ce3e489b18bfa)) (q (w 0x1d3439c49af935e 0x1f441a28992936b 0x53c4d7890d0f1e 0x23401b801b029a) (w 0x139c1b5892b023e 0x171c2e4859f09c2 0x260421185f10a8a 0x18142ec855b12fe))) (q (q (w 0x21222f8c0850bc2 0x1d343784981933a 0x26764bb853a9327 0x24dc39c495d92ba) (w 0x15d44d28561135f 0x237c2fe8868936f 0x26ee4db89ac9373 0x236c4dec5fd10c9)) (q (w 0x26ee4dc89bb137f 0x270648484790ed1 0x26ee1ed83bd1375 0x7cc35d86ef0ce1) (w 0x26ea4e2c3ab1387 0x18042d0853f0bb2 0x156c1e783bb083a 0x17b44b983949377)))) (q (q (q (w 0x20ac19d82bb138f 0x2726484890d1092 0x159c4e5c6310e15 0x20bc2f6820d0e7e) (w 0x254239fc9b70676 0x273648b88330576 0x1cfe4db873f1099 0x26ec13389c9139a)) (q (w 0x9541ed83bd0bb2 0x10742d0853f0b4a 0x18042ad83cf0776 0xcc4122832a9377) (w 0x81c00d814f139f 0x8ba4e8c26104d6 0xcac122820704ba 0x26740de49d38662))) (q (q (w 0x21a43ea818d13ab 0x2443b449d791be 0x26dc41587d1134e 0x118423e895d13ae) (w 0x6c037826908b6 0x47c0a48949029e 0x17644dd89d113a6 0xf741ed83bd0c0a)) (q (w 0x18042d0853f0b4a 0xf3c1dd841d0c06 0x26dc47449498ab6 0x17244a488ed11e2) (w 0xeec20e85a10a7e 0x17c41de83db079e 0x18042ec855b010a 0x168a042c5e30bc2))))))) (q (q (q (q (q (q (w 0x216a2f8c1e703d6 0x257617489498bfa 0xbac10682671041 0xb944a449a7907e) (w 0x8ac173801a9377 0x81c22e825d0072 0x15c42b582470812 0xdb44a449d187a2)) (q (w 0x256434149d7820e 0xa8c4ecc39512b3 0x172c4eb49db8576 0x230c2f08605092e) (w 0x275e30085f1010a 0x17ac4dac9b50d2d 0x20fc4d3833b062e 0x15d44ae89bb05a6))) (q (q (w 0x275c2eb89d11196 0x108c20e88c30776 0x17642ad85a10b46 0x233c46985e30bc2) (w 0x257630085f1010a 0x9ac0de818d10b5 0x108c31785a50cc2 0x158c3e3801b0e12)) (q (w 0x82408f8141028a 0xccc3c383290656 0x17c44d285eb09fa 0x1bc49c49a78aea) (w 0x252249cc59f08be 0x824198893906d6 0x1c1c2b08563077a 0x17c44d387390c6e)))) (q (q (q (w 0xdaa4a4c5750a7e 0x17f4410885b04ce 0x18dc3838563041a 0x269e19d85eb0e72) (w 0x26462f589910379 0x1f1c1a2885b031a 0x3fc0a5878706da 0x158a4ddc11f0276)) (q (w 0x824199896592ca 0x25244dd83310656 0x15d446189a7107e 0x14fc2a285c91196) (w 0x234c46288cf12ba 0x17c430285d9010a 0xe9c2d040858c02 0x180404289498746))) (q (q (w 0x118427e853a810b 0x137c0a484590f22 0x118427489a892bb 0xef422c84e5134f) (w 0x15d419882090aca 0x275e04681c09377 0x137c0aa845f0fa6 0x197438389bb023e)) (q (w 0x17ac199832a9377 0x18dc378873912ba 0x16324aec5751376 0x15ac22c821f0812) (w 0x257448383db0ae2 0x244c48785d90ab6 0x91c2c6495d91d6 0x15ac22c84091377))))) (q (q (q (q (w 0x24d24eec3db0ae2 0x116405780c108c2 0x1cc00d83dd08be 0x17f4433836b06da) (w 0x17ac39d862f0e4a 0x12544ae884b0676 0x201c30285d90bae 0x241c48985751142)) (q (w 0x243c2ad88cd13ba 0x269c22c495d810a 0x52442549a789c2 0x13f419d84e30f22) (w 0x15d44d285eb09d2 0x13dc28f853693bf 0x1c6449084730756 0x150c37f86170d6a))) (q (q (w 0x1c1c37a87250ac2 0x1ce439d86370c5e 0xf3c1dd842913be 0x25742e589a7077a) (w 0x20142f085bf0bb2 0x23ac47b88a1113e 0x277448389130aea 0x214487855b119a)) (q (w 0x1172490c08511ba 0x1c400d495d806e 0x10dc49449a7806e 0x269c4efc45d13bb) (w 0x278627084e70202 0xba44f1c5fd10cd 0xf741dd841f0036 0x175c46e89e1079e)))) (q (q (q (w 0x228440385e10ab6 0x27864908085119a 0x27961dd841f0035 0x241a4f3c3cf07ba) (w 0x15c427484791352 0x2bc01c84e50ed6 0x10dc00d845d006e 0x27a64508807083e)) (q (w 0x278a4f5c74d0e45 0x27a4213807506da 0x12542e588dd13ce 0x17642ad892113c2) (w 0x228440385e10c0a 0x23344758913121e 0xec42134921810a 0x1c44d3813d0a16))) (q (q (w 0x139c27089dd08ba 0x50c4d187d293c3 0x23423084070a16 0x47c4f0845f08b2) (w 0xf6c27084e709d2 0x233449085470b8e 0x21440388a111d6 0x20b2042c5e10ab6)) (q (w 0x15bc10482250542 0x241c19d85731096 0x1cec4d285ed0bd2 0x1bd431b862f0d06) (w 0x2486162853b0de2 0x11f44f0c47f0775 0x1184490876b13cf 0x156c22f8459011a)))))) (q (q (q (q (q (w 0x7ca4f4c8a10bb2 0x87c338820704e6 0x212c35d832f0c4e 0xcec1a0857d0756) (w 0x47c48382410666 0x26942f685e9090a 0x1b6c39d84cf09aa 0x1bc437a86370c5e)) (q (w 0xffc1dd84290a76 0x20142ec855b08c2 0x23dc450889f100e 0xeea139c3bd09de) (w 0x241c03c83d1088e 0x1cec32089a501a6 0x1bd437b862f0c62 0x17642ad82c50a76))) (q (q (w 0x145c26740799142 0x111e32e86db037e 0x1f4c29d86f10c6e 0x13bc03c876b0166) (w 0xcaa03cc08d077a 0x212c09d862785ce 0xccc1a2833b0f22 0x18dc353839513db)) (q (w 0x1f4c00d82bb088e 0x2d405980a9105a 0xec03c84790ed6 0xef4139845b011a) (w 0x180c30088dd13d2 0x228440385e30bc2 0x23ac48984ef121e 0x7543c84079810a)))) (q (q (q (w 0x148c1a2876b0f5e 0x14ec29b85ed08f2 0x9ce2ec86f10e72 0xccc19d86271095) (w 0x175c2b48330888f 0x143429b462785ce 0x17b439d862f0dea 0xeec20f801b088e)) (q (w 0x26dc48383d107be 0x1ad430b86ff0a86 0x156c239846f0756 0x201c40285bf0bb2) (w 0xef447b88a1113e 0xf441ef89e4883f 0x26942f68907088e 0x14ec37a862f0e76))) (q (q (w 0x1354242811f083e 0x9cc31b86db099e 0x201c2f085d90ab6 0x244c277890f1142) (w 0xef403c808511d6 0x11e4490427391ba 0x107e04680af0ed6 0xcec2b782291095)) (q (w 0x1cec4d285ed120e 0x102429d86f50c5e 0x117423084370776 0x22842ec855b083e) (w 0x23741b789e2883f 0x109a4f1c07500ee 0x111a4f2c8a1086e 0x1cec0e085ed023e))))) (q (q (q (q (w 0x1bd431b862f0cba 0x2cc3e9853b0de2 0x111e04689210ed6 0x20b415d89ed138d) (w 0x111c23c876b016a 0x278c00d89e508ba 0x176403c8273083e 0x228440385e10c0a)) (q (w 0x23ac48984ef121e 0x1bc429d4079810a 0x1b6c23082738c6e 0xf9a223c45b083f) (w 0x1514490c45f125e 0x108c2d285a100de 0x26dc4cf49e38012 0x259a4cfc4ef1302))) (q (q (w 0x26b24b3c8ed12a6 0x259c4cf89cd04ce 0x14fc2e484610662 0x16942d0845b04aa) (w 0xfc01d83bb083a 0xef41ef83d30082 0x6c2f085d90ab6 0x18042f884c713c6)) (q (w 0x954060895092cf 0x10a4a8c5a508be 0x199a4cfc4550816 0x27a60df89e58c6a) (w 0x238c2cf836b1355 0x9542d149ed8c0a 0x117406089cd13da 0x254420e83bb133e)))) (q (q (q (w 0xb142f086010ab6 0x175a4a8c331122e 0x10744f0499f892e 0x2736057845f08ba) (w 0x19b44f0c7370e35 0x1ae24f6c1f30b56 0x27861d585ab13c2 0x16ec2758521050a)) (q (w 0x1c8c1c9853b0a72 0x190a4f7c6a70de2 0x16ec06b872b0df6 0x7b414282830092) (w 0xe541c982f90702 0xa1c06b41ed858a 0x16ec2bc85ab0092 0x18c43208727125a))) (q (q (w 0x1a8438d81ed0d5a 0x1ae430d861f0c72 0x148429183ab0d6e 0x14ec29c84f109d6) (w 0xb1423c85fd1156 0x145c0d441ed9206 0x13c40b3816909a6 0x148c03f80d70092)) (q (w 0x1a8438d83810b56 0x19b430d861f0c72 0xbe414281f30cd6 0x16ec1ca83930af2) (w 0x190439386af0b7a 0x18b431886330cb6 0x7b437986f70df2 0x22ac4f786370db6)))))))) (q (q (q (q (q (q (q (w 0x240c16284790bfa 0x99c15841699022 0x7b6106829c8353 0x99c172883310a2) (w 0x1a0c2d185d704aa 0x27bc0b486370a7e 0x17f443688ab003a 0x5a648182c508f2)) (q (w 0xa7c0bc825506dd 0x18dc32e8683037e 0x3043ec883313de 0x21b40b4808d017e) (w 0x238c1dd83e90bfa 0x278c00d841d092e 0x240c45585f1098e 0x27ba0b4c479058a))) (q (q (w 0x238c1e0829f1316 0x30401c89511066 0x24e429f85c9011a 0x16942d0845f04aa) (w 0x1dc4162847902d2 0x240c48b890d11e2 0x259c4e686051156 0x21426389e30036)) (q (w 0x178403c86010be2 0x25ec4d241698ab6 0xa0e2ba82c508f2 0x5141e0c2e50655) (w 0xcec4348793109a 0x17b42fe8333068a 0x15e637a862f0e76 0xccc19d832f1099)))) (q (q (q (w 0xe441782b9138e 0x117422c89a70182 0x11842bc853a8c37 0x13bc2ec82830c36) (w 0xcac17289bc8af3 0xccc1a2878f028a 0x1bd4317873b0bda 0x15e44e089810a76)) (q (w 0x236a2bcc4ef0bb2 0x13bc2bc88df0506 0x6c4b389cd0bb2 0x18042f884c713c6) (w 0x217a2bcc55b0bc2 0x5e40c6825506de 0x1f2c41281bf053e 0x117404680bf0182))) (q (q (w 0x1a0c39285bd08c2 0x1cec31b862f0cba 0x1c8a30dc2c50e72 0x9542de829d1316) (w 0x209422e85a308c2 0x82411180390b92 0x210c0a2832f0656 0x13d4199833b0f16)) (q (w 0xb1430d89a50bd6 0x23b44c288e911aa 0x6c30285d90af2 0x18042f884c713c6) (w 0x5e41b7457992ce 0x95430fc1bf0c37 0x23405f829f0ea6 0x1d5c2de846108ba))))) (q (q (q (q (w 0x17241b5462d923e 0x1d6c31682670b46 0x1db430286010bfa 0xb941b5462d8eca) (w 0x1a0c392862c8c87 0x1cec31b862f0cba 0x13bc2ba85e90e72 0x15e43b3876d0ed2)) (q (w 0x259c4e685d902d2 0x21426389e30036 0x178403c86010be2 0x27442c641698ab6) (w 0x15c42d185d7048e 0x125c0b485450ad6 0x178c2f0855b12ce 0x131c03c89e30be2))) (q (q (w 0x1e720b4c601010a 0xe541c881a30576 0x193c23d8135037e 0x1b0c30b86230daa) (w 0xac1e5842f0d7e 0x133c26985370732 0xe52015c4ef0a76 0x23b441281358576)) (q (w 0x237c29187b08347 0xac29b847908f7 0x1bd40d184ef0a76 0x18bc32e86db0d56) (w 0x17ac39c873b0c6e 0x245c4ed88328057 0xccc1a881650056 0x8ac0db83150656)))) (q (q (q (w 0x117412e828d011a 0x40c07e8107040e 0x91c20482090906 0x15ac2b885d70ae6) (w 0xeec1f483d113a2 0x15742a285a1083a 0x180c22485d90ab6 0x17c42f185e10c0a)) (q (w 0x2c30084c713c6 0x2482015c25501c6 0x175c4c6859f011a 0xb9c4e981030276) (w 0x95400585d90ab6 0x18bc35583948347 0xaec0d189c8851b 0x17c42f185d91056))) (q (q (w 0x68e48689090c02 0x15e609d82e713a5 0x13bc0d182671379 0x131c48688e911b6) (w 0x15e442041a38056 0x1dfa316c00b0f12 0x274c09d80ff06da 0x1412327c00b05ce)) (q (w 0x5dc046892b0802 0x3fc02982bb053e 0xdb4103881501f2 0x1df4174826104ce) (w 0x17f432788350eb2 0x269439c86370d06 0x178430285d90506 0x18042f8862d04aa)))))) (q (q (q (q (q (w 0x1e4a07cc55b0bc6 0xcec07c884d0af2 0x178c2ad84ef068a 0x2c30085f1098e) (w 0x3e619981a30056 0x274c07f836d1355 0x15e6471800b05ce 0x198a327c5fd11c5)) (q (w 0x6f4350c6870e52 0x8343ec829d0266 0x20cc0bc81970576 0x193c436826706da) (w 0x26b2361c91704aa 0x15e442886c305d2 0x178c302855b01f2 0x68c01586010be2))) (q (q (w 0x8344ec829c81f3 0x21b413388330576 0x245c2bc88510c9e 0x26a44d0457984aa) (w 0x1cfa361c45908c2 0x14fc2cf86c3077a 0x41c07f85d713a6 0x156c174826706da)) (q (w 0x17c42f186050bb2 0x2502361c00b0c02 0x49c31646d58266 0xe441ac81bd0266) (w 0x1172316c5fd0f92 0x205c26780b5077a 0x14dc23082bb0a1a 0x21743ad853b072a)))) (q (q (q (w 0xef4267462d8c5a 0x118438dc50d08ba 0x1d6c059853b0a6e 0xdec3d5473f90ba) (w 0x17f43b281d10722 0x26e4141862d0e7e 0x1b6c35586f50d86 0x1cec31b862f0cba)) (q (w 0x15e427785ed0e72 0x18142ec855b01f2 0xac30085f10bc6 0x65c1b640f98346) (w 0x17f442f41a385d2 0x18b630281a30af3 0x210c19d81331321 0xdb40bc80ff13a6))) (q (q (w 0x1f2c2fe885f05d2 0x23c44a988d50c5a 0x17642ad80f911da 0x18042f885e30c0a) (w 0x1172015c02b0016 0x1d6c07cc0b308fe 0x13bc4db8283077a 0x217c432886d10d2)) (q (w 0x17f407c87648c5b 0x3e64db8283077a 0x3e4361c5fd11b5 0x3e62ec864f09de) (w 0xab439d82b30519 0x1cfe2fe88de851b 0x17f446a40f981f2 0x176431680f91243))))) (q (q (q (q (w 0xdac30085a30a7e 0x4ec19540f98c0a 0xcec3c788490c5b 0x26942f68333068a) (w 0xd7c15d829e9257 0x23405a81bf1046 0x1d943e4847f08ba 0xa0c4db83bd0bfa)) (q (w 0x18dc32e86830d86 0x193c277892b0e72 0x17b4146822e8c9f 0xcc41958333048a) (w 0x6fc426811f011a 0x63427786d5037a 0x1e4c316884c851b 0x17b419983450676))) (q (q (w 0xa3432e86370e72 0x245c46f87d509de 0xa3600589210c9e 0x14dc316c513037d) (w 0x117432e86f5011a 0xef431b862f08fe 0x26dc39c873b0eb6 0x15d427785e90506)) (q (w 0x21b442e88690f7a 0x3e4146885f10ca 0x172420e836b0776 0x168c2d2853f0a8a) (w 0x17642ad81690056 0x17c404285e10c0a 0x1e44a480790c02 0x17f4429402b8c02)))) (q (q (q (w 0x175c083836d00f3 0x1e2042c871133e 0x11e429d40f985d2 0x2734141c75d02d3) (w 0x21407c801b07a6 0x269439d862f0dea 0x220c30285d910fe 0xeec21188770fd2)) (q (w 0x220430085a1083a 0x131c2ad85e110e2 0xac43c888709de 0x206434182a2810b) (w 0x1ce412e808d0c6e 0x8242f4820708ba 0x15c42b982470812 0x13bc04283d10ad6))) (q (q (w 0x221c43c85e30bb2 0xeec2d182550fd2 0x220430085a1083a 0x156c2f0802b10e2) (w 0x125407c85d6810b 0x5a43ae89cd0036 0x269439d862f0dea 0x15ac3c0887f09fa)) (q (w 0x21d41e7898712fe 0x108c20e83bb010a 0x18042ec855b0b42 0x221c44188710bc2) (w 0x21e444088770fd2 0xdac03c40858056 0x279c22c40f98b3e 0x1bd4141887101f2))))))) (q (q (q (q (q (q (w 0x26dc39d83bd0c5e 0x14fc2ec855b134a 0x6c135807881f3 0x24c41ee813d0b4a) (w 0x21d43c084e109c6 0x3e427484ef09fa 0x15142e385c910fe 0x221c3f48877010a)) (q (w 0x21c443c88811106 0x1814300855b0056 0x51c272402b8bc2 0x17e42fd885c80f3) (w 0x3e60c681be810b 0xca2141c9df08bd 0xa3610f856f049e 0x1ea22f8c5751269))) (q (q (w 0x230c3c38523039e 0x14ec29c84ef09fa 0x14ec2f385bc8c9f 0x1a9c3788723072a) (w 0x1976113856e8bcf 0x1b0e0f482e90035 0x1b5646183db11b5 0x732346c7450d19)) (q (w 0xcec18b47a982aa 0xffc20384e49257 0x24c64f58706925b 0x25e42dc49358b6e) (w 0x1c42d249398bde 0x1a840df4941855a 0x6fc1ba892492a3 0x18c435386630722)))) (q (q (q (w 0x1a0e34186870c6e 0xa824b3c1250381 0x198c4bdc6310d0e 0x8942b6497f8382) (w 0x26164a281c09303 0xe1c1b649878726 0x223c3fa801a931b 0x2054061883c9323)) (q (w 0x1f8405b801a933f 0x1be24d0c8151076 0x26a635789a78df6 0x1b3a4d5c3930a72) (w 0x1bec36849bd8e52 0x1a624e3c6890da3 0x25dc29c462f8c5e 0x1b9e3a686e69393))) (q (q (w 0x1fe400d49cd8de2 0x64c0ca87f99126 0x1fa400d49d190ba 0x225c00d47e990e2) (w 0x1f9400d47fd8ffa 0xf6c22c47e590ae 0x2626280898893a7 0x22c24ecc9a90725)) (q (w 0x22c24edc8230186 0x1a1a4efc7f90172 0x25ec35646878c62 0x6ee0dd87be92f7) (w 0x1a5a3ffc7ff0035 0x26d418d49e38e9a 0x27c64b985ec93df 0x1a9a4f9c9690725))))) (q (q (q (q (w 0x27de18d89f593c6 0xc6c4fcc6330d39 0x1cf436e49fb8cca 0x13544ffc66113fb) (w 0x280e3a686da9403 0x18bc3304a058e72 0x16f431a872c940f 0xc72358c6b11413)) (q (w 0x6a4fcc66513f2 0x1a2a3f0c83b0fc2 0x27f436646358c6a 0x20fc19d88d29417) (w 0x8941984a0d90ea 0x20fc2778850941f 0x280c3784a119086 0x285631986649427))) (q (q (w 0x210c43c833b11e1 0x18cc37c8538942f 0xb64311868e8c67 0x1fd410346238cde) (w 0x1ad41d547f59192 0x7cc31586729433 0xeac17d89c28c57 0x6c03682b085f7)) (q (w 0xdbc1b58105063e 0x1b2c227467384b6 0x286e2ad85d09387 0x1cc1b54a1d8aaa) (w 0x262c3784a1f86da 0x2e43f44a218542 0x7940f483309447 0x6640cb87f8944b)))) (q (q (q (w 0x28a613382aa944f 0x664515c0b70399 0x288e5118872945b 0x28be1d083a509cd) (w 0x16924e1c6371385 0x270c3784a3184ce 0x28ce06181cc9387 0x1b2a51ac5450b45)) (q (w 0x28e63788a378e9a 0x1172374c74b0dd1 0x26f43314a3b879e 0x1a664a58698947b) (w 0x117422c80710189 0x28fe1d083e69297 0x2372520ca010381 0x219e04288670bfa))) (q (q (w 0x15ba521c73d0d99 0x8941584a45844a 0x21941bd87ac948f 0x292e13282b09493) (w 0x29361d083a70ae1 0x702527c5750ac9 0x207400d4a5192de 0x289400d4a538fba)) (q (w 0x1fc400d4a25945e 0x99415647f19116 0x140424884e294ab 0x8be0f2822e8923) (w 0x295e09d82e30655 0x117c20384370901 0x18c43934a5988ba 0x152a52ec5bd14b7)))))) (q (q (q (q (q (w 0x297e00a80750b4a 0x298641084ef1065 0x298e2db89790bdd 0xd32532c3df08b9) (w 0xe521a6c34f03fa 0x83446d434f8572 0x117a534c84114cf 0x118422e4a6b87ba)) (q (w 0xc14186836c94db 0x29c634c82a294df 0x19a4539c7450c29 0x17aa53ac1f3000e) (w 0x176c2f64a778ae6 0x289c05587648bb7 0x29ee27e85ec94f3 0xe4a53ec6a70725))) (q (q (w 0x1a53fc29f12b2 0x28fa30ac6170c2a 0x13f429e461787fe 0x18dc34b83188a7b) (w 0x2a0601f845c8c6f 0x26d618d89b50bdd 0x185e22f861708b5 0x1e5a541c3750721)) (q (w 0x8b2542c3390676 0xcec40c422d83ca 0xcf42f64a87902a 0x29ee19e8a7a9513) (w 0x1522545c20d0acd 0x1a6a2a4c1eb0aaa 0x1d42d34a8d8c62 0x16a42d14a8f80e6)))) (q (q (q (w 0x1c42d34a9184aa 0x27d44954a9380de 0xcec1ca4a95872a 0x11e415e85bc952f) (w 0x2a6e2ba85ee9533 0x1ab24f5c9eb0d95 0x10415746318c62 0x2a7e13382ac953b)) (q (w 0xe54318c6310e4d 0x2a8e19d87be9543 0x2a96438833b1159 0xc62553c4bb0bc9) (w 0x2aae1c88aa993ea 0x2ab614582910559 0x1c2a557c2430559 0x1d14363470b951a))) (q (q (w 0x2a362b985ee8d8f 0x2ac641782b90ed9 0x2ac2559c2990576 0x280c3914ab1923e) (w 0x2ade19e8886956b 0x1c2255cc3cf09c9 0xf6c22f4abb8e7a 0x27be4f785ea957b)) (q (w 0x2afe01e804109cd 0x138c560c4b90775 0x288a561c43f125a 0xb42511c873017e) (w 0xf742734ac58402 0x2b260fd8350958f 0x17b2565c4b30775 0x7ec1664acd89ea))))) (q (q (q (q (w 0x278c39142cd859e 0x2b3e13482b0859f 0x1a2a568c0c308bd 0x914117468b9412) (w 0xcc4569c32b1413 0x1e0c3bc801a95ab 0x1e0e31783188ef3 0x1ad256bc7250b79)) (q (w 0x29ce1d5800714e6 0x17420fac1f50035 0xb941984ad98a7e 0x2b76199832895b7) (w 0xb941b94adf8412 0x151e2aa854695c3 0x15e0ff80570775 0x1caa4ecc9d90a6d))) (q (q (w 0x262403c4ae38df6 0x2b96278853680f3 0xc64573c9f50729 0x2bae048875895d3) (w 0x188c0f94aed902a 0x2bbe17b85c50c47 0x111621f844501c1 0x2bc60de89ff09a5)) (q (w 0x6f44bbc9770a6d 0x2bd609381bc95e7 0x173a57bc2e50bad 0x281c0e04af98a8a) (w 0x172c2f24afb8632 0x27c41c84afd8616 0x284e509853a93e3 0x12145394aff89aa)))) (q (q (q (w 0xc4c1b54b018916 0x26740df4b038616 0x2c16049846b133b 0x15d427e89990bdd) (w 0x2c1e1ed84e69333 0xac2584c02b0ba5 0xe44a54aaf955e 0x1b422d4b0b88ba)) (q (w 0xb9440b4b0d80ea 0x2c3e2fc85fd1612 0x2c4620e85ad0b41 0x17c4571cae30df1) (w 0x2c4e3ab847902d2 0x205a58ac2e50ba1 0x28e42254b178bfa 0x148c3ce4b198a76))) (q (q (w 0x2c761b688169637 0x6f458fca070631 0x158413987069643 0x1b744ca853684e7) (w 0x6f428b84d28dbb 0x1acc3a686670db6 0x4cc28bc6fd0de2 0x265623485b68ccf)) (q (w 0x28040de4b238aea 0x20ba592c1331403 0x1c34593c5610aea 0x2cae1358ae09653) (w 0x2c5a596c4650a75 0x2cc62e98b2f85ca 0x2cce38185430ac1 0x166459ac5e10b9d))))))))) (q (q (q (q (q (q (q (q (w 0x2cde1c3879c8b33 0xd241974b398a46 0x199c29b4b3b843a 0x14dc57185b68ccf) (w 0x3840ea808a967b 0x1af635e83aa967f 0x2cc25a0c1490ef5 0x26bc2f74b318bc2)) (q (w 0x20ac41785750ac2 0x1a5e4c986969687 0x2d0a4c9c0b90399 0x2d1619e84e7077a) (w 0x5645a3c0b908bd 0x2d1408084dd0036 0x1f7427485010ef6 0x14fc2e98815103a))) (q (q (w 0x2d0a26ec5e10b9e 0x2d1627083bd150e 0x16dc23089d708b5 0x1c1c332874d0e46) (w 0x15d459485610df6 0x1ee441585a9105e 0x2d1427e877b0286 0x138427183bd023e)) (q (w 0x17842e7853f09ba 0x13764118b311066 0x15d4332c9350ac1 0x137626e8824926b) (w 0x117c1db80db0901 0x36e40e83e708b2 0x36a4ebc1330381 0x11a453140db89ba)))) (q (q (q (w 0xcf441784dd8aea 0x2cbc3bd85a9102a 0x140441285d31066 0x20ac27084e90976) (w 0x15d4234866494c7 0x1b8637d86e08ccb 0xf0c594c665105d 0x14fc5944b2f8b52)) (q (w 0x16a41e185e10b9e 0x2cc613586c29653 0x20944198b291041 0x207c40e83e514c6) (w 0x36e415882301b6 0xf9408084230035 0x36a531c4e109c6 0x25e42db40db8b32))) (q (q (w 0x20ac4178575134a 0x2ca62348b1892f3 0x2aaa34fc6b30d3d 0xfc2714b458266) (w 0xec22c4b4989c2 0xdc22f4b4b88b6 0x139a5a6cac707ba 0xcf41de881502ae)) (q (w 0x1dec41984dd0cca 0x13a4280881f104a 0x20ca26ecb49169a 0x2bc22f83bd126a) (w 0x16a45a584610902 0x24d6417882b076e 0x24d440f8b2f1065 0x137441088251056))))) (q (q (q (q (w 0x20bc2f085cf0a7e 0x16642d4882b01b6 0x20bc234897881b7 0x16662a28b3489bb) (w 0xf9427040db81b6 0x11a429c49359692 0x11645a583e692f3 0x2cbe23485ba87cf)) (q (w 0x36c5a7c5ad0775 0x9b206dc829103a 0x8ba5a8c06f1662 0x2d4e194832b007a) (w 0x14e25aac4790a71 0x2d5e39387290dee 0xf0c2db8ab5099d 0x1bdc29d4b5988d2))) (q (q (w 0x2d6e2db87270e52 0x2d6440f83e708c2 0xeec247882114c2 0x20bc41985750b5a) (w 0x120c2d4881d1052 0x2d76412882b01b6 0x26dc5a182fd0bbd 0x1c0c39983bd0a86)) (q (w 0x1aec05786ef08ba 0x11e423783ab0eae 0x1f6c40d846108e6 0x2d6c417882b104e) (w 0x2d6440f84230036 0x20bc4198a610aea 0x16a42c785bf0fba 0x2084249849b0906)))) (q (q (q (w 0x207421d83bb091e 0x2d7441580db1052 0x4cc0de4b43904a 0x1bfc3a286b496bb) (w 0x1bbc39946b58756 0x2d7e1d585df0d76 0x15b25b0c5750ac1 0x1ae41d54b63843e)) (q (w 0x1d3437885368d73 0x87c59882ea96cb 0x20744148b4e96cf 0x6c21183e296d3) (w 0x169c2b5856d0082 0x2dae0fd828f0b1a 0x15b416e83df0455 0x2db62c682070ad6))) (q (q (w 0x15ac2b683df16cd 0xf8a5b3c1fd0a8a 0x2dbe2b5856d0082 0x6c11083df0ae1) (w 0x2d442234b718846 0x15c41de83df099e 0x15142d38b67048e 0x111e2a28b6d16e2)) (q (w 0xef439486df099d 0x91c2db85710e4e 0x11a45b785730b1a 0x17445b58447103e) (w 0x123c25a882114c2 0x20a43ee8b690926 0x36c24185a9103a 0x36e4178b430a8a)))))) (q (q (q (q (q (w 0x111e2b589bb0ae1 0x2c5a06dc0db1049 0x2cca393c5a504d6 0x2c0431285770dde) (w 0x10642458023000e 0x248c22784cf09aa 0x1d3438686cb0db6 0x14d437c86f10df6)) (q (w 0x142a36dc4690786 0x1be627084e70292 0x2c2235dc6bb0755 0x2c5c2c7881d1662) (w 0x10745a689bb8b4a 0x20a440e83bb01b6 0x14d428789229603 0x1d3439e86f10d9a))) (q (q (w 0x2cce23487070e12 0x1cf456bc28115ad 0x137438c873b0b56 0x1bfc2ec87450bd2) (w 0x206c29f85430b9e 0x163c2df88270fb6 0x20bc234882b0aea 0x20ac2ba827289bb)) (q (w 0x1692139c82f08d2 0x108439345ab84d6 0x139c0a3813d0036 0x142c26e8273077a) (w 0x2c0440f893509d2 0x10a406d87dd104a 0x20cc414881d0776 0xf9c23e8b128e33)))) (q (q (q (w 0xf9e415881d083a 0x207c1e184dd04e5 0x10a44158a6107ce 0x20944108833105e) (w 0x20741dd88230e32 0xa044f043e79052 0x138c09e877a89bb 0x14e238cc4e909fa)) (q (w 0x11ac049844d1472 0x60459b88168e4f 0x143c226473b831a 0x6fa59bc5391603) (w 0x1b3e36787290cc6 0xc624e1c9c30a75 0x45c2624b438266 0x15845b28706822f))) (q (q (w 0x1c1e415882f0aea 0x9ce41583c304e5 0x20943338b0f1029 0x2c3e1a289988ccf) (w 0xef422e877b08c2 0x1ee438380b303a6 0x2c4c40c88210cce 0x199e415882f104a)) (q (w 0x14743098b39162d 0x2984139881f0cce 0x36c2e7853f104a 0x1092139c8211066) (w 0x199e2d185a100ee 0x9ce1f385e104e5 0x2d02383cb271055 0x2c4e40c8a87068a))))) (q (q (q (q (w 0x24d45a48a631375 0x9cc06d881d0fba 0x26ee1f385e10ba6 0x298e2f789730721) (w 0x184c3bd8375068a 0x26ec27484b91312 0x178441788190aea 0x36c40e882904e6)) (q (w 0x20ac41983e7076e 0xf9e521870884e7 0x1c2641787071246 0x248a139c2731045) (w 0xa2c13648198786 0x15cc2f449bb86c2 0x20cc40e8b6f14c2 0x2c5e1ed84e09487))) (q (q (w 0x2c6a2ccc59904e5 0x41407d8535036e 0x290c1f0801b0e32 0x1b2c3a686f10e72) (w 0x20cc22383bd1246 0x11a440e88290fba 0x173c2ec881f105e 0x208c3ee85d71376)) (q (w 0xeec21c841d087a 0x207441488250b32 0x15142d080770826 0x3ee06d8273146a) (w 0x6fa139ca05099d 0xef422745998126 0x1d3619c83948d97 0x16941b980750849)))) (q (q (q (w 0x15261d385488fbb 0xbba2a3c1eb0a8d 0x79411542ef83d2 0x8ce0f282328457) (w 0x179224bc3a5092d 0x7ac2a545e58ab6 0xf8e1d083e28a97 0x1262176c1e905d9)) (q (w 0x79c1364499874a 0x9be0f3826e84db 0x8c2212c3a30849 0xe841f2423183ca) (w 0xbae0f482ea87cb 0x109a138c1e704e1 0x15642d944278746 0x26ee1d189dc8b67))) (q (q (w 0x16222c5c5570b15 0x155c2c645898aae 0x27762ad8aa68b1b 0x1772521c55b15f9) (w 0x153c2c045dd8aa6 0x177e2a985de8b03 0x106a1e6c3990799 0x77c12c441b8736)) (q (w 0x160e2a7858284b3 0xb622c2c54f0b09 0x77410842d983c2 0x12361ce848c8423) (w 0x84a10ac1dd0429 0xe641e5421383ba 0xf261cc83c88797 0x150a2a0c1e30a81))))))) (q (q (q (q (q (q (w 0x4f4248454383c6 0x2a9e05b8ace8923 0x2b0a567c1451675 0x154c5774ac3945e) (w 0x297e0f58a5e95df 0x1a339c1f70ce5 0x18a400346258c4a 0x186630c80068c53)) (q (w 0x1a30ec61d000d 0x191c07b40078c42 0x188633481f281ef 0x7ca323c66b03e5) (w 0x19bc0f946698cda 0x7ce33881f28cd7 0xeaa181c6950605 0x1b6425743ab8d6e))) (q (q (w 0x17fe3a485fe895f 0x3da32dc74b0cb5 0x1d2c25740f78e96 0x194e39e8652895f) (w 0x1902181c73d0605 0x1bec32a46418e52 0x191635986448cab 0x1bfa32bc6b30cad)) (q (w 0x1d1435f466d8e8a 0x19c63a286748cdf 0x186233ac7450cf5 0x1d1c32346198e8e) (w 0xeae3a383aa8c8f 0x1c4a33dc7370e01 0x1cdc30e46958e6e 0x19a639b86688c3b)))) (q (q (q (w 0x1a359c7370d71 0x1c8433540078e42 0x18ee377863a8cd7 0x192a31fc6ef0c7d) (w 0x1bbc362464b8dde 0x189637786248d6f 0x18f235cc6ef0d75 0x1a94340463d8d4a)) (q (w 0x1a4e35286928d03 0x6a314c6a50c51 0x7e400d41e583ca 0x7ae0f5801a83f3) (w 0x6a0f3c1e70035 0x7dc00d41e983d2 0x1a963f5801a83ef 0x6a35dc7b70035))) (q (q (w 0x203c00d46bf9006 0x1b66405801a8d8b 0x6a377c79b0035 0x201c00d46fb9026) (w 0x6e3aa801a8dff 0x81a006c00d040d 0x5c10340138026 0x81e3f68206802f)) (q (w 0x150a2a0c39f0a81 0x15342a04543873e 0x150e2a685428a83 0x151a380c8990ffd) (w 0x15542a54713874e 0x1c8625a8a428a97 0x1a920f5c3a703d5 0x226410346a5872e))))) (q (q (q (q (w 0x1aee3e186ba840f 0x1b1235fc89d0d7d 0x229436c46c59152 0x1bbe3d286ee8db3) (w 0x1bfa37dc8ad0df5 0x1d7c00d46ff9142 0x1ca60f08aee8037 0x1ae239bc07314bd)) (q (w 0x269239ec4f309da 0x17e4411427384e6 0x340f44745905a 0x4242e847478026) (w 0x9ba3a5c4970e93 0x40c56a475580e6 0xa2c137475f8016 0x41c3cdc37306da))) (q (q (w 0x18c42dd47a58022 0x1a423f5c3930f6f 0x281426946918c4a 0x1a7c18c47ed8bda) (w 0x200e0c08b5c8fff 0x201e2e884b50bad 0x117422c8071084d 0x203e2fc882c9017)) (q (w 0x111a409c19106d9 0x52c0f54899877a 0x296c2dd489d82a2 0x9ba52fc46d1487) (w 0x25cc2f74aef80de 0x345294afd872a 0x174a58dc013002e 0x1b3c2264b278906)))) (q (q (q (w 0x2cee049846d0d9f 0x134a5a0c2d315b1 0x164c2dd4b4d8906 0x28dc049846d089a) (w 0x2d463568a5b0d4e 0x2bc25b2c3e114a5 0xf842734b67824e 0x17d44114b6982a6)) (q (w 0x4a43f64b6b9062 0x16dc4f5844a8fdb 0x2db62d485a093d7 0x20aa5b8c1bd0f71) (w 0xe40f24b73888e 0x1fb619e87ec96eb 0x160632387110b01 0x20a41de83c316e5))) (q (q (w 0x1ac635883948e23 0x139a3afc1090ebd 0x269c29d4b738076 0x2c6a5bcc6af16ef) (w 0x2d942234b1b9052 0x20a451a854504d6 0x2d9607d849501b6 0x15b25bdc0270799)) (q (w 0x138a5bec5730412 0x14bc1dd4b7f8286 0x123c08b4b818a5a 0xec433341178bc2) (w 0x11345bd844a9707 0x2e162a285a096f7 0x104c1d888991245 0x11242a285a10cce)))))) (q (q (q (q (q (w 0x17bc17e85de970f 0x178424785ce9713 0x2e265c485e89717 0x13925c6c1d50ef5) (w 0x178c2e84b8f8292 0x18c01186289723 0x1b5c011c44f0896 0x133c26a80ef091a)) (q (w 0x1acc376852a81df 0x112c031841a8a57 0x11a429d4063889e 0x47c0a18b708ddb) (w 0x16f421a84dc96e3 0x1c5a26ec5750b6e 0x26a429b47178c56 0x13825cac3911727))) (q (q (w 0x3ec1ea8983081a 0x133c2e189a4972f 0x18c01186c89733 0x2e6e18585e48047) (w 0x15c25cec5c309a5 0x15cc4c14b9f87b2 0x284e50984d29743 0x2e825cfc229173d)) (q (w 0x296c26785b7077a 0x2e8637886f71406 0x2e8e2b884030ad9 0x2762546ca8d0add) (w 0x18043334ba586f6 0xec440e85450b9e 0x265c5c44ba781f6 0x17d428684850a6a)))) (q (q (q (w 0x184c59c85349753 0x27f42ec85a90dea 0x2ea4267827316b2 0x15842a1866d0e5e) (w 0x20ac1e185751666 0x11244178469174e 0x17d441885fd102e 0x9ce41185f9105a)) (q (w 0x1bd4225850f0a69 0x133c36f89fd137a 0x125c30087489667 0x1c441d883b30cce) (w 0x20c4224881d0a8a 0x2ccc2fc882d0bea 0x9cc241882f08d2 0x208453088231066))) (q (q (w 0x1c441e1882a8e23 0x120c41784691666 0x2984410883304e6 0x18342e742739046) (w 0x2062388c545170e 0x1c4441586db082a 0x11a429a86f1146e 0x209c414881d105e)) (q (w 0x298441087db1036 0x17e441685f51062 0x1b6e139851d1046 0x15145c284390ccd) (w 0x1c442d48ba08e23 0x14d459983c31056 0x1b6c241882f08d2 0x29844108449103a))))) (q (q (q (q (w 0x17e441685f51062 0x9ce139851d1046 0x139236dc11f09cd 0xc1c176474987c2) (w 0x1392599c36f1033 0xea45c44b3987ae 0x18ac38f87351236 0x17bc140823d05fa)) (q (w 0x296c4b885bd134a 0x14d459e86f70dea 0x27240de42818aea 0x1ccc4b88b888e3f) (w 0x147c26e86b90e4a 0x2cf62ba82810a42 0x27ac2a184150d69 0x199623485750cca))) (q (q (w 0x169429f84130e11 0x9ac33285a90cce 0x13845a48a53077a 0x2cf427484f70e32) (w 0xfa4415882f08d2 0x207407d8b970762 0x11243ed881b104e 0x1c26418882d1046)) (q (w 0x2cf428783bf1631 0x1f6c40d88270502 0xa0623485f90bea 0x51c52984210b55) (w 0x246c55d8ad68843 0x13941de86650e0e 0x1c0c38e85430842 0x13dc27e86b90ef6)))) (q (q (q (w 0x15d414084e909f2 0x36c1dd882b0852 0x209c414881d16ca 0x11a424a848f1036) (w 0x20cc1398709105e 0x17d441885f9105a 0xa0641185fd102e 0x10862f182e10ba1)) (q (w 0x199c2c385af1636 0x20742a283d51306 0x144c5b845ab8762 0x1cac4f289a70a72) (w 0x1c1e2d485b70e5a 0x199e3ee85cd0ccd 0x1e4529826b0e0e 0x205c414881d09ca))) (q (q (w 0x12542fc882d0bfa 0x13a441185f51062 0x199a383c4fd0ef6 0x199452985a904d6) (w 0x13dc38383bd07ae 0x16ac4158575167a 0x11a414083b107d2 0x20743848495105e)) (q (w 0x11243ed881b104e 0x17f440b82731066 0x17e441685f51062 0x6541b742739046) (w 0xcaa2d5c26b0503 0x8dc3154665820a 0x109400884968ccf 0x1c2624184ce8e0f)))))))) (q (q (q (q (q (q (q (w 0xca238cc1090f49 0x9cc412471d85ca 0x1dee0a9874884e7 0x28623d2c15309c9) (w 0x8aa031c0630d8e 0x1f6e2b6856b0082 0xcc4197830505dd 0x1f76274853a85df)) (q (w 0x734272808d0d95 0x246e25889ba905b 0x24a625c843f1251 0xbb24f5c6770425) (w 0x2b5e1b5836f020a 0xcc258dc41316d9 0x9841b54b3d85c6 0x4940de4b5985ca))) (q (q (w 0x2db6172836c96cb 0x173a35ac6b50a85 0xb945a9474b8e96 0x150c336862096e3) (w 0x2e9e20e83ba9743 0x13925d4c28f04d9 0x294a4aec3dd12ba 0xdb25d5c0af0152)) (q (w 0x2b8c2dd43138626 0x2ebe037845a975b 0x294a5d8c4230b4e 0x14da5d9cbb112ba) (w 0xeac3604997932e 0x2ede1d98530976b 0x2ee615f82c30c55 0xeea5ddc3cf01f5)))) (q (q (q (w 0xf4452980fb0926 0x3ee414881d07be 0x2eca5dec4391581 0x111c24a8409081a) (w 0x20a42a28b971306 0x2dac5cbc74507b6 0x133a5d9c273103e 0x1d2c24183b31132)) (q (w 0x1bc4501802b0b9e 0x2084139881f1052 0x111a44cc5450b1e 0x20a41d983b701f6) (w 0x226429b40fb8a8a 0x20945d98823101e 0x2c4c1e0489996d6 0x17bc40b8333150e))) (q (q (w 0x2c4e37a89710bfa 0x20bc41585750a6e 0x47c5a64bbf9046 0x2a1c172832b1612) (w 0x17f42f788170666 0x1bd450189710bf2 0x2a1e139881f0de2 0x20bc41585750a6e)) (q (w 0x22644118bbf1042 0x22665b588251066 0x294c5a6c42308b5 0x53c2714a539756) (w 0x294c3ab4bbf892a 0x2f06230847912ba 0x294a5ddcbbb09c1 0x2eac23f845d07a6))))) (q (q (q (q (w 0x207c5cb8a6094a7 0x107408c4b9784e6 0x294c5d583bb0233 0x17c240ec829103a) (w 0x12545e0881d16ae 0x9cc40f8bbb091e 0x158c01683c8903b 0x20ac40e87449053)) (q (w 0x13a44198a61172e 0x2dac412882f1132 0x207620e84588e8b 0x1bf244cc49509c5) (w 0xedc2824a5392d6 0xf3c40545058762 0x2d5e174837294c3 0x1cca5cbc9970bdd))) (q (q (w 0x63458e4bbb8d72 0x14ea39dc1790e76 0xef45364b1d89de 0x8a41ef856e94db) (w 0x2f0e25884989783 0x205c40a82e30e75 0x1cee0df80f912ce 0xf6c2728103162d)) (q (w 0x41c07f8b06902f 0x1ee439d8b8c978b 0x137239dc08d0166 0x111a5c6c53309f2) (w 0x2eaa5e3c56b081a 0x11041dd473b8e76 0x158641485609757 0x2e342a18723126e)))) (q (q (q (w 0x17e42ba84f909de 0x36c2118b849053 0xac3a583b301f6 0x2ecc407858f0a8a) (w 0x208c5b58273103e 0x11742a1893281b7 0x279449b873b0bf2 0x1ccc5c487430e72)) (q (w 0x1d5c50c86b90cda 0x14ec0b4846108e6 0x207c40d88271626 0x14845b585bf04e6) (w 0x208c291879d0a3e 0x20ac2ba88250e8a 0x3ee419882f01b6 0x2864336866f1051))) (q (q (w 0x203e28f852109f2 0x2794501873b0e35 0x1ccc5c487430e72 0x118423987570d72) (w 0x2084543853b02d2 0x20ac2ba880f01f6 0x1e74419882f01b6 0x208c290851f0a46)) (q (w 0x9cc40f881b104e 0x2dac2df8745104a 0x3ee57185bc81b7 0x1172139c47902d2) (w 0x1224269471b87a6 0x1d162ba85bc8e77 0x1d5e1e7849509c1 0x2bea3cec6c306d9)))))) (q (q (q (q (q (w 0x2eb40b4480f824a 0x3ec29d481f88f2 0x20a625b811a904f 0x792415c545088d) (w 0x151a499c03d0206 0x151e13382af044e 0x2122543c1530399 0xf742724b138e8a)) (q (w 0x188433a825896d7 0xbe41bf8061171b 0xa74150859506f6 0x20541048393072a) (w 0x21241ef865d0ade 0x16ec2b9857f0aea 0x15fe42287df0b7a 0x1c142e085910a85))) (q (q (w 0x158c2f782fd0c56 0x21242ba89a50b6e 0x20541578209044e 0xacc15d82bf0586) (w 0x24dc52d89710afe 0x1bdc37a89690c6a 0x1f7c29d86fd0de2 0xabc40a42fd908a)) (q (w 0x21222bfc2b30576 0x16f42b985750ade 0x284429d86f714b6 0x21022c8c84310a2) (w 0x6645d6c8350bfa 0x2f26234884c9767 0x20d25e5c26b06dd 0xd5c1ba8bcd86de)))) (q (q (q (w 0x148c1c3879e979f 0x20544d082ac97a3 0x212a5e9c2b30576 0x2f444ec4bd58bf2) (w 0x9ac5e9836f06ea 0x17e42fe884b106a 0x1f845d98841109a 0xd14529853a97a3)) (q (w 0x2f5e132836e97a7 0xbea5d9cbb30fc1 0x8f413f8433094e 0x2f4213fc1ad0356) (w 0x213217dc4c71422 0x16444264bd9857a 0x210c2358bd90b23 0xec41e88150eb2))) (q (q (w 0x2fc05e80ab0072 0xbec4214bdb898e 0x2f6c22480c90022 0x2f3a17dc0d10532) (w 0x25a414f839304aa 0x5a42f386fd1316 0x2144508884d08f2 0x210c5ec84c7011a)) (q (w 0x2f762fe8834979f 0x2f3c5efc1971759 0xbec41e80b90fc2 0x9545e642fb97b6) (w 0xe4c14f837506f6 0x14ec37e89690c6a 0x7443be879f09e2 0x213415d846903a6))))) (q (q (q (q (w 0x2f6c05287e117be 0x1d6404680b3107a 0x2d5a17dc84305f6 0x2f36425884f04ce) (w 0xd0c142805d14e9 0xe4c06983c50682 0x1914227844d072a 0x179c37e8a3712d2)) (q (w 0x11e4162853b103e 0x20e4428884d1086 0x284407188450fbe 0x2f6c4d084c7011a) (w 0x20540588759133e 0x214202ec83705f6 0xbe40f942fb868a 0x16ec31282850686))) (q (q (w 0x19c0168393072a 0x113c226896914b6 0x1bf437b829f0542 0x179c29d898b146e) (w 0x1f7c41c883d08d2 0x29d21e2c2bb108a 0xd0c17c805b0042 0xe4c1ca80d301aa)) (q (w 0xa844b4864504f6 0x5a44c586fd053e 0x11e415d85e7103e 0x20dc1e280b30eb2) (w 0x1f7c41c8851109a 0x2ce071808d108a 0x125442785f51081 0x53427484e3078b)))) (q (q (q (w 0x210c059805d107e 0x2f3e0a1877c8167 0x28dc27484fd105a 0x214442685e717a2) (w 0x2f64036805d107e 0x210c05c883d08d6 0x2cc3f080a50eb2 0x17c41e640b3906e)) (q (w 0x1884428884d0cde 0xa8413b82f90472 0x20dc1c98395053e 0x296c06a844f07e2) (w 0x25a431a8645146e 0x14ec37e86f10dee 0xa6404688450fbe 0xdc27284e9003a))) (q (q (w 0x11ac01d805d107e 0x2f6442180bf107a 0x2ce05980ab0eb2 0x12bc07b85c50bb9) (w 0x149c089834502ce 0x1ae439880490102 0x19ac30a863b0c7e 0x10b41f8862103e6)) (q (w 0x9dc17c823900b6 0x34c06a844f089a 0xe4c1ca829f0542 0x25a431a8645146e) (w 0x14ec37e86f10de6 0x11ac42287df1072 0xef44e1408197b2 0x3de27184e709d2))))))) (q (q (q (w 0x3da089c26706e5 0x267c046846b078a 0x26840a680b10eb2 0x20fc0598815017a) (w 0x297202ec84300ba 0x14ec42486f70aea 0x2d2427384e907c2 0x89c52d8b128167)) (q (w 0x5cc29d80430dee 0x5da0b3c4e909b2 0xb440fe82491052 0xd415882af0512) (w 0x2cc0b384e50082 0x13920b3c05d109a 0x179c2748a370d96 0x59c40a80950102))) (w 0x2ecc00e80b30906 0x210c41b81db058a 0x3440bc8851109a 0x8197be)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,454634856302932895936409607748017654521874),(21,134706483552362),(43,7822338328240803946633),(46,100066229608502),(49,454634856505781752285016908601761049657410),(60,68916704736828746720551047),(64,35726694178979565007189117880337088529),(66,1523819),(109,1425454),(119,3813882065134267505692918882532686877061300258),(123,64987511112390551941013518),(124,1288079525166702606),(125,1589832797848731696),(137,1058448728716075162),(139,73450361081876885873598617),(140,1058459725644046478),(154,1441214007528063023),(180,1585329197751664657),(209,1094478076094701715),(212,1058448728514674830),(221,10552249214089105162254),(242,873790146729820294),(243,873792345753075846),(244,873796743799586950),(245,124804368777350),(246,11142297321521979711530),(249,14905419600110310195234),(250,873791246241448070),(251,873793445264703622),(252,873797843311214726),(259,107214464712872),(264,10846928735012546469894),(265,10847144907794660253702),(266,10847144912192706764806),(277,819750800968704134),(278,1035927981531660455),(279,1035923583082487942),(280,1035927981128999046),(281,1035927981531652230),(300,10994736881380184383498),(310,837765199746654346),(311,1053937981860438154),(312,1053944579064422538),(313,4169432588351825117201),(319,25942769225122153660684405521167855167062856146970),(320,846779545692643467),(321,68916778559838786648817806),(326,1040440377856114857),(358,11879694480),(359,3023159),(364,11289920815357093109778),(373,837769598330101906),(374,1089971177462849682),(375,8929061901822569136274),(381,819690870134980633),(382,2308374877207573288444743138013974793489399837),(385,127243722429311588778786836),(393,1103484725191131290),(422,12416630936),(423,1441187618644942865),(469,14499591248083033849922),(480,1094477526137757846),(484,12027664488512367419398),(485,12027736546106405347334),(486,12027736550504451858438),(497,963883583378350214),(498,1035941177416278150),(499,2941263),(525,12175328519691929477130),(527,188580270710872),(528,133605830910133),(530,113263389532298),(531,128656552321162),(546,8154384215269987958920),(547,1040456873416392902),(573,85769423954013),(582,12470512453668838203410),(584,118211795427475),(587,117661972979858),(588,133055135768722),(622,500915750973232424705161973518060919259202),(642,14564376781),(651,13023811191989384503318),(661,247616118703174372530829410332),(670,12987052816778924785689),(672,194620672491619),(673,194621209395299),(675,562083417637688967639709368455),(676,16242229475),(677,133056612294850),(688,886463599420017561080559157320),(700,12483035227),(703,55012249751071372876365873),(704,2271889873848535090615370251567138),(705,13282196222757367775272),(706,13282196226605859799080),(708,15638249672),(709,15638249640),(710,15638003880),(712,64684837079782246844907568),(716,1288072926217846801),(725,1058449279075721355),(729,130307833036972),(749,13872496542212319518776),(751,1675403390463148084),(754,134706416484532),(755,124523824041332732282282032),(760,111227595520068409375907920),(767,1837531327244222522),(778,14351864145614343323654),(779,8486466158039661658246),(780,14499438098204019736582),(781,103366643761179),(782,14647012050793696149510),(783,10552384389707555135502),(784,14315123789751604543522),(785,2312442300355490579888528234397714),(786,14942159955973048975366),(787,73450766883216111613165715),(788,15089733908562725388294),(789,15089887040847405711394),(790,1288080626825814030),(791,3449143),(792,3023169),(793,235851754471504),(794,3547439),(795,1860017436120989718),(798,3350793),(800,3481873),(801,1094478076094898346),(803,14499591230488700059682),(805,3318037),(807,12987471685631076999248),(809,3449113),(810,3514649),(811,3547417),(813,3416349),(814,1044962120431952007),(818,828762947153215635),(819,123616354638624696635285538),(820,14647165183078376472610),(821,14794739135668052885538),(822,3187043),(823,3187015),(824,3186983),(825,480377561656164984347566645382),(826,3186987),(829,3252579),(832,3350827),(833,91583030719768198914498574),(835,3481903),(837,1364652816480206896),(838,3186995),(840,11326598117525976858630),(841,3350835),(842,3252585),(843,2892087),(844,2548015),(847,3547447),(848,2482463),(850,80273610948675),(856,4169432579004432842800),(857,14647165200672710262850),(858,282282369181081207639739269186),(859,3318087),(860,14942313105852063088706),(861,711649014735487006),(862,15052993570294320398402),(863,1035908187906162790),(865,8965991420966902775942),(866,1089951383434608754),(867,3187019),(869,1504311682318065678),(871,2951834876848101343246),(872,3514703),(874,932354531118497878),(876,80273610948720),(877,118211594469399),(878,188572754477144),(880,3514711),(883,3383643),(884,3416411),(886,1585329197751664719),(887,702641815480746012),(892,7933054830278254051511),(893,80273610948728),(895,1053922586415644778),(896,125903880405126),(899,7896161342680993464523),(900,1540347076943732806),(901,2941239),(904,73450951463264434129584322),(905,15705358563),(907,13318999609771288756258),(908,1053958323832209555),(909,936862535436583047),(910,1094477526137757862),(911,3579082725447916797974),(912,16443400371),(915,3579082724901046706193),(916,4316799350066922192914),(923,8929287106547042967691),(925,12618090910408166268950),(926,122408203798455938494070850),(927,917563),(930,13577348635934461657136),(931,68915929865480813025755282),(932,1040450275608019079),(933,1099011914909532372),(934,1441187618577842201),(938,1053937981860438171),(939,8966090515553747280019),(943,1035943925054292115),(956,684627416971264024),(957,1040450275608092807),(961,1896046233139953686),(973,8633918497494601515146),(974,73449401725068866288173190),(978,972895730300870791),(980,968374535870169230),(987,1445717610041311280),(1005,8560329705972183711912),(1006,193528609906768),(1008,819735405792378934),(1010,837749804301860922),(1012,80273610948672),(1013,4169450593402942357552),(1014,36574286084332234618626073),(1016,927821796849270862),(1018,963869287847886934),(1020,80273610948698),(1022,80273610948704),(1023,1950089428668399638),(1025,10551947485560401289245),(1027,133605831123122),(1029,1053956675907190982),(1031,2066283061724846432270),(1033,846779546229530781),(1035,1040450275608486035),(1036,1089975025887764626),(1038,1058460275534569670),(1039,4169450602750334599185),(1043,4169432588351825379376),(1045,8966176092744169619654),(1046,827009236169709322316370542671),(1075,1917114),(1100,1094493471136465043),(1102,1022417731398590602),(1165,1026940026213769419),(1166,95665095319569),(1167,95667176218673),(1168,786491),(1169,12322934001327489499206),(1170,103366643826715),(1171,196819561537571),(1172,1026942225639678146),(1173,11437526296992653131814),(1174,118211527385238),(1175,113813011112078),(1176,3023207),(1177,950366185211486346),(1178,69521204589670402503540930),(1179,3383655),(1180,36574175493949131160223792),(1181,11142049619144025038865),(1182,932357836364963985),(1183,2941249),(1184,8707921645472109117579),(1185,3383583),(1186,2629919),(1187,176473696845846),(1188,15839617219),(1189,62871780463815627174445190),(1190,2941231),(1191,1616818657659535398),(1192,166578092195854),(1193,126451421356128),(1194,126454038577241),(1195,69518842983037269615321177),(1196,2629935),(1197,2398346971950243594262),(1198,972895730972352647),(1199,10201464921),(1200,6420237140058287759494),(1201,846779546229465235),(1202,36574286156398625823326246),(1203,1288059732078305294),(1204,3547457),(1205,238048629948464),(1206,197366699720752),(1207,157784281120816),(1208,3449209),(1209,3088705),(1210,1445722008624889912),(1211,157786428899416),(1212,1585329197751697487),(1213,1445681871819423758),(1214,837722313356206107),(1215,1771099121151404851214),(1216,1044962122311065775),(1217,1094503917638443206),(1218,176473696813070),(1219,2398346971950243561486),(1220,8412692696941886718105),(1221,3383599),(1222,102816283861146),(1223,194065882857486),(1224,963850593868234838),(1225,932332544376094859),(1226,13577312604388730871887),(1227,207264452149336),(1228,36574175471427284195803161),(1229,4464634536726706651192),(1230,3579064711049407315982),(1233,3579064711049407283214),(1234,13872496542763753201752),(1235,3514721),(1236,2892097),(1237,3579082725450198777904),(1238,1523832),(1239,3088743),(1240,102265185329182),(1241,12483543070),(1242,36573843362457421347078166),(1243,36574286196931022469922886),(1244,1523824),(1245,1026940026280878283),(1246,3481935),(1247,15436562534),(1248,1035907085978312785),(1250,2028448957264014187371642338213922),(1251,2744623),(1252,157786428899408),(1253,3481959),(1254,2892123),(1255,100617260703894),(1256,707150362641645626),(1257,1040449725382910154),(1258,3579064711049407315990),(1259,1288077325875011598),(1260,3579082729848245289008),(1261,716150961873731630),(1262,134706416525492),(1263,5866722219609308217422),(1264,269902968788159846498022473772),(1265,3383607),(1266,3547423),(1267,8412670175645416308881),(1268,238046348001294),(1269,14462706746241732370438),(1270,269902968788123804504984715298),(1271,36574286156372784414244886),(1272,4464634531777360658488),(1273,238048629981232),(1274,2629943),(1275,1445686270402805782),(1276,1292563332980850710),(1277,1292563883072208918),(1278,3449175),(1279,2810143),(1280,3247018808625449877526),(1281,3383639),(1282,3088727),(1283,2547999),(1284,1035929630799093894),(1285,2810191),(1286,117659958689849),(1287,1040432131183337622),(1288,117659958714422),(1289,3579064714901121007638),(1290,3514655),(1291,12214599737),(1292,14315123807345938333762),(1293,133606032556210),(1294,16309330098),(1295,103366643826827),(1296,1589797059895279630),(1297,716152614697943104),(1298,7932924192900087103622),(1299,842260551895662682),(1300,1058448728581857446),(1301,788217356300238987),(1302,842269348257251467),(1303,14430003350),(1304,1062978718233223343),(1305,932341340804694166),(1306,1094504467595583658),(1307,3383631),(1308,2892111),(1309,968388282987126926),(1310,2744607),(1311,1035945575462789254),(1312,3247018808625449844750),(1313,1914091971287842864),(1314,1044962120432017583),(1315,1040432130981970062),(1316,8486340029205837258813),(1317,842269348726947979),(1318,15503745190),(1319,13208413754460270542886),(1320,2398328957551734079502),(1321,194068164837424),(1322,842269899086741643),(1323,842274297670213779),(1324,977394931881607310),(1325,3481969),(1327,15680241428789941633041),(1328,8634044614779057307849),(1329,4464580488581832212536),(1330,1040445877024571527),(1331,1035877396009836583),(1332,1035927975893524519),(1333,968387732895285383),(1334,113808983597127),(1335,102816753819802),(1336,1400645325454360590),(1337,2028448957264014187361744988487686),(1338,2028404384168011861222355525255174),(1339,1693481561117065272),(1340,6899798441129872670736),(1341,13872496542762679066649),(1342,226503757889584),(1343,2398346971951317467150),(1344,936862532081139847),(1345,175934544551992),(1346,83567246254135),(1347,968361341394993287),(1348,13872496542762075086873),(1349,13208332681418425950255),(1350,113647550331341190040584248),(1351,129207784136843),(1352,129207783759915),(1353,129207784038539),(1354,36572404372303933834919974),(1355,1441218405574565936),(1356,13577312602189237444625),(1357,13872496541113814548536),(1358,896313094615187591),(1359,1058448728581857422),(1360,202864257859632),(1361,711635265403674654),(1362,13086695479),(1363,1058442130840871051),(1364,1445686270402904086),(1365,2398346976349900914710),(1366,103915594293390),(1367,96218677321870),(1368,95667175825457),(1369,79169199677487),(1370,3023191),(1371,35188197744665),(1372,972895730905194646),(1373,3449191),(1374,1040449725315760270),(1375,118211594215559),(1376,8412710712439907877058),(1377,8412710711340798976150),(1378,99517681959056),(1379,968389382498336903),(1380,101716906582168),(1381,8412710709141372993730),(1382,13872496542762007986201),(1383,100616656593031),(1384,932356186829086879),(1385,69519986937908557633470598),(1386,8486326530506415587462),(1387,8929070911221921120426),(1388,134156727500899),(1389,1094477526070509718),(1390,100617260679225),(1391,100617259786279),(1392,1094477526070542490),(1393,3023201),(1394,1585320401323089945),(1395,170978420654128),(1396,2398328961401300058134),(1397,6715263390866586460175),(1398,6715398548333900587023),(1399,1053937981860438159),(1400,3247018815222519644182),(1401,3579082729845963309078),(1402,1288077324264357913),(1403,1094498968359362743),(1404,1099011915513651410),(1405,2066283061724846407694),(1406,4464580488581832179760),(1407,3579064714900986707990),(1408,12322843926036474355726),(1409,134702725243050),(1410,3579064710499651502097),(1411,1040449725517127830),(1412,1094490172064940138),(1413,62871780463815627778539664),(1414,114363102093451),(1415,36574175471427284195876889),(1416,129207784562893),(1418,1099011914909311159),(1419,1040450275608510671),(1420,3579064711052628934726),(1421,129207783759947),(1422,1585333595798167632),(1423,1292563883072307222),(1424,2066283061724846440470),(1425,111225640025577860218232911),(1426,3247018808627060531226),(1427,134156727500883),(1428,4169401058206027432006),(1429,8966176068551893532811),(1430,1585320401054589001),(1431,13577312604388260962352),(1432,73450914385104509913620614),(1433,73146911988722182323912850),(1434,133605831123154),(1435,106397794988027802357981198),(1436,972895730502123655),(1437,4169319985712931749905),(1438,842273746773524627),(1439,4219246330294658315468693994291336),(1440,134156726853683),(1441,11437373169657520209951),(1442,26296534923594534450774047),(1443,932356186828955787),(1444,118761685926023),(1445,114363102478471),(1446,1058460275534053515),(1447,8744815162209313816770),(1448,97020466470163243688255505),(1449,8486331036855090659496),(1450,1585329197751697425),(1451,1094477525197996179),(1452,8966176069101918019757),(1453,4169450606599229603920),(1454,1288077325875011610),(1455,289712427268365160154757873716),(1456,13208413754460270772294),(1457,1044962122311065769),(1458,1288059732078313497),(1459,3247018815222519644185),(1460,1040449725516734599),(1461,972895730904776839),(1462,1094478076094898330),(1463,70126220951341723301773506),(1464,73450729886136926427529384),(1465,968389378673074311),(1466,873790146729861258),(1467,235851754438736),(1468,176478126538832),(1469,827042477460455760500823244872),(1470,127008760471591),(1471,972895731106177177),(1472,1026942224498704541),(1473,8707921672961980440770),(1474,1094504467595583690),(1475,55500198033932656507671502594232819791),(1476,113652751966364216383438932),(1477,133605831139541),(1478,2150183023526277184971203076702218),(1479,972895730301067417),(1480,133605830860978),(1481,176478126571608),(1482,3579082729848245289016),(1483,4464580493531446706232),(1484,7627032798534148582955071864234054),(1485,134706416484531),(1486,12618099930801560543254),(1487,1040455772226904199),(1488,282282369181081190045405478946),(1489,127008761258150),(1490,29319845722916825340444701),(1491,71032804572534009650282690),(1492,1067455377946534026),(1493,8744783628215627874498),(1494,12483739702),(1495,936862535503929483),(1496,1058470171206344843),(1497,6715331000392978841654),(1498,12064621030353373036610),(1499,121509726724252),(1500,123616834470152191827386402),(1501,13761721485134651785282),(1502,8412710712439840768194),(1503,1094493471136735379),(1504,1044962121035997319),(1505,133055471313042),(1506,1040449725315375251),(1507,1040456873416532166),(1508,819708463931842614),(1509,1058449279075696779),(1510,463044587274578749402435633206),(1511,7932919694248596914200),(1512,450658234488260906778452566070),(1513,36573585108053584224059417),(1514,128655075008566),(1515,846779546028163211),(1518,102266795941942),(1519,819742553758916662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4a059c2c51099 0x1df4059885109fa 0x2040e78843106e 0x213c5c3884a8103) (w 0x211c41d85f50bf2 0x21244208a37109a 0x16a452d85bd0aea 0x14ec40f86f10dee)) (q (w 0x2844428884d1086 0x13f45e740b38102 0x169a0b3c8511422 0x148c42141738a8a) (w 0x25a417d8390878b 0x20d41bd81d30efa 0x1d6441b81d10f3e 0x13942588282885b))) (q (q (w 0x2132257cac707ba 0x15fe41b805d0afe 0x2054156826717a9 0x2c0ce884d0576) (w 0x74415988370012 0x17763ac805d1082 0x14dc31dc4fd10a1 0x2ecc0cb842d0dfa)) (q (w 0x210c42083c50bba 0x7443cf81d30efa 0x18ec3be442d8eb2 0x17763ac884303a6) (w 0x1bf44b482fb0729 0x1df41e285dd0a6e 0x10b40e8879f03a6 0x21043ac8843106e)))) (q (q (q (w 0x10b623c884c878b 0x20ec25780811079 0x28441e2805d108e 0x2ecc0e283c5085a) (w 0x6445ee408197be 0xbf4059883c885b 0x214442682c508f2 0x10b43cf83c500ba)) (q (w 0x2045ef8bb3038a 0x20642188371082 0x1174059cbc91079 0x2040e6803f08c2) (w 0xf42bf859100ba 0x2040e68153007e 0xdca17ec84300ba 0x17e442043c584d6))) (q (q (w 0x213a2bfc84b085b 0x4040818b090bea 0x212c5a687e11082 0x2040e682fd085a) (w 0x13c441f442d80ba 0x164609c814d0efa 0x174c42784891081 0x177626985ed0bb2)) (q (w 0x20fc5018971068a 0x53437886f50efa 0x14ec09c81030202 0x1184428816717a2) (w 0x2040e6811f085a 0x210c17e883700ba 0x280c4b885dc885b 0x11a429d86f10dea))))) (q (q (q (q (w 0x47c428884d068a 0x40c216883d106e 0x1df442185910202 0x7340a6883f0272) (w 0x2f42216c05d0102 0x210c02e81cd02ce 0xbf441b8081085a 0x13f41a28b9480bb)) (q (w 0x59e4ac829e8103 0xbf60c281890c51 0x10b60c3818b0c49 0x164629c89cd0a35) (w 0xdca2eec41d1279 0x1f8231dc36f060e 0x3442380170026 0x12ec25885ce8c7f))) (q (q (w 0x1bce05682ae8c8b 0x1912414c26706dd 0x2ec22f483b8a8a 0xeec22085a4927b) (w 0x2abc11882b0933f 0x270e0938a409343 0x11724e6c21b0ad9 0x10dc2134a418186)) (q (w 0x168c21d842494bb 0x158a5c3c5a71627 0x28e4226493f927e 0x141c1d985089473) (w 0x14265dd8b888a0f 0xdb231fc8470c7d 0x2d41574b8985d2 0xaec2ba8afc9767)))) (q (q (q (w 0x17bc4d7856495fb 0x26be10d82aa8acb 0x2eee1b7810506d5 0x177a5e4c181037d) (w 0x2f3e17b87338e66 0x2f461ee80af08b9 0x13925eac2090541 0x26d25ecc4e11266)) (q (w 0x15ac2b885730412 0x1c2e385856697b7 0xe52345c68b0541 0x2f0c27249f793ee) (w 0x2f7e0a987fc97bb 0xbaa5f0c10103d1 0x2f8e2eb85cf0616 0x2b4452eca5d08b9))) (q (q (w 0x117448d84e497cb 0xf745638ad11237 0x2fa620083e497cf 0x17aa5f5c4e709c6) (w 0x9dc53a4bed92e2 0x2fc60ba850a97df 0xac25f9c225065d 0x2b425fac1e703ca)) (q (w 0x2f9a568c3a10746 0x27da5f3c0c302a6 0x5343fc49f78672 0x91c1154bf782a6) (w 0x13925fcc56b0ae2 0x2fee1ee8ac70962 0x16825fec2bb11d9 0x1de25d4c5a71752)))))) (q (q (q (q (q (w 0x15c25ffc787029a 0xf541dd4c0187b6 0x30161ed8bf89807 0x1882603c2bd0eb5) (w 0x2ed41e44c098cea 0x18d414e4bb58732 0x1d3615d874c9817 0xf6c55e891b160d)) (q (w 0x12c426c82829237 0x303e4ac829c981b 0x3046206840309c9 0x304e35389e3062d) (w 0x139c271803b17d1 0xe401d857097d3 0x305e1ea84e4982b 0x162260cc37514fd))) (q (q (w 0x24b453045899822 0x52c4c84a618762 0xfc2b84c1182a2 0x24008815e9837) (w 0x3440cf81da983b 0xca40a88be081a3 0x8344744c1f865e 0x308e08185d29843)) (q (w 0x1fe2612c2090539 0x2992613c139027e 0x9545dd4c29817e 0x1ec03e8a749857) (w 0x168c21d85a680f7 0x254051875280fb 0x1f140488760985b 0xf0c2274c2f985a)))) (q (q (q (w 0x30ce23685bc9863 0x210a5adc46916b5 0x28e429d4c219842 0x4cc2694a3988d2) (w 0xaec10689f6986b 0x30e60998afa986f 0x1efa61dc4690899 0x1b1261ec8730146)) (q (w 0x30fe4808013001a 0x218c009800d0fc9 0xaac0368b749883 0x5c6204b75855a) (w 0x310e0cc836e9883 0x31161b78bbb16e9 0x1aea623c4b30931 0x5c3e7800d0026))) (q (q (w 0xe143394c498f9e 0x312e00b87e88ce7 0x21f412d8265001a 0x340098c4a989b) (w 0x5141984c4b90fa 0x65c0e64c4f8446 0x2f40fc4c518272 0x265c2f64c53816e)) (q (w 0x65c0cc87e898ab 0xc1418f834a98af 0xf7c0214c59848a 0x31765d183e298b7) (w 0x21d262fc5450ae1 0x15b2630c87f0786 0xc341b54c638a8a 0x92412282aa98cb))))) (q (q (q (q (w 0x31a649b856298cf 0x125a635c38515ad 0x31be2e98c6d8966 0x974638c5af0b45) (w 0x96c556836e98e7 0x31961828c6498eb 0x31de12482450551 0x31e623584791179)) (q (w 0x217c0cc81970ff9 0x1040ba8bd898f7 0x65c1b381e70662 0x31f60a08a2f00e6) (w 0x31fe47184fd0f11 0x320642f85230f41 0x2faa641ca370899 0x2dc00d4c85892a))) (q (q (w 0x2f72058c0bd0162 0x7325eecabf0082 0x32260a98c87817a 0xdba645c2230661) (w 0x1b7439d4c8d838e 0x1cee1c1836a8dbb 0x174a5c3c267170d 0x562647cb89020e)) (q (w 0xaba648c4e31692 0x8643794c93844e 0x86405682a8992b 0x304c1c74c978592) (w 0xdc01e82ae9933 0x168c03b85a09937 0xfec0108048993b 0xfee2ba85b88043)))) (q (q (q (w 0x17242a44c9f8576 0x133c505844a9943 0x1f5c2fa87c89417 0x1f242fc87d29947) (w 0x25ae159896a994b 0x329e20684011305 0x32a620e85ad1709 0x108c2d38b311361)) (q (w 0x1f0c24987c90d76 0xeec59a8545100e 0x1f0c1ef83d11952 0x2c62249c5450f9e) (w 0x1d4c3e5847909de 0x109421b843d01c2 0x1f1c5b7824b0faa 0xf6460a80351892))) (q (q (w 0xb84361826107c2 0xef42a287c31366 0x104c3ec84930f8a 0x2c24b443d80ee) (w 0x125435d49b187c6 0x2e0c4d84b3587c2 0x10f42eb8807166a 0x15143e1859d00ee)) (q (w 0x271c150443d8926 0x1d41b782ea9363 0x312410f84250022 0x175c18585af0c1e) (w 0xf545d187070b9e 0x1f42d184930766 0xf8a185c545087a 0xeec21280091716))))))) (q (q (q (q (q (q (w 0x1f0c21e807d0616 0xc2e24985450f9e 0x1f0c5a785451715 0x10f61858b850f9e) (w 0x16dc23384630a11 0x1b7c5018a5b0e72 0x5dc3ba84f5099e 0x173c1278483096e)) (q (w 0x20ec2f087d50b1a 0xd401f8b4f0936 0x1f1c5b783e30ae6 0x1f043e787c3087a) (w 0xef42a285bf0f9a 0x16a43ec84930f8a 0x3821f1c30b170a 0xa8c14e8c2f0566))) (q (q (w 0x113c23687d4887b 0x118e0708753185a 0x1f6c233c2dd1721 0x1b4423182431892) (w 0x1a43dc843d0d12 0x1f141de8a9304d2 0x169c12a8b85051e 0x101420183ff0616)) (q (w 0xf8c5d182090926 0x13d43f640698a8a 0x3f40bb877507ff 0xba42eb84831266) (w 0x87c10d87bb1752 0x1f0c2f18c49048a 0x15142d38b85051e 0x1a435d874b0bb2)))) (q (q (q (w 0xf642028ba30f8e 0xf8c1d9840107aa 0x1a62a287d90616 0x98c5fc84671891) (w 0x15c4123800904d2 0x3f603489830a8a 0xb8435d822704d9 0x98e2e785d10212)) (q (w 0x98a185c3b10b19 0x15c407e82010bc6 0x26ca07ec54500d2 0x91c07e8c4904c2) (w 0x1a44c185450ae2 0x174417089b281fb 0x91c2d78c490bc6 0x168c03489830ae2))) (q (q (w 0x1df2034c54501fa 0x163207ec85109ea 0x13d43c542638812 0x13c447843d989de) (w 0x1e1a1f1c3d90f2e 0x1dd2201c8c509fa 0x100c469440589fa 0x28944c8443d87c6)) (q (w 0x124e08384e288c7 0x1c1e3ca84f111dd 0x25023a5c06f0555 0x1d2c15747b984d2) (w 0x1a603487d68e97 0x1f0e1258247055d 0x1ea40cc819708c5 0x109c49747cf82aa))))) (q (q (q (q (w 0x2dc52a47ed8762 0x2cd61e18afe9283 0x2dbe0f28ad10fe1 0xdb41b7826517c1) (w 0x96434086c89707 0x1ac04546c98836 0x2bb423e883c985b 0x20f223ec8150146)) (q (w 0xdec4d548158146 0x152e1d3854a9357 0x311a499c3a51265 0x5546084aed820e) (w 0xf661ec84029823 0x82201c3a31779 0x5c3a340218476 0x1d1e2e28bce8477))) (q (q (w 0x1cda5dec1571915 0x140408b47378aaa 0x12be00784ae822f 0x303203cc00f00f1) (w 0x240664bcf874a 0x2c0b040cb8196 0x1dc21240cd82ba 0x8ea0aec5a10b46)) (q (w 0x14b408b4161840e 0x8ee1748c8e822f 0x2f922a3c00f0a8d 0xa3c2d94be58186) (w 0x30be4318c40981b 0x10925b9c03716e5 0x15640ae4c41886e 0x312601b832e988f)))) (q (q (q (w 0x2dd256ccad90ac5 0x2e8c2c64c8b80e6 0x40c2eb4c8f8ada 0x1c5e38b85829953) (w 0x32ae60f822303c9 0x32b63b3846d1165 0x32be06080bb0d75 0x2a02658c03f17c1)) (q (w 0x15d448c4cb38182 0x5c5fa4cb59216 0x4c00b86fa996f 0x15c265cc905001a) (w 0x52c3324c5d98ba 0x2421186168ccb 0x32f61de8afe9977 0x66a25ac4b509c5))) (q (q (w 0x1d541b64cbf81fe 0x33060a4832a8eab 0x7aa5f6c5d917d9 0x15540068013002e) (w 0x331616d81609987 0x4c663c01703c9 0x19ac3514cc9840e 0xdbc03a819a8d47)) (q (w 0x3f441f4ccb9776 0x33362ba85ea81fb 0x1ea667c2671889 0x6b40d5810f0222) (w 0x5f40bd862880f7 0x4465238548821f 0x3312668c0ad0561 0x104c2d24cd38592)))))) (q (q (q (q (q (w 0x335e07f837299ab 0x33145a982290651 0x1c7401e832a99b3 0x33141954cdb85ca) (w 0x2b0266ec03d043a 0x138c2738a2f0802 0x1c4c1f0856e9583 0x338623c899a99bf)) (q (w 0x2ab2624c0391891 0x338e1b5837300da 0x16e2672c2e306d5 0x2a4c0d44ce78b52) (w 0x33ae1258c8e99d3 0x3312676c14f0655 0x33be195832f043e 0x26d2077c3c301dd))) (q (q (w 0x26d619e84f50252 0x33c66328c671985 0x93c6778cb10651 0x87c2b68571149a) (w 0x33ce1c1836c9963 0x2ffa189c3131629 0xe3a5ffc4c702a6 0x3437f4cf592f6)) (q (w 0x33de47c80170026 0x79a67cc25b1775 0x1fc267dc017001a 0x22dc00b8013001a) (w 0x22e4106883c99fb 0x25364a6856299ff 0x1eaa4a7c94f0ac5 0x6fc07c817f82fe)))) (q (q (q (w 0x5fe0c6817e81f3 0x2b2e0078acb1691 0x340609981250f0d 0x1bbc3fe85230ff1) (w 0x5c00687fc9a07 0x6343cc4d058026 0x49c41f41838306 0x1e3a680cd010efa)) (q (w 0x239c6824d07824a 0x5c00686be9a0b 0x30fa47ac8f50026 0x8344bf4c3f802e) (w 0x21943de81250122 0x1132684c77f0eb6 0x24324e3c29f138e 0x29ca685c851041a))) (q (q (w 0xfac079849f085e 0x134c29b853b005a 0x1f8c42d84ef09aa 0x263a079c85510c2) (w 0x114224fc9790146 0x4cc18d498f8146 0x343e1bc83929a1b 0xd1419781450f15)) (q (w 0xaec5508c9e9a23 0x344c55788249a27 0xb840368a171a0a 0x16bc1b5836f0c86) (w 0x23b42d285a90c12 0x23ac477826b10f2 0x23542fc85f511e2 0x341268ac92110be))))) (q (q (q (q (w 0xab41588c750486 0x345e1b9836f060e 0x210c50b820d1931 0x32744754d1990f2) (w 0x346e47785490be6 0x23b468cc2bb1a31 0x182443c8d1b05ca 0xdd41698d17104a)) (q (w 0x1c403b836f06e6 0x217c2ae8d1500ea 0x346443c4d159242 0xe443188c329a33) (w 0x1d9c06082c51166 0x34644128c971a2e 0xb4c1b183610d86 0x15d443c8d15112e))) (q (q (w 0xdd450b88f111da 0x217c1c183851a0a 0x2f415846319242 0x2dd43fe82430336) (w 0x225c1338113020e 0x83449f838e9a2f 0x1c4c68b88250576 0x18c42e885d30a7e)) (q (w 0x15d443c8d150aba 0x285c42188f111da 0x34141c3860506ea 0x248442f8383070a) (w 0x834607838e8c63 0x95413388250576 0x15242f988eb0b46 0xdd4304863111de)))) (q (q (q (w 0x21e4490885f0aba 0x18c650b884311da 0x2aec2f585c10ac5 0x2a442dc493f92e2) (w 0x24fc3428725053a 0x23bc2a485f311d6 0xaec47885750aba 0x23aa548c8ed10f2)) (q (w 0x16a42ca853f0b46 0x296c4e585b90ac6 0xdac16983170d36 0x15d4490885f04aa) (w 0xaec3188a1711e2 0x210c10688ed10f2 0x2d062ec8b408b2b 0x2aec2f5892b0ac6))) (q (q (w 0x1a1468bc9710c5e 0x8345488595053a 0x23b42ba88790576 0x165650b884311e2) (w 0x24ac2b18b4111dd 0x18bc55d893f0bd6 0x23b42ba887912e2 0x24fe50b884311e2)) (q (w 0x23ac5a0c5f911a9 0x168c1598ce69a33 0x225c68c8267188a 0x23b42ba892110be) (w 0x1654412863111e2 0x24aa49fc93f0e4a 0x1c3c1b5869f05a6 0x14fc389856304ce)))))))) (q (q (q (q (q (q (q (w 0x248442f855d127e 0x23c4476857510f2 0x165441286311086 0x1d9c5508c32927f) (w 0xacc06080ad1166 0x6a45dd8c450ffa 0x225e43c889704ce 0x1f2c1628b510729)) (q (w 0x2b405e88b30ece 0x34625a8c8790182 0x209449f8209112e 0x217c50b86310b2a) (w 0x23b42ba8d151242 0x914682459591e2 0xe0c1c283310656 0x99c0898bbb01fe))) (q (q (w 0x18c61718b4111d6 0xe146248c671a09 0x99c44b81a90706 0x341244bc22311da) (w 0x108466d825b0492 0x2d4447782b1055e 0x225c47587130be6 0x18c43fe822311da)) (q (w 0x225c1998d10912f 0x23c431887fd0446 0xd1457e463190f2 0x24fe3c5843d112f) (w 0x21e41978157028a 0x15d42ca8631104a 0x217c68a88f111da 0x2bf25a0c55d1242)))) (q (q (q (w 0x55c0a28b51887a 0x23bc2fa88d499cf 0x2d041998ce715b6 0x34542ba8631104a) (w 0x23c443c88ed0aba 0x2d06490885f0b2a 0x2c52638c26118e1 0xa74389868517da)) (q (w 0xe14321825504c2 0x95429f894e97db 0x2fb46828c651722 0xaec54882e516e2) (w 0x23c42ba8631104a 0x1574490885f1a2a 0x87410488ed10f2 0x23aa4a7c5951682))) (q (q (w 0x23bc2a485f318e2 0x253c1998cdb19ba 0x217c2ae88e71682 0x1e2a473c5951242) (w 0x253e199834514ae 0x209452b8ced16a1 0x157447685750c62 0x239c3fe894f05c6)) (q (w 0x23c443c85951a2a 0x2d42548c92110be 0x282459e813b029e 0x239c3fe894f1522) (w 0x15d42ca8631104a 0x1574478887911da 0x165668a892110be 0xe42318c2bb0725))))) (q (q (q (q (w 0x337419748e78672 0xb9c611832a929f 0x2d065f08c229523 0x2d4609e814703cd) (w 0x7025b8c0a312fd 0x2445284bed8146 0x1a4c39a4c238572 0x2acc48f888299cf)) (q (w 0x344612482ca9567 0x190a68ac2e50ba5 0x1d3268dcb150b36 0x2b2268ec3391552) (w 0x17f44614ac98402 0x348611a89c49a3f 0x2314469843d17a5 0x8641574bd38f0e))) (q (q (w 0x233c64f88749a47 0x278c076831a9a4b 0xe3c64c86a705b2 0x17bc4b9838e9933) (w 0x170423786b492e7 0x25c452d85eb0b7a 0x13dc1c786ab0d5a 0x17dc42d46b589f2)) (q (w 0x168c38182670a86 0x16e423785a90d72 0x22343568a5b0b7a 0x349e466853f118e) (w 0x231427b84f90726 0x34a646788d30aea 0x173c548849b092d 0x11cc23788d10a12)))) (q (q (q (w 0x26942de85d90b82 0x1aac356897114b6 0x15d429f88c7111a 0x269646288d3119e) (w 0x25cc1998a0d0726 0x234c46785751a52 0x17dc1bc8ba09a53 0x331456789909743)) (q (w 0xdac1b785af00ea 0x99c52b85a70b46 0x28341a08ba110b6 0x349c1ca83330686) (w 0x231c27b84f9087a 0x233429f87f31192 0x15d46948375118a 0x2832693c8cf11a6))) (q (q (w 0x25c42f78333134a 0x234c46785750d56 0xdac2d78cd2934b 0x216c13385a3188a) (w 0xd0c50683411742 0x269413983950ec6 0x231469483751a4e 0x223c3f988c9118e)) (q (w 0x233c2ba88cd0a7e 0x1ad44b94cd391a6 0x25ce2fa88c28d6b 0x11bc35c87030a86) (w 0x15d4463888d0b7a 0x269452d84f909ee 0x23141c989a58d5a 0x234a693c8d3119e)))))) (q (q (q (q (q (w 0xe5446288cf134a 0x26445678cd8934b 0x168c64e826119b3 0x2342694ca571192) (w 0x180458a897392e6 0x2e8442d8d291a57 0x28341a283410f0e 0x349c4d283330686)) (q (w 0x14fc3f988c719a6 0x14e24d2c8cd11a6 0x1c0c35c846f09ba 0x13dc27c85c10a86) (w 0x296c4d385ef0bd6 0x1aac35686af12e2 0x31122e0c5750722 0x2e8613385a30c12))) (q (q (w 0x18ac1a083770b81 0x216c2fb85430e0a 0xb0c41088c51742 0x269415982bb057e) (w 0x223c3f988c7111a 0x233c46688d30a7e 0x2ee439a45c190ea 0x24ca5dcc5df134b)) (q (w 0xf0457b8605143e 0x283438e8b1505ca 0x2a842dc4cd38666 0x34b62fc88c29a4f) (w 0x18412c45c18b82 0x34be3af849680c3 0x18614e80610541 0x3272596c4f91659)))) (q (q (q (w 0x5141974d318b52 0x7ec6584d338452 0x32c61128c8f0e96 0x32c44c0822519d5) (w 0xa7c01282149963 0x347c42d4ceb853a 0x82460a81a89a6b 0xb4c03a892b1322)) (q (w 0x2eec1b5836f13c6 0x168c1ca86090d4e 0x99c41f8a0d0b4e 0x232c29f88c91962) (w 0x346a658c8d30b82 0x168c41f86090c02 0x7c412a88d11932 0x230c030829d0bea))) (q (q (w 0x1ad42b9856d0412 0x232c29f88c7111a 0x1a041a988d3118a 0x17042a087050d26) (w 0x233465888211316 0x323a349c8cf1a6a 0x1843158209046a 0x29dc2b646b58d02)) (q (w 0x18435a820905fe 0x2df414e46818d02 0x1a0414282771a4e 0xe5435589710d26) (w 0x232c29f87f3118e 0x1504382835311a6 0x233465888210b82 0x1a064c588cf1a6a))))) (q (q (q (q (w 0x14fc3408cd312e5 0x2e7c4c846819a6a 0x2c445d88a570776 0x1ae445787870936) (w 0x11a41998a0d068a 0xe54230846f08e6 0x223434086a70bce 0x14fc44788c9118e)) (q (w 0x34d446988cf1196 0x150438188cd118a 0x2e8441045418b82 0x23342a082b30576) (w 0x34d4467853f111e 0x1f0c64745419a5a 0x34c42dc45c18ada 0xca401f857317c2))) (q (q (w 0x1a062b8856d065e 0x1a022a0c54110e9 0x1a062b68c8f049e 0x2f82349c26519c5) (w 0x1d2c5f983290076 0x323c125824f0f86 0x1ad64c082250ae2 0x16a42d182671a69)) (q (w 0x33a41bc80f29303 0x264432381bd00b2 0x5040a286770f8e 0x1e1c1088101023e) (w 0xb41048329065e 0xbe419983450686 0xe4c1ca8b610ac6 0x27945018937134e)))) (q (q (q (w 0x1cb4391872b12d2 0x1fcc46389810b72 0x15d418a82990a82 0x1ad446588c511a6) (w 0x17644ba40f3911e 0x23446698b15072a 0x23342fd85f310b6 0x1ad4465857501e6)) (q (w 0x3ce43a888f11a6 0x2342108c9811199 0x230c16985f5100e 0x8241e883170776) (w 0x22bc2b6856b1622 0x15cc2ba84691196 0x233410885b90b76 0x1a9c4f1888f1192))) (q (q (w 0x23141ca86ad14b6 0x20fc4698a0d1a5a 0x1e1a079c87501e6 0x84619983451a52) (w 0x2c5457b85e11a5d 0x17d410488d10d02 0x168c12a88c3053a 0x347c42d898b111e)) (q (w 0x216c69586819042 0xe4c3568a5b1a3e 0x83464788ca8e57 0x9b414e81fb0412) (w 0x20842d18c9d04aa 0x1f6c0fe82ea9303 0x173c46585730212 0x180469285b90ba2))))))) (q (q (q (q (q (q (w 0x17dc46889810b52 0x20fc469882110b6 0x2c4459f87629303 0x22bc21e846108f2) (w 0x15cc49185ef0b7a 0x15b41258251077a 0x2344658c8f0ae2 0xa7414f8209041a)) (q (w 0x168412a82610826 0x234c46285a3193a 0x264259fca371316 0x2df65d8829d1856) (w 0x15b445782090442 0x15cc23084690fb6 0x34942dc85bb1196 0x260459f85a90c12))) (q (q (w 0x1aac356897114b6 0x1cac41f8a0d071e 0x262c46988c510ea 0xe52395c0f31042) (w 0x1a0439689690422 0x347c42d8d2b11a6 0x1a065d183ba8423 0x22bc020820916f9)) (q (w 0x1184234856b0ada 0x344c2dd85731196 0x296c59f85a91a4e 0xe5435586ad12e2) (w 0x84441f8a0d1a6a 0x21d44c5872b06ea 0x234c46280f31042 0x295c2d78cd88423)))) (q (q (q (w 0x1e1c5d88d351a52 0x11a41998345115e 0x23242f3839508c2 0x1cae35388d3118a) (w 0x1a9c3958a0d0269 0x3cc41088750422 0x19c467540f3919a 0x8342b142118c42)) (q (w 0x3ca395c8cb0aea 0x3fc08940f39a5a 0x2ec0f582e3167a 0xdaa4c0c1a90182) (w 0x18242d7824b198a 0x104c1de8a31148a 0x22bc2348c3b089e 0x291c4c082ab011a))) (q (q (w 0x99c46288c9044a 0x824678871c9303 0x15d43218563070a 0x99c4c088cb0a92) (w 0x15044698d1f10b6 0x20844668937146e 0x11bc2348bb49303 0x16f401684a509f2)) (q (w 0x2d842b185eb0bde 0x25cc2a288cb0aea 0x1aac356897114b6 0x23144698a0d072a) (w 0x21d42a088c71302 0xb6466893701e6 0x287a395c5450e55 0xd240f58013070a))))) (q (q (q (q (w 0x10f40a2813b068e 0x2b6c38e833315fa 0x82468f885b05ca 0x151446585750ac6) (w 0x24dc2a088c912e6 0x25ca4c0c8d3119a 0x234c4c0883f0e56 0x3cc43a8541005a)) (q (w 0x7aa016c8cd126e 0x287c1e08cdb12c6 0xe4c1ca83750666 0x19cc3fa472b85ca) (w 0x223c0a283470692 0x32cc5a081ea8ce7 0x33c42ec88af04ca 0x2b242f6846108d2))) (q (q (w 0x25c433983d917a6 0x1c7419983950d56 0x152c447822515b6 0x21d446980f30e26) (w 0x2bc53243d9918a 0xb6696802c8ce7 0x20fe0f580ff0f35 0x21d41ca872b1419)) (q (w 0xe4c1bc89ec8e57 0x11bc1ca83410686 0x232c2ba85bd0b72 0x231c2fb88d10a8a) (w 0x1a9c07988750fe6 0x234c462802d0e46 0x2a45a647f3919a 0x295c59fc1eb1303)))) (q (q (q (w 0x1e1c45787631a66 0x118423484790a92 0x1cac1998a0d068a 0x1fcc42d83950bce) (w 0x3cc43a88c511a6 0x1cae466802d0d4e 0x1fce39585fb10b5 0xf641728a1f107d)) (q (w 0x28341ba83c119b6 0x1fcc1ca83930666 0x152c01686a710ea 0xb6079872b0b1e) (w 0xefc1048bb3115d 0x15d42a08b610ac6 0x1884338821281e7 0xf0621a89e0877f))) (q (q (w 0x2a4c1ecc2690559 0x14e427b83c08a83 0x269c07985ef0b6e 0x1abc49b897114b6) (w 0x223435386ab0d5a 0x28341c88575118e 0x86c10b84691196 0xe0c05a87f5115e)) (q (w 0xaac1568375070a 0x347c42d8267188a 0xacc44788d3118a 0x1d8c15d8821057e) (w 0x233443a802d058a 0x29c52a402d9a5a 0x19c605d82ac81e7 0xaba016c02d119d)))))) (q (q (q (q (q (w 0x1852395c0c10446 0x10742d241898312 0x1fce1628c328ec7 0x1fd62eb8807092d) (w 0xaba410c2090639 0x1bc44bc483f811a 0x824495488f9286 0x231e0978614918b)) (q (w 0x6f24f0c5d914ed 0x1e0a506c94306ba 0x1e0e0de866106aa 0x2d944a186a711cd) (w 0x26ae29189aa91cf 0x161252ac4691331 0xfbe2b1856707de 0x231a0c2c1850311))) (q (q (w 0x13e429a41898256 0x231e2a185668b0b 0x29de04e80970c49 0x1a062a285e10d01) (w 0xa7a5becd010f8d 0x151462e4b9f8d42 0xeac37284fe9743 0xa2414985a48757)) (q (w 0x262c5ea832e89ff 0xe4c4c386a7023e 0x1d2c64d8be08dcb 0x2ece1128bf30652) (w 0x2d8a5dac13b1321 0x15142334b63849e 0x1a062d6868097a7 0x17ac2f784a50bbd)))) (q (q (q (w 0xc1c186832897ab 0x30ce19d83909857 0x2a5a348c69105b1 0x2e4e5c98a978572) (w 0xdbc37e837513e5 0x99414049f38a76 0x281e5038d0c8503 0x63e30e8659031d)) (q (w 0x19660e086a10545 0x120c68a46a184aa 0x32c606082ae9933 0x35a659c09112fd) (w 0x25140df40498092 0xe641ce84d681af 0x336613380da99a7 0x82414d82af01b5))) (q (q (w 0x1a42671c2b3011a 0x324a348c1e101e2 0x2dd406d4c938182 0x346e160839499d7) (w 0x2c7c5ae4d1f866e 0x1a8c1c04b1f8266 0x1a8e2868af08703 0x5da692c0bb155d)) (q (w 0x99c6684d2780a6 0x34a606082b099a3 0xdcc15582d31041 0x231e33688c69043) (w 0x31e43b084690ed9 0x2bce0c08af28ec3 0x238a63cc09d0859 0x4a45554d2b89de))))) (q (q (q (q (w 0x4a45544d2d8672 0x96c16382ac9553 0x34de0948d1c9a5f 0x1df240ac8150f75) (w 0x1e0217dca8505f6 0x63a55bca85156e 0x4a43ba4d398fee 0xaba69dc4c71a02)) (q (w 0x33ea69ec2c9042e 0x238267dc2070026 0x221269fc8dd0be6 0x16b43b14d418bea) (w 0x200c29189768ec7 0x5c009819a92ef 0x17d42fc89109a87 0x16841d18ba69a8b))) (q (q (w 0x35142d586c4974f 0x16b42d24d478bea 0x34fe6a28d3e9a93 0x34126a5c5f50d89) (w 0x1bc2682c3850706 0x350443b4c6998d2 0x353617b86909a83 0x1eba579c52315e5)) (q (w 0x17e467b4d4f8bf2 0x354e2fc88ea9aa3 0xdaa341c6830545 0x17cc48a47558eaa) (w 0x30fe4808c3e9aab 0x355e48a85f511bd 0x356645885f5117d 0x22ea6adc5f510ed)))) (q (q (q (w 0x220245dc8b10bf2 0x357e43b8d5d8bf2 0x29fa6b0c52313b1 0x1dba6b1c2b9012a) (w 0xcec3ac4d658bea 0xe4415c8d678ee2 0x290c3314d698726 0x2cbe15d8b2e9ad7)) (q (w 0xca26b6c5f3121d 0xaec3724d6f83ca 0x35c62f988f88dcb 0x26526b9c6fd0a75) (w 0x30f2571c97915c6 0x3ec4bc4d758576 0x35e615d8d7788d2 0x6da6bdc1bf0f7d))) (q (q (w 0x1b40cd4d7d8a3a 0x1ec40c088de9aff 0x360e4d481349b03 0x1b4c5804d8592f2) (w 0x9dc11c83809603 0x235c2954d8785f2 0x2c044f2862c8a57 0x36262d48d6a8c5b)) (q (w 0x362e46f85f9121d 0x363667d8d4306e5 0x363e29485270d79 0x227a6a7cd4f0f55) (w 0x24aa6c8c8910bf2 0x18aa34cc2a30d32 0x364e1c886bd06fa 0x1d926cac6291b1d))))))))) (q (q (q (q (q (q (q (q (w 0x15e446a4d659aca 0x365e2fe87648af3 0x26c610689b11861 0x2e56277833b1729) (w 0x21da6ccc0f50e51 0x17a26cdc8530bfa 0xcba2f4c5530a9e 0xe541048d9d8666)) (q (w 0x4cc4204d9f8542 0xe842b54da19186 0x27d46864da3874e 0x1a8e28986a293eb) (w 0x14da4fac9f50729 0x1c7a28bc5170d46 0x8a462d46a388c2 0x36960258145015e))) (q (q (w 0x66a5a9ccc516a5 0x302a6d3c0090016 0x352c3fc4c0b8576 0x4c6628cf29b53) (w 0x36360b08d8c9b57 0x35ba6d6c18d1069 0x241f24d6f83d2 0x4de32681369b5f)) (q (w 0x19361a382dd1981 0x261a538ca710639 0x8a40f54db1823e 0x11942c24db38e26) (w 0x28dc50180ee8b0b 0xcec27785ee81df 0x36de1e185669b6b 0x26a61c989a912f1)))) (q (q (q (w 0x36e641e833b1181 0x36ee31f833b1971 0xe261c58389185d 0x4c00680170db1) (w 0x1fdc44889c49b7b 0x228c4e24dbf91ae 0x2e9a4e2c80911f6 0xc725d3c3bb0b5a)) (q (w 0x1e8a6e0c36b05a6 0xa2467d4dc38a46 0x21a4666886c8513 0x27245e44dc590ca) (w 0x17e44714dc78a46 0x236a6e5c9131b93 0x1fd26e6c9070bf2 0x17ec4254dcf82c2))) (q (q (w 0x28c3de484b906a 0x301c4344dd190b2 0x2dde5bb8688980f 0x66a6e9c4691b8d) (w 0x21aa6eac36d143e 0x1dfa435c5f50bfa 0x23826ebc7890bfa 0x3766435885d0bee)) (q (w 0x376e467851711bd 0x37763c485f50f29 0x145e09384f10a2d 0x373e00b8cc31b9d) (w 0x5c009800d0ff1 0x37862fc87909bbf 0x49c4654de38f12 0x36f647e8dbc9bcb))))) (q (q (q (q (w 0x24226f3c5fb10d1 0x13f44604de98786 0x11ec29b4deb8f0a 0x374e0518dd29bdb) (w 0x21b26efc8d91bbd 0x13f43a74def89fa 0x14e46f5846b0ee2 0x15d41394df18a6e)) (q (w 0x37d62ba887e9be7 0x37de0b9828f1709 0x257a6f7cdef0efd 0x14dc29c8deb08d2) (w 0x22c404a87649bf3 0x37ec15e82a09bf7 0x21da6fec8df0eca 0x379c4874dff8a2e))) (q (q (w 0x380601b8ada9bcf 0x377a701c5fd1161 0xedc2854d519aa2 0x53c0ab81ea9c0b) (w 0x28e60518a389c0f 0x268a131c26308b9 0x15aa4d1c0a308d2 0x1264563456b8aae)) (q (w 0x11ac6414bfb97f6 0xf6c2724c838de2 0x382e13585a69c13 0x4c103800d198d) (w 0x1eb457988da998f 0x380e70188589c1b 0x245c4718dd30f69 0x10042854dd39182)))) (q (q (q (w 0xa0a707c4e309ce 0xf6c55e82838746 0x238457987b29c23 0x3206640885c9c27) (w 0x179270ac4110775 0x117a25ac9dd096a 0x60442e42838506 0x2a662ba8a9893bb)) (q (w 0x9ca70bc041045d 0x92c2b64273857a 0x254414f4e19843e 0xe8c2118d6e92a3) (w 0x118422e87609c37 0x37bc2fe8c7e9c3b 0x35bc1148c1e9c3f 0x1dc404a88c09c43))) (q (q (w 0x32be0618cae9c47 0x2ffa559c2991565 0xc5469d4bff8286 0xe261c383889a77) (w 0x258a3e7c4c70f9d 0xb6c18949638202 0x2d060058b408627 0xf0238bc54f0e2d)) (q (w 0x156c34043c18aa2 0x34e64488d388d03 0x14aa435cd4710d5 0x17a4284452b9122) (w 0x17a600c8b408a13 0x79a5a0c46b0899 0x1f3a6a3c1510296 0x2f760aa81c717ba)))))) (q (q (q (q (q (w 0x38963b285230ea1 0x37ca713c28f19f5 0x365c3ad4df3857a 0x30c64de8c309b2f) (w 0x2232714c3a50b9d 0x13d43c84e2b99a6 0x85c5144e2d919a 0x38be17181e89453)) (q (w 0x217a718c225191d 0x36a42dc85b09de 0x29345d94e319c62 0x38d606d8e33844a) (w 0x217a23bc4770d71 0x1be25cbc86d172e 0x11da37cc3a1075e 0x2444a8447188e2))) (q (q (w 0x233c27788ec88ef 0x216c4364e37922e 0x38ee29188e29c73 0x2d82676c2e319d9) (w 0x3fc5c14e3d877a 0x33ea0adc15b0032 0xe9437c4b8384b6 0x16a43dc46f9875a)) (q (w 0x38fe05383d88f73 0x53c2e984bb1c1d 0x390624a8bbf05ce 0x1fa436c88970ef1) (w 0x35d41514e438d7e 0x37d42f74d75853a 0x1bd44b48971026a 0x2b6a6fac53b0dfa)))) (q (q (q (w 0x2b52722c2e515a6 0x2cf2723c2e3029e 0x392609d8a571412 0x32ea725c14908c5) (w 0x2b4c59e4e4d8152 0x2cac38987f495a7 0xdbc1c28daa9c9f 0x1b7629186dc9ca3)) (q (w 0x1c72568cad117e9 0x1b46a1821718ee 0x190c1b98383070a 0x21da6a1c2e504ca) (w 0x394e43a88850dba 0x394c727c2e51c9d 0x5543f481d10f46 0x395608f8c570296))) (q (q (w 0x356c4428b2b1abd 0x1e8c57988769ab7 0x1fa46ad8e57832a 0x1efc08f878109fa) (w 0x53c6ff88749ab7 0x1d7472a87bf1ab6 0x13f443f857504e6 0x35026adc0db0f02)) (q (w 0x356e6ad8e559c8a 0x21d4724882d1445 0x1c8c27484ef146e 0x1d7423c8a9904e6) (w 0x315c0a081cd03a6 0x1e8a72cc87f0aea 0x393c7298e5b83aa 0x52409d87e91cae))))) (q (q (q (q (w 0x9cc3ae8e55023e 0x36c72c87bf0aea 0xd246934e5390fe 0x394412f8daa9a4f) (w 0x21d40a48e5484bf 0x356e6ad8e5309de 0x2bf413983450e9d 0xd146fa474f8aea)) (q (w 0x36ae3a7878f1382 0x1e1c3ca86dd0f11 0x393e0088e4e8f0f 0x2bf41a287870ee5) (w 0x1eb436e88da8f0f 0x393c3c3890b1196 0x47c0aa8dab03a2 0x7340528daa8dbb))) (q (q (w 0x1b766ad80db0dba 0x1da43e883451845 0x7023c3c74f0f1e 0x11a405185e71286) (w 0x26343b94dab8576 0x1e246ee8af305ca 0x47c57e83450eea 0x20c0868d7c931b)) (q (w 0x38340b58537070e 0x1aac3578653134e 0x1e3c3e88345026a 0x20e08f8787131a) (w 0x3772086c5a90c25 0x241a3c3cafd068a 0x11a445c85f31762 0x242c1a28df508c2)))) (q (q (q (w 0x39142a487870f1e 0x356c06d86dd0106 0x1b760a581d68107 0x23436e81cd03ad) (w 0x9541ba838714fe 0x390c171837306da 0x36c6ad82bb0106 0x1dcc57987888107)) (q (w 0x38343e846dd8eea 0x1b7636e834515fa 0x1dce46d85f51215 0x39146ee834515fa) (w 0x6640ca86dd023e 0x37943e8478781b6 0x1b746ee834515fa 0x3fc0c981971c8a))) (q (q (w 0x20c3c38e431c8e 0x3782041cd5b01b6 0x13f463f8ddd1656 0x250c1ba8a7c8dbb) (w 0x1cc0de8ddd0c86 0x5543ba86dd02f2 0x10f427e82bb023e 0x113c51b85e68dbb)) (q (w 0x263623480a30f0f 0x1b7472284fd1bb9 0x13f421e8e470ef2 0x20e6ad80db0106) (w 0x2e4037876113e5 0x27ce12a8c188dbb 0x6a53ec37306da 0x29f417186bf1be6))))))) (q (q (q (q (q (q (w 0x7340e9808d0dba 0x6e06d82bb0282 0x1b761b7826b1a7d 0x32ec4584c199c9e) (w 0x261c2fa8d3f011a 0xaec7098c1906ea 0x5247278ca31b56 0x356c08f80830036)) (q (w 0x393c6b281d501b6 0x15d413980830292 0x524727877301b6 0x34c464f4c198106) (w 0xe4c69f86ad14b6 0x1dcc15d86dd06ea 0x3064722854901b6 0x17d44544c199ab6))) (q (q (w 0xdbc1b681e705ca 0x1fe457986ef070e 0x1aee08f813b0d76 0x1bbe1b682e31b51) (w 0xe1c4ec8e491a05 0x36c15d86ef06ea 0x79a35dc6bb1c8a 0x1bbe1b7836d05c6)) (q (w 0x2bf41998e491add 0x6c60c86ba9a07 0x22c200dc0831ab6 0x118469f85f51762) (w 0x328c6d58e1313aa 0x11a43e246bb8a92 0x250c4d381bd0a76 0xe4c65d86a70d5e)))) (q (q (q (w 0x190c3fa83750e26 0x47c0a486bb05ca 0x34fa35dc0110576 0x1cc2a480750b4e) (w 0x1b403986bb1c8a 0x356c06d8199032a 0x1aee00d81790106 0x21ac60cc2e50fe9)) (q (w 0x7ac0cd87f9070e 0x34c60a481410276 0x352e0cb8d4b144d 0x27426bece490335) (w 0xd4c6be819310d6 0x340a6becd311c8a 0x35f41c3819b0032 0x34c47228d4b0ee6))) (q (q (w 0x356c00d86bb01b6 0x393c4b9401b8106 0x2ec46ac46bb8292 0x296c2de846108d2) (w 0x1dcc69f86ad0aea 0x152436e83750726 0x356c15d86bb1c8a 0x6c277808301b6)) (q (w 0x1b766ce81348d77 0x762681cd711201 0x5245da4d279a4e 0xc9c4c58c24976b) (w 0x33ec1c983490d4e 0x23241ba838504aa 0x391c377837319e6 0x2ed4231801905c6))))) (q (q (q (q (w 0x36c6ad82bb0d76 0x1aee00d84ef0106 0x344a464c1490059 0x349c2d4822f1b3a) (w 0x2bb439084b70c26 0x2b5427183630932 0x2324722877312e6 0x36c0088199032a)) (q (w 0x118c7238972845f 0x1aec1178bb51c8a 0x356c00d84e909de 0x6543cc401b8106) (w 0x393c6ab40838332 0xe1c2d58d8a845f 0x1f5446f8af30f62 0x8be08f822f02aa))) (q (q (w 0x8bc35dce451aad 0x1f52117c01b12be 0x5240a08e371bb6 0x6c11786bb023e) (w 0x1dce23d8080845f 0x1e4a3cccc0f0725 0xdd41c387731c92 0x8bc36c80190dde)) (q (w 0x38da117c01b1106 0x47c579895f0292 0x1ec446f8d571c8a 0x23260cc81950faa) (w 0x232436c80ff0d75 0x375a00dc01b045e 0x387c117cafd068a 0x6c06d8d9b137e)))) (q (q (q (w 0x365c72688668d77 0x9cc4d98dab1c06 0x366c27789bf0aea 0x1aec0a081491a6a) (w 0x1aee00d80db023e 0x1d3e3a784fd1bad 0x360a464c9690269 0x1e3c29d8aed868a)) (q (w 0x1b723a7c74f12aa 0x36c2f8872d12d2 0x236c4d587ac8be3 0x1d3c0e785f110ca) (w 0x179c4c582a10412 0x247c04680db1b36 0x73405280b90ec2 0x11a44c08e028be3))) (q (q (w 0x365c433882708c2 0x1b762ba82bb04e6 0x118423c89811b2d 0x15645a7474f90ce) (w 0x24dc5b0853f0b42 0x108c1e7874f0bce 0x247e43383bd002a 0x123c48f898d1c05)) (q (w 0x13941de8dd91366 0x13a42778d3509c6 0x26fc4c6c2bb0dba 0x1aec2f880db1b36) (w 0x6c6cd45f18036 0x30445df8a248d77 0x26ae27484ef1a6a 0x8bc579c1d31b2d)))))) (q (q (q (q (q (w 0x15d46ec89ab04e6 0x1f942fe87f8845f 0x18d453b82a09357 0x27641bf86fd03e6) (w 0x218464087a10a6e 0x36fa5a7c7e310aa 0x2e943cc852704ae 0x2d3c2fe87ab06f6)) (q (w 0x4ec196820903aa 0x375c4d580e305ce 0x36c4d98dd91b2e 0xd04237847304af) (w 0x209c19983450686 0x15d415d8afd04e6 0x26aa117c0db045e 0x13bc69a8dd9177e))) (q (q (w 0x6c4df822f09d2 0x34d2117c6bb0be2 0xcb627484ef09c6 0x365c3b080950f0d) (w 0xef448f81d31c06 0x263427184e5091e 0x13f469a8dd70292 0x26fc36e84e909de)) (q (w 0x366c06d82bb1bb2 0x199412b45f18036 0xccc1a283430682 0x209c57e846f08e6) (w 0x41c2ba832d04e6 0xaec4d589bf01fe 0x8bc6cd85f101b6 0x6c4dc422f8036)))) (q (q (q (w 0x2954701401b845e 0x156412f422f868a 0x99467485a3042e 0xb942a48d3f04af) (w 0x2f52139c26506e6 0xe441ca82ff134a 0xcbc2df83330bd6 0x2d84104854d05de)) (q (w 0xbbe2ba8927149e 0xcb6234874f1c05 0x16f42db82b30f71 0x14ec37b8a5b0a9b) (w 0x219c4df8575065a 0x24dc4b882ee8be3 0x1cb4391872512d2 0x52427283bd0a9a))) (q (q (w 0x26fc1968dd70aea 0x13f469a801110ce 0xbbe2f884e909de 0x9ce00d82731b36) (w 0x169a196c48f0ba5 0x6546a18d3f0a92 0x153603980750332 0x35122f8c87d1b36)) (q (w 0x156c46c85a7162a 0x1cc03a854d0aaa 0x153417785f08a9b 0x2cf2139c01b04e6) (w 0x392c3bc42ef829e 0x99c17183728be3 0x17d460c86c48ccb 0xd4235dc1eb0ff2))))) (q (q (q (q (w 0x35bc0fa81f902ca 0x17c626386f90be2 0x33ea36ec9ab0d76 0x40c2ad8b3d042e) (w 0x34fc37ccaf7162a 0xdcc6798713070a 0x6417186650dde 0x375c584822e8e4b)) (q (w 0xb9c042813b0206 0xac56c422f9bb2 0xf0c39c8e03126e 0x82419985650bde) (w 0x366c11783310656 0x15d46ec808505ce 0x2c6c58c422f89de 0x159623483c316b6))) (q (q (w 0x8be392822f1a69 0x85c67d86f91a05 0xdcc6798713070a 0xb8c33286ef167a) (w 0x2faa392c14f0032 0x21417384951612 0x1d3e392814f1bb2 0xe142f986f91215)) (q (w 0xdcc6798713120e 0x6417186650dde 0x1b743a7822f137e 0x21da117c2730036) (w 0xe940f446dd9b86 0x1fc401585cf0ba2 0x17dc37f86c50aca 0x1aec27787e50bf6)))) (q (q (q (w 0x1afc2ba85f11322 0x319c193456583d6 0xe142ac8017042e 0x99c5dd85a30706) (w 0x2eea2fbc5491a7e 0x345438982670c0a 0x3fc08285f715ee 0x14fc4b245f7820e)) (q (w 0x175c2ec82090666 0x37642e983310656 0x41c2fb89bf0aea 0x8bc2b2810501fe) (w 0x1bba117c01b04e6 0x95c6b64273870e 0xdcc1728549122a 0x355212bc9b904ca))) (q (q (w 0xdcc389890f0df2 0xb8c3328383070a 0x26e436c80190dde 0x95e117801b04ae) (w 0x26e42a685f70db1 0x6e117801b04ae 0x246212bc0b70f51 0x17f42fa886d1c9e)) (q (w 0x10f46b0456591c6 0x20cc72487b50576 0x1bbc332827306ea 0x238c6e585fd10da) (w 0x245c2b286fb115a 0x2462139c01b110e 0x17f42fa886d1656 0x391a2b2c8e31b96)))))))) (q (q (q (q (q (q (q (w 0x159437d89ad0e4a 0x1692139c01b04e6 0x66437d45658c12 0x374c41946bb832e) (w 0x1b42a681951976 0x17dc72446f99b96 0x145c3cb86f90df6 0x9cc35d87d911a6)) (q (w 0xdaa37cc01b11c6 0x372c03a80730aca 0x238c2fa891905ca 0x1bec2fb8e468e4b) (w 0x6c13986f90e4a 0x2eba00dc01b135a 0x7543ca427380ee 0x38237cc76f0bef))) (q (q (w 0xb8c569405380a6 0x1d3e1a18d1a8e4b 0x1bba3bcc1d50ec9 0x3184439478797ae) (w 0x20ce1598b748f73 0x247e03a806d0c2d 0x249e08281070bad 0xabc15882491705)) (q (w 0x263602084e492cb 0x2bf24c8c00b17f5 0x30c56849a589d2 0x2b4e132837295a3) (w 0x1162196c5e10659 0x138256cc3a10746 0xd4258cc3a50742 0x7a46b783310282)))) (q (q (q (w 0x2c6e0fc81f503ca 0x2d3e09a82bb12f5 0x111a2b5c56b178d 0x1c0458d83ad0742) (w 0x2e45a6444783d6 0x2f640f58c008e03 0x1ac25c1c3db102e 0x34ec5be4baf858a)) (q (w 0x274c2118b8296fb 0x110c2d04bb592ba 0x8344954bbf8872 0x22625e3c84d1212) (w 0x7d46474bd7829a 0x7ac6148bfb83ca 0x2f1c4174c0f9852 0x21643f98868905f))) (q (q (w 0x66436c47f38eb6 0x9944d04c11832e 0x3186162875a9833 0x33a647e88a50775) (w 0xe9c1d2801917c5 0x344e15d86b09a07 0x20da68dc3dd0f49 0xdc2724d27956e)) (q (w 0x13941f28d318076 0x2f6a69dc1550f52 0x15546234d45867a 0x320e6418538988f) (w 0x272623589c90b31 0x1ea26a5cdf91165 0x11a446f4d5b8362 0xf5c03c4d619162))))) (q (q (q (q (w 0x6746d784e49adf 0x1f6a0cecd3b02aa 0x155e2aa81ff0aae 0x219a69dc97911bd) (w 0x27ec0de4d7186a6 0x360e30387109afb 0x15142218b8b0a61 0xec45db4da98e22)) (q (w 0x1abc4d38d3a976f 0x21041bd833b0722 0x22c447188770f56 0x14745eb819d0bfa) (w 0x35c46d48bb706a6 0x12c222419d9242 0x139407c83e5011a 0x1bf4159811f13ca))) (q (q (w 0x25e42ba8d770e3e 0x365c3c488df08d2 0xdec0bf89c90102 0x21dc3d588db0f92) (w 0x6742fe88b111c6 0x2edc49a84b30a62 0x35c41a9851d1b52 0x34c400d40819242)) (q (w 0x73c3c440f99ab6 0xcec46f84691332 0x17f47018bad11c6 0x360c07c89bf1b36) (w 0x2044908d7106a6 0x1f1423487d481f3 0xe441a08620833b 0x47c38f8359030a)))) (q (q (q (w 0x2d841de83c709ca 0x16dc2d4815d0a7e 0x24dc52d82c3057e 0x1bc437b8d7712d2) (w 0x11a44bc85750dfa 0x21dc46d87c911be 0x235c3fb88b111c6 0x14bc28e85fd1122)) (q (w 0x248404080f91b06 0x55c59c40819ae2 0x139401e8bf881f3 0x6162a283d51746) (w 0x23e21e3ca0d0ffd 0x88c11747ff8bf2 0x21040a48bf3065e 0x25a41c883330676))) (q (q (w 0x14dc15d86fd01b6 0x1eac46f837b174a 0x17f4471887711aa 0x13a428e8bb70a16) (w 0x219a490c0810972 0xd144cc88db194e 0x2e044c484690f12 0x238c43b88d511be)) (q (w 0x14bc2fe88d91162 0x20604083531242 0x26aa490c2fb0729 0x20400780150032) (w 0x2634722408186a6 0x8343ac498d95b6 0x96c0b04a0d8ed2 0xa043ce4b3985c2)))))) (q (q (q (q (q (w 0xdbc59c836c8f3b 0x2e9611386f29673 0x2f5e114815715b5 0x2db4039819303cd) (w 0x64c0f54d3b8c86 0x360e1f0865c9ab7 0x36ae1f082270ae1 0x1b0c0c981e706d5)) (q (w 0x356a3cec2810f3a 0x15cc5714d5b832a 0x36be0d88b3895c7 0x79a543c191150d) (w 0xdd46224dc384ca 0x2e1a6edc3910566 0xa041b58b490b9a 0x28c26f0c2670f3a))) (q (q (w 0x21ca221c4430872 0x12e449a4de592f2 0xcec68b44b98966 0x24d43558134926b) (w 0x37ce05186829a2f 0x34524a6c53f1299 0x258a25fc4b3097e 0x2a1c0e681e7036a)) (q (w 0x83442641b58322 0x4944fb4df59212 0x13e44b48d929c1b 0x1bf415f82c309ee) (w 0x15d44bc8d77172e 0x1f8c28e842910d2 0x21b442a886110b2 0x36a4432885f0f42)))) (q (q (q (w 0x12e42984d938102 0x219c5db8da91b26 0x21b441a88530676 0x2b8c4344d938102) (w 0x1c441ea85a91306 0x218c5c088590a3a 0xbfc1c04ae38102 0x25a44b883911b8a)) (q (w 0x1bf437a82bf0586 0x21a42ba89791aee 0xcec43088590fc6 0x67c436883510a6) (w 0x364c571851d10ca 0x364e040885f10ce 0x23620c2cca70309 0x17e448347ff8ffe))) (q (q (w 0x27ee4fd8bec9b8b 0x23aa709c6530d55 0xcec2fc890f1b0a 0x1dac5d286fe9c3f) (w 0xe5415982c51282 0x23ac4bc86fd12d2 0x182c0d185f9121e 0xcec28e8e1f01b6)) (q (w 0x2c45d28bf491d7 0xacc16289410eca 0x25a41ca860b0346 0x14e46c286fd1046) (w 0x23ac46f88d508d2 0x357c28e8dcb0676 0x1882058cd931176 0xe4415f82c306fa))))) (q (q (q (q (w 0x2644b48189072a 0x25e438f8dc70dfa 0x1f4c487818108d2 0x17e440288f70f5e) (w 0x35746e5833b1aa6 0x338c0df48eb9b22 0x2e2416c81791256 0x99434681e701c6)) (q (w 0x1d946228621174a 0xafc161837506fa 0xe541c882b3058a 0x1bf44b489e50d3e) (w 0xcec6c289791046 0x21dc3e488df11aa 0x235c3fb87ab11c6 0x2c445d88eb0b7e))) (q (q (w 0x15fc6c980810a3a 0x3b427b8a728163 0x15ec29b80a10136 0x269c150892b0636) (w 0x1abc4c589e3126a 0x8341ca86a70d56 0x74c3b540a18676 0x35dc4cc82c50f22)) (q (w 0x243c2ba833b08d2 0x17e44898881120e 0x36fa2bdc8eb1aa6 0x17bc1be84f909ee) (w 0xb0c4b489710722 0x35dc37e86f5057e 0x23542ba833b12f2 0x238c43b88db11be)))) (q (q (q (w 0x14c4214857b0f56 0x2c445d87131716 0x345a058c57f0a3a 0x22e42ba883d19fe) (w 0x15ee4608db9117a 0x2acc23680950d15 0x2712411c8830eba 0x14dc2c2837d09ee)) (q (w 0x161635586f50722 0xf9401a8d310889 0x1ca42f643e589ca 0x47c07683e509d2) (w 0x25c43178bc70636 0x2acc15b82b50b0a 0xcec10680a10566 0x228c3d8890911da))) (q (q (w 0x147448b88fb1012 0x24d2050c57b0852 0x23a44a986ab041a 0x111619d8d85026a) (w 0x388c0e98dd30fb1 0x2adc37e86350542 0x23c46858d8512f2 0x147405082bb088a)) (q (w 0x2862bd8bb70102 0x212442685751af1 0x28442885859086 0x376c1ca40a18af6) (w 0x25062ba8d7691d7 0x110c06d851d0141 0x36a45db84b90a62 0xf92050cd930162))))))) (q (q (q (q (w 0x14f415984e917fe 0x269c14e8d750a6a 0x158c387870d0c6a 0x8342ba84691046) (w 0x221c41b88791106 0x14fc050887310fe 0x168406d825504d6 0x14c421c84430b4a)) (q (w 0x364c28e86070972 0x2865db80b11b52 0x2c619d8d851b15 0xf9648389990f21) (w 0x17e446d89990f11 0x34646c5846907ca 0x362a1f2cab71b96 0x2f1a25cc51d088a))) (q (q (w 0x1c0c16985430e16 0x9ac0ca862506e2 0x139436c83bd00b2 0x1e4c24a85031ade) (w 0x494097812b1582 0x1f5410689fb023e 0x111440488a31212 0x163c2df851d0676)) (q (w 0x25e40518a20888b 0x23c468587d90576 0x11142c24535922e 0x161c6d744458a6a) (w 0x22ea29ec79d1b06 0x36c68c8dcb0162 0x14743ff8b810a7a 0x15fc3038711070e)))) (q (q (q (w 0x181c0508d930e22 0x36c25c85348163 0xf940e78d6f0f3a 0x2c43ff8b811176) (w 0x364c050852f070e 0x2fa21f2c57f0a3a 0x6d41b681c90b9a 0x36c2bd84450322)) (q (w 0x10945c085a51462 0xf942d58c4702ba 0xe1c297851d0162 0x2c630380a11b26) (w 0x35746538de10309 0x1094518418590ee 0xe1c29782810c0e 0x15d429f8c68836b))) (q (q (w 0x181c441815d12f2 0x35740da80db041a 0x14bc28e818510fe 0x21cc43b8d93070e) (w 0x2e0443c8837110e 0x28605080b110fa 0x2c65c58bbf0a61 0x22f43c28aed1a95)) (q (w 0x190a0aec8731182 0x118a0c2cb6d00e6 0x1c4c703849517ae 0x180c50f8b151a2a) (w 0x219c17284c70c16 0x1b58142 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,126456119214177),(16,1188999232510689289),(17,454634856302932895936409607748017654521874),(21,134706483552362),(22,1753174),(36,45199106610914672441202857689368068102),(41,62870636635067122243977356),(43,7822338328240803946633),(46,12215115830),(48,747805852612901954708832616486),(49,454634856505781752285016908601761049657410),(52,1058472916629209118),(60,8412683683694915035271),(61,3166841946425577600608726120151796729356886022),(62,129207784546474),(64,1094496219915993147),(65,842258351797813276),(66,1523819),(80,8966113033551816966326),(88,8966176089994920911004),(89,927841585306673206),(101,927837191354318991),(102,963870386419859607),(104,10200784913),(107,176473696845838),(109,1425454),(119,562165413741641321675455296180960576946210),(121,842269899086766219),(123,64987511112390551941013518),(124,972895730502393991),(125,1589832797848731696),(126,963870386016690230),(134,134155184078957),(135,123615100178952994481725446),(136,8929246549407895470222),(137,1058448728716075162),(139,1094492921246490777),(140,1058459725644046478),(154,1441214007528063023),(155,118477903405421912725274630),(173,529895163227535145601818878086),(174,927825092296687663),(176,1026919683100868776),(179,1445681871819456526),(180,1585329197751664657),(185,1094503917571096746),(191,85765866643483),(193,711654509138894875),(194,1094478076094898315),(196,117570471175457090184601610),(199,1825580289944514897476308764278790),(206,927828391167139870),(209,1094478076094701715),(212,1058448728514674830),(218,8966171583646111744194),(221,10552249214089105162254),(242,873790146729820294),(243,873792345753075846),(244,873796743799586950),(245,124804368777350),(246,11142297321521979711530),(249,14905419600110310195234),(250,873791246241448070),(251,873793445264703622),(252,873797843311214726),(259,107214464712872),(264,411078048925814595148352666896638757109794),(265,10847144907794660253702),(266,10847144912192706764806),(277,819750800968704134),(278,1035927981531660455),(279,8486326506313602703457),(280,1035927981128999046),(281,1035927981531652230),(285,1099011912359174291),(299,7932924206644854997131),(300,10994736881380184383498),(303,8412557571358463312011),(305,1049452525919731854),(310,837765199746654346),(311,1053937981860438154),(312,1053944579064422538),(313,114363102224523),(319,25942769225122153660684405521167855167062856146970),(321,8412692695292820635790),(324,1026919682966642856),(326,1040440377856114857),(358,11879694480),(359,3023159),(364,11289920815357093109778),(373,837769598330101906),(374,1089971177462849682),(375,968376736504135827),(381,100065759207481),(382,123615100291544634567647238),(385,127243722429311588778786836),(389,15638044840),(393,8966135536155247419546),(406,133605092925618),(422,12416630936),(423,1441187618644942865),(448,247606446115881701997610811420),(452,103915124400186),(469,2434136767347830231678982132613144),(479,2069053383298060412922936460328966),(480,32947139713123221101887532),(482,1058448728715903115),(483,130881457249631660283256854),(484,12027664488512367419398),(485,12027736546106405347334),(486,12027736550504451858438),(492,1058442681200525451),(497,10201276503),(499,2941263),(503,891425031574052344718489354278),(509,13577348635934797389872),(511,4464634531228745654297),(513,1026942225639629000),(514,5829855740962542395422),(525,12175328519691929477130),(527,188580270710872),(528,133605830910133),(530,113263389532298),(531,128656552321162),(534,122407096840658888262115334),(542,14362542169),(545,1058467422225785007),(547,8523220008206595080326),(563,133605830877365),(568,122407908650548009959440401),(571,1771099123350428139537),(573,85769423954013),(574,63173938059685388611739663),(582,12470512453668838203410),(584,118211795427475),(585,972895727415115923),(587,117661972979858),(588,133055135768722),(591,34155733486838173420216342),(599,8412683685340961161351),(602,1103514964042612886),(607,1094496219781619895),(622,500915750973232424705161973518060919259202),(639,129206173704365),(642,14564376781),(643,14564376728),(644,7626485626920758319577906935300162),(651,436899197472727065),(661,3431499767861029175324),(672,1058470169058599051),(673,194621209395299),(675,68613440138143526198296711),(676,16242229475),(677,16242262243),(678,8486344547653771288715),(683,127008962429102),(688,886463599420017561080559157320),(690,129206173802666),(693,127008761389254),(700,1523808),(703,15704965174),(704,2271889873848535090615370251567138),(705,13282196222757367775272),(708,128108541436054),(709,15638249640),(710,15638003880),(712,29319845736436971480891418),(714,843872),(716,1288072926217846801),(729,130307833036972),(736,1040455770481934478),(749,13872496542212319518776),(750,1058459725644292241),(751,1675403390463148084),(754,134706416484532),(755,124523824041332732282282032),(756,1099011909875818634),(760,968374534997622918),(763,1089957431218159640),(767,1837531327244222522),(778,14351864145614343323654),(779,8486466158039661658246),(780,14499438098204019736582),(781,103366643761179),(782,14647012050793696149510),(783,10552384389707555135502),(784,14315123789751604543522),(785,2312442300355490579888528234397714),(786,14942159955973048975366),(787,73450766883216111613165715),(788,15089733908562725388294),(789,15089887040847405711394),(790,3431504269261834280974),(791,3449143),(792,1441214007528095791),(793,235851754471504),(794,3547439),(795,1860017436120989718),(797,102816485294234),(798,3350793),(799,819754099772031030),(800,3481873),(801,1094478076094898346),(802,133605831155925),(803,14499591230488700059682),(805,3318037),(806,1094492919233421465),(807,12987471685631076999248),(809,3449113),(810,3514649),(811,3547417),(812,1734183115005848895502),(813,3416349),(814,1044962120431952007),(818,8670811988390866796691),(819,123616354638624696635285538),(820,14647165183078376472610),(821,14794739135668052885538),(822,3187043),(823,3187015),(824,932341891634380939),(825,1040445877024596103),(826,3186987),(829,3252579),(832,74055672636498179599646886),(833,3793251322183958780422254418452494),(835,3481903),(837,34155991687194967395319822),(838,3186995),(840,282270278373146871828672757766),(841,842270998598623371),(842,3252585),(843,2892087),(844,299601136580997818180438376462),(847,3547447),(848,6308998163283954548750),(849,7711175922554062979094),(850,80273610948675),(856,4169432579004432842800),(857,14647165200672710262850),(858,1040455771757142191),(859,3318087),(860,14942313105852063088706),(861,842260551895662712),(862,15052993570294320398402),(863,1035908187906162790),(865,8965991420966902775942),(866,1089951383434608754),(867,3187019),(868,262470491963684848499740205066),(869,1504311682318065678),(871,2951834876848101343246),(872,3514703),(874,932354531118497878),(876,80273610948720),(877,118211594469399),(878,85768417288256),(880,3514711),(882,455617246982524238070261473294),(883,3383643),(884,3416411),(886,1585329197751664719),(887,58639839069354975732777094),(889,792729752825897095),(892,1089957429137047568),(893,80273610948728),(895,1053922586415644778),(896,1058460275534192779),(899,1089954680358510679),(900,1540347076943732806),(905,15705358563),(907,297137347494716228791800496162),(908,1053958323832209555),(909,936862535436583047),(910,1094477526137757862),(911,3579082725447916797974),(912,16443400371),(914,69520134534379144305860742),(915,3579082724901046706193),(916,4316799350066922192914),(917,932345739992227975),(921,1819518578539003956),(923,1090000867430719627),(925,102816485359786),(926,122408203798455938494070850),(927,917563),(930,13577348635934461657136),(931,222109201236019),(932,1040450275608019079),(933,96768768655499),(934,11806425149669825175577),(935,1441218405574451217),(938,8633923006042299809964),(939,8966090515553747280019),(943,1035943925054292115),(944,113259362132049),(945,129206509478058),(953,47152571581492864467042329),(956,86321931173904),(957,1040450275608092807),(961,18438295717155610424459286),(963,58639839069354977142194310),(972,2398346971951317467174),(973,8633918497494601515146),(974,73449401725068867697614982),(978,972895730300870791),(980,968374535870169230),(987,1445717610041311280),(988,1035945575864393792),(993,128104850071694),(999,7932942225441410891910),(1005,8560329705972183711912),(1006,193528609906768),(1008,819735405792378934),(1010,837749804301860922),(1012,80273610948672),(1013,4169450593402942357552),(1014,1053956125748215946),(1016,927821796849270862),(1017,111228776300852954916200506),(1018,1094498968627724434),(1020,80273610948698),(1022,80273610948704),(1023,1917157),(1025,10551947485560401289245),(1027,133605831123122),(1029,1053956675907190982),(1031,2066283061724846432270),(1033,846779546229530781),(1034,7600878300365559554063),(1035,1040450275608486035),(1036,1089975025887764626),(1038,1058460275534569670),(1039,4169450602750334599185),(1040,767579348133044891700750114838),(1041,5313130711024602046502),(1043,4169432588351825379376),(1044,1058449279075868826),(1045,8966176092744169619654),(1046,827009236169709322316370542671),(1047,767592344306962147308412084274),(1049,7158124924002987294769),(1053,1094503917571219669),(1055,96768768655375),(1061,128655344189494),(1069,963872582959571002),(1075,1917114),(1077,8929070894726830407771),(1095,1292595221972615247),(1099,36574175471422335386771481),(1100,1094493471136465043),(1102,1022417731398590602),(1117,15705161806),(1122,11437733493362508881970),(1123,117581244339748101828427814),(1124,1950120765420929071),(1139,2398346975798534291481),(1141,96721223748140282277273656),(1146,1035926881885814886),(1165,8523422700980246069390),(1166,95665095319569),(1167,8486466158036507517062),(1168,1441251946517766192),(1169,12322934001327489499206),(1170,103366643826715),(1171,133605830647955),(1172,1026942225639678146),(1173,11437526296992653131814),(1174,118211527385238),(1175,113813011112078),(1176,3023207),(1177,116009685147786),(1178,1042418959786412277015595376678),(1179,3383655),(1180,36574175493949131160223792),(1181,11142049619144025038865),(1182,932356186829086859),(1183,529884280459909142792360173615),(1184,36574175471427285001297968),(1185,3383583),(1186,2629919),(1187,176473696845846),(1188,15839617219),(1189,62871780463815627174445190),(1190,1364715488643178534),(1191,68915671629080378624622727),(1192,1771099123350428139534),(1193,126451421356128),(1194,126454038577241),(1195,69518842983037269615321177),(1196,2629935),(1197,2398346971950243594262),(1198,972895730972352647),(1199,10201464921),(1200,6420237140058287759494),(1201,103366643605651),(1202,68915671633582329186009230),(1203,1288059732078305294),(1204,3547457),(1205,238056146214968),(1206,197366699720752),(1207,157784281120816),(1208,3449209),(1209,16242098262),(1210,1445722008624889912),(1211,29319808829440772280672285),(1212,1585329197751697487),(1213,1445681871819423758),(1214,837722313356206107),(1215,1771099121151404851214),(1216,1058460275534078091),(1217,1094503917638443206),(1218,176473696813070),(1219,2398346971950243561486),(1220,8412692696941886718105),(1221,3383599),(1222,601708380297284471357550477462),(1223,12322780866295170981919),(1224,1089989321216409735),(1225,932332544376094859),(1226,13577312604388730871887),(1227,207264452149336),(1228,36574175471427284195803161),(1229,4464634536726706651192),(1230,3579064711049407315982),(1231,581900735058207613704614723754),(1232,8486322025257252274310),(1233,34155733468823774910734358),(1234,65588690335122857543532591),(1235,3514721),(1236,34155733486838174628413488),(1237,102264380407942),(1238,1523832),(1239,1040428282691272873),(1240,255041945181199821217651351566),(1241,12483543070),(1242,4464580488031405129753),(1243,36574286196931022469922886),(1244,1523824),(1245,1026940026280878283),(1246,3481935),(1247,15436562534),(1248,1035907085978312785),(1249,3247018808625449869326),(1250,33853022344527157685223464),(1251,24181431311148993462222862),(1252,3579082724898160984081),(1253,3481959),(1254,1044962122311000233),(1255,100617260703894),(1256,707150362641645626),(1257,1040449725382910154),(1258,3579064711049407315990),(1259,1288077325875011598),(1260,3579082729848245289008),(1261,716150961873731630),(1262,837701418608730139),(1263,5866722219609308217422),(1264,1693488165703065656),(1265,3383607),(1266,3547423),(1267,8412670175645416308881),(1268,238046348001294),(1269,14462706746241732370438),(1270,269902968788123804504984715298),(1271,36574286156372784414244886),(1272,4464634531777360658488),(1273,6973639411135840378894),(1274,26296534905579585715617823),(1275,2398324453952576495638),(1276,1292563332980850710),(1277,23878351220449002249248790),(1278,3449175),(1279,2810143),(1280,3247018808625449877526),(1281,3383639),(1282,3088727),(1283,10588822942266880737311),(1284,1035929630799093894),(1285,26599578134329822517215302),(1286,8486322008206566809616),(1287,1040432131183337622),(1288,117659958714422),(1289,3579064714901121007638),(1290,3514655),(1291,12214599737),(1292,14315123807345938333762),(1293,133606032556210),(1294,16309330098),(1295,103366643826827),(1296,1589797059895279630),(1297,716152614697943104),(1298,7932924192900087103622),(1299,842260551895662682),(1300,8670811988390934077609),(1301,788217356300238987),(1302,842269348257251467),(1303,14430003350),(1304,1062978718233223343),(1305,932341340804694166),(1306,1094504467595583658),(1307,3383631),(1308,34155733468823776722804767),(1309,968388282987126926),(1310,2744607),(1311,1035945575462789254),(1312,936862535235526815),(1313,1914091971287842864),(1314,1044962120432017583),(1315,1040432130981970062),(1316,8486340029205837258813),(1317,842269348726947979),(1318,15503745190),(1319,13208413754460270542886),(1320,2398328957551734079502),(1321,194068164837424),(1322,36574175471427284128694297),(1323,842274297670213779),(1324,977394931881607310),(1325,3481969),(1326,8634008583232654786698),(1327,15680241428789941633041),(1328,1053960524197863574),(1329,4464580488581832212536),(1330,1040445877024571527),(1331,1035877396009836583),(1332,1035927975893524519),(1333,968387732895285383),(1334,113808983597127),(1335,102816753819802),(1336,16624574905800796888285198),(1337,2028448957264014187361744988487686),(1338,2028404384168011861222355525255174),(1339,122406174417886809864421391),(1340,6899798441129872670736),(1341,13872496542762679066649),(1342,56523849801464234482458638),(1343,2398346971951317467150),(1344,936862532081139847),(1345,175934544551992),(1346,83567246254135),(1347,7932942212247137140871),(1348,13872496542762075086873),(1349,13208332681418425950255),(1350,113647550331341190040584248),(1351,129207784136843),(1352,1099011912090706067),(1353,129207784038539),(1354,36572404372303933834919974),(1355,11806461178466844139537),(1356,111225640025575111036100625),(1357,13872496541113814548536),(1358,896313094615187591),(1359,1058448728581857422),(1360,202864257859632),(1361,711635265403674654),(1362,13086695479),(1363,1058442130840871051),(1364,11843201539279130345497),(1365,2398346976349900914710),(1366,103915594293390),(1367,96218677321870),(1368,95667175825457),(1369,9664077871),(1370,3023191),(1372,972895730905194646),(1373,3449191),(1374,1040449725315760270),(1375,118211594215559),(1377,8412710711340798976150),(1378,99517681959056),(1379,968389382498336903),(1380,12416557208),(1381,68916926151810173283926151),(1382,13872496542762007986201),(1383,100616656593031),(1384,7637740263871517638790),(1385,842270998598467723),(1386,8486326530506415587462),(1387,8929070911221921120426),(1388,13960339651),(1389,1094477526070509718),(1390,100617260679225),(1391,100617259786279),(1392,1094477526070542490),(1393,40380067310218777016409962208822534241),(1394,1585320401323089945),(1395,170978420654128),(1396,2398328961401300058134),(1397,6715263390866586460175),(1399,1053937981860438159),(1400,3247018815222519644182),(1401,102265252945936),(1402,1288077324264357913),(1403,1094498968359362743),(1404,1099011915513651410),(1405,2066283061724846407694),(1406,36574175471422335386845231),(1407,3579064714900986707990),(1408,15938405764483546472462),(1409,134702725243050),(1410,3579064710499651502097),(1411,1040449725517127830),(1412,1094490172064940138),(1413,62871780463815627778539664),(1414,114363102093451),(1415,36574175471427284195876889),(1416,129207784562893),(1417,8670987641422597144714),(1418,1099011914909311159),(1419,1040450275608510671),(1420,14497276099),(1421,7158160946752088260742),(1422,1585333595798167632),(1423,3209985700644520189978),(1424,2066283061724846440470),(1425,111225640025577860218232911),(1426,3247018808627060531226),(1427,134156727500883),(1428,4169401058206027432006),(1429,8966176068551893532811),(1430,1585333595798102089),(1431,111225344855148633803726895),(1432,73450914385104509913620614),(1433,73146911988722182323912850),(1434,31133418919791602235465750),(1435,106397794988027802357981198),(1436,73450656103665879947215002),(1437,4169319985712931749905),(1438,842273746773524627),(1439,71032767661031459896041606),(1440,12322861933837510909966),(1441,11437373169657520209951),(1442,26296534923594534450774047),(1443,932356186828955787),(1444,118761685926023),(1445,114363102478471),(1446,1058460275534053515),(1447,4169256925423617753102),(1448,7932973744041330139274),(1449,569521333742904006832356163752),(1450,1585329197751697425),(1451,1094477525197996179),(1452,8966176069101918019757),(1453,4169450606599229603919),(1454,1288077325875011610),(1455,289712427268365160154757873716),(1456,13208413754460270772294),(1457,1040455771153162409),(1458,1288059732078313497),(1459,3247018815222519644185),(1460,1040449725516734599),(1461,972895730904776839),(1462,1094478076094898330),(1463,52896666536813259746492494),(1464,2914801762269296582678),(1465,118211594018951),(1466,7158129430352400441490),(1467,166582521888848),(1468,176478126538832),(1469,827042477460455760500823244872),(1470,7896026205551489114135),(1471,972895731106177177),(1472,1026942224498704541),(1473,69823436044572409723961478),(1474,1094504467595583690),(1475,8670987641421523443850),(1476,1094478076094660755),(1477,133605831139541),(1478,2150183023526277184971203076702218),(1479,972895730301067417),(1480,133605830860978),(1481,299610809352784943350660063249),(1482,36573585126071831024336951),(1483,6862657220364640665656),(1484,7627032798534148582955071864234054),(1485,134706416484531),(1486,12618099930801560543254),(1487,1292559484488859662),(1488,73450914551752541345202310),(1489,127008761258150),(1491,71032804635587153480974530),(1492,8670987639222433071242),(1493,8744783628215627874498),(1494,12483739702),(1495,4169432579004432842769),(1496,1058470171206344843),(1497,8523269561548874842287),(1498,71032915271017248799187138),(1499,14832705692),(1500,2373324208112046637570627813646370),(1501,103366643761299),(1502,968374537145409671),(1504,1044962121035997319),(1505,133055471313042),(1506,1040449725315375251),(1508,1288079523287638030),(1509,1058449279075696779),(1510,463044587274578749402435633206),(1511,8412692696942356586638),(1512,968388282986668167),(1513,1094503917570941109),(1514,113652751966364216383176756),(1515,8966158069546815512711),(1516,7969961822627082592394),(1517,571996609764109550677930729494),(1518,599227965676834873488390185106),(1519,7932816107058786025568),(1520,873796744135131270),(1521,8966135548799832473746),(1522,8634008580482332352650),(1523,8412683685342639022215),(1524,8486470663288824971407),(1525,8486470663288824971398),(1526,1288072927291629590),(1527,16616688737389691836617105506075492358),(1528,119311240331449),(1529,1040432681274695830),(1530,7158124910807975280774),(1531,968361341193633882),(1532,8523413684433464967302),(1533,8523413682232025497734),(1534,52780920610863),(1535,968361341193633816),(1536,1040455773166624934),(1537,69823878766432928203858114),(1538,69823804979453883109982342),(1539,837748699420827695),(1540,11031603344631304355874),(1541,15975389310327646928934),(1542,130307833036971),(1543,69823140860631284177846410),(1544,842260551895662704),(1545,1445686270402904102),(1546,127008760782983),(1547,1040450275608436886),(1548,69520134529876093897367686),(1549,1040455769877831815),(1550,963870386017198219),(1551,7158165463547197513866),(1552,1035927976296177703),(1553,2398328957001978265617),(1554,1360178899908419626),(1555,716156463526002778),(1556,1040445877024710791),(1557,103916131229862),(1558,918845935957803149),(1559,837768498281513018),(1560,15680196381248863199246),(1561,1441218405574606903),(1562,12617969311018801094687),(1563,34155954726156673856249878),(1564,3209985700644520189966),(1565,12322934001327489499150),(1566,927828388952268815),(1567,1089970077414260850),(1568,114912791191690),(1569,846779545692659851),(1572,101167351849095),(1573,98967590600768),(1574,6899893027719043416128),(1575,824256600088977543),(1576,842260551761551502),(1577,7158151948349799022735),(1578,4464634536726975152184),(1579,842260551895662656),(1580,12416606375),(1581,69823103782471361639809159),(1582,8523413693231168536710),(1583,1094503917571063974),(1584,6862837375893064073265),(1585,1094503917638443174),(1586,102816753819818),(1587,101716571013289),(1589,8929066404873380405418),(1590,121510397894802),(1591,9003105604190109843602),(1592,129207784399021),(1593,129207784300717),(1594,842269349196808334),(1595,833262149740863630),(1596,1002758937318736161087940681743),(1597,716157561896435770),(1598,532370741000900062143799582873),(1599,83569394008153),(1600,102265051127866),(1601,29319845686895725909254158),(1602,73450730012249808406995078),(1603,788217356300238983),(1604,968370137823658119),(1605,7158129430351393734795),(1606,846779545692659855),(1607,127008760987814),(1608,65289927304997658451706002),(1609,1040445325188653191),(1610,792729753027223687),(1611,788223404620783751),(1612,1099011912292032595),(1613,96768768532615),(1614,129758144512139),(1615,111225640025577860217970735),(1616,134705611301043),(1617,16241639454),(1618,15704768542),(1619,1094503917571219657),(1620,1094498966211584147),(1621,58639691477383589835980938),(1622,927820695659610193),(1623,932341339932188702),(1624,932341891634348167),(1625,1771099121151404851217),(1626,1089997561312190569),(1627,4624869764775942602002249773301894),(1628,98967590600824),(1629,8671005660219421343883),(1630,7342241038884607229974),(1631,711654513434615946),(1632,968375087236792473),(1633,124806650757288),(1634,8412557571359201657000),(1635,1026919682631073959),(1636,8412526040113757872262),(1637,7490224873471770607772),(1638,13872496542763753201720),(1639,8670843516337842946223),(1640,8670811983992216232071),(1641,188022327369750),(1642,129758144053323),(1643,842270998262898835),(1644,129205167022126),(1645,1094477526137757831),(1646,68915671629080378624761991),(1647,8634121186418619629703),(1648,36574286196927723263688721),(1650,846779546565165203),(1651,3055923),(1652,116561924391024),(1653,7158129427602614665262),(1654,968376736571383955),(1655,69823878640316744065187990),(1656,8375664084311025746090),(1657,102816485359770),(1658,19647258430254539801411598),(1659,1053941280395296874),(1660,846779546028318867),(1661,1026919682631098536),(1662,927840490828922958),(1663,8486430115490425069607),(1664,963870386016215063),(1665,133603750527158),(1666,103916399558752),(1667,8486186877128538316823),(1668,4665414770292676692496626244517935),(1669,1035927977906790439),(1670,11437373169657520111647),(1671,1441187618846277677),(1672,101716705263788),(1673,4169432579004432842799),(1674,1099011913835569335),(1676,1917024),(1677,972895730904850567),(1678,34154552728568326877552662),(1679,1441187618577784849),(1680,3427974836415235819003942357270562),(1681,792729753027199111),(1682,932341341543014539),(1683,100065759199289),(1684,932341341542989959),(1685,53332354474071),(1686,3210026235790281293849),(1687,842269349196734606),(1688,118761685377159),(1689,1040432681274515591),(1690,14362820694),(1691,34155364430346315352104985),(1692,27202970889757340920266758),(1693,73449401725068868234485894),(1694,824254950418817166),(1695,1982698),(1696,1982528),(1697,601707774764319385980985639051),(1698,571996609764109550677863374870),(1699,7158160953350030549130),(1700,129206375235754),(1702,289712426013869455805281026054),(1703,15704752156),(1704,128654941454504),(1706,16241262699),(1707,1982576),(1708,16242032718),(1709,1022419930287661190),(1711,1916992),(1712,113256207958097),(1713,2914878330610391531537),(1714,16241524752),(1715,819734301381173264),(1716,11806735941475494232111),(1717,1292595222710714416),(1718,15704416368),(1719,8412683683695116361863),(1720,1916987),(1721,237501021880400),(1723,4169432588352093806640),(1725,1288116359141736462),(1726,2066283055127776673814),(1727,711654513434574991),(1728,85769423413275),(1729,1044962121572802695),(1730,34155733486838174628380719),(1731,247606446115904219445924741148),(1732,1292663392767180848),(1733,1917040),(1734,68915671611059932532818076),(1735,123314123386407213708361757),(1736,1916995),(1738,16617317571321613030285861654378921990),(1739,12483428368),(1740,4316911943906366947368),(1741,1523776),(1742,100616455241785),(1743,792372905794208187097280798734),(1744,963870381855465495),(1745,15571148995),(1746,8523328107792261324935),(1747,86871888846983),(1748,601709892007988348847776088220),(1749,1040455773166362759),(1750,6863008500583537827867),(1752,5571209477224633982990),(1753,8634098644228005576842),(1754,113643491624268673533354039),(1755,13208332681419566997542),(1756,927841584031473721),(1757,6715425585332478287929),(1758,98967590600816),(1760,93698687838172068329078806),(1761,7158178969948368552070),(1762,128658296324187),(1763,3579078221848289452046),(1764,983147),(1765,1917048),(1766,15705358438),(1767,8966144558197707735208),(1768,7600896314764337471503),(1770,6936818042712249041042),(1771,12483493912),(1772,1982650),(1774,16241590296),(1775,98967590600794),(1777,15704719384),(1778,12987435631543679942720),(1779,15704998000),(1780,1035889492785487943),(1781,927825092632322126),(1782,1585352838258368600),(1783,837753100084912186),(1784,12987435652987310841948),(1785,3793251326415531231001928995749919),(1786,1035927977369919527),(1787,1094503917571096749),(1788,1585380328733417564),(1789,927820694115704847),(1790,11142761241214684880934),(1791,436896996905967641),(1792,8965959893569615552647),(1793,13825949774),(1794,119310770569368),(1796,1040450275608486038),(1797,1058470170803527819),(1798,2398324453952576544793),(1799,968390482211307670),(1800,69823878775441777262977166),(1801,2629913),(1802,4706083593994918287299230551261320),(1803,1035937327380496551),(1804,1040455771018895529),(1805,71032029768737871476441222),(1806,891791900586811473),(1808,69822624248208381566926986),(1809,927820696128970767),(1810,702640713217318928),(1811,1067478468093370536),(1812,134156727894211),(1813,188030850195478),(1814,8634040080387332194393),(1815,7158178974346951868550),(1816,1040455771018821678),(1817,1040432681274704047),(1818,1040432681274703918),(1819,14362214489),(1820,117660227149882),(1821,65977207988253),(1822,13208765039629923311714),(1823,1058442681200550027),(1824,1094492919233183891),(1825,569498362639491122309402132527),(1826,73450729886136376067539078),(1827,69521167570066619963170950),(1837,84122370834460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bca0e4c3751b61 0x158c3f980db0412 0x24dc52d82b30576 0x15d437886f71aee) (w 0x6c29f886512f2 0x2c442f8da910d2 0x21640da80a10a3a 0x2c6040886d10a6)) (q (w 0x21a41a28575172d 0x3e46b784e90efe 0x217c571801b10ca 0x1474058852f1702) (w 0x214c43181b50142 0x2d6a040c08110da 0x251431840b18ae6 0x26345f8832a81f3))) (q (q (w 0x261a140c2e502aa 0x61415d80a306ea 0x17c443c88ed0f96 0x263408f81570036) (w 0x36c720850b02ba 0xe145ac415d8502 0xd240068e448503 0x5740a4864d1982)) (q (w 0x36a429883b90886 0x12fc172851d176e 0x28404081b50502 0xe1c0d88b6c82bb) (w 0x206050808102ba 0xe8c2fc85a11141 0x224c2e7860d074e 0x20604083a7074a)))) (q (q (q (w 0xcc45de814f03cd 0x7a401b82b08143 0x38a20aec2e3064a 0x2df43dd41b5874e) (w 0x342441a43b99a02 0x11161068a7087cb 0x8c2231c9ff09ad 0x24c0e044b98072)) (q (w 0x14d60e887b2897f 0x36a29ec51f0781 0xe4419982b31766 0x1ac22bdc3930c62) (w 0x28a42a545858666 0x2b24662824916c6 0x152e1128bf30662 0x16ea2c3c0a908b9))) (q (q (w 0x1bc43918539086a 0x55c5b545ab88de 0x1836051844e8be3 0x702326ca3d1875) (w 0xdfc10846f3973e 0x1c4611c829c8e17 0x12ae25580e714e5 0x1fce09a8e1302d5)) (q (w 0x194014823917dd 0x6fc150829f01d6 0xbe44f286350382 0xa40328628931b) (w 0x6fc150829f01d6 0x28c4a1898b17da 0x2c3af8bea81d7 0x1c5e12087168ebf))))) (q (q (q (q (w 0xe4a108c7110421 0x1c464b48395131a 0x26364b486351b3d 0x1a424ffc5731b69) (w 0x6641e24a718316 0x2ade0088c8a878b 0x2b3c4a78347187d 0x6f45ae811f109e)) (q (w 0x19cc65a4ac19202 0x11cc23788bf0a12 0x14ec3b7846108d2 0x250c4b886f102d2) (w 0x2b8e48c88a70cc2 0x2b062638ac10a0d 0x22fc1f08cb516b5 0x2b0446884af09ce))) (q (q (w 0x6fc0de808d023e 0x5e40c986c515c6 0x2b0647784e91202 0x268c051811f01ed) (w 0x116c28388bf08d2 0x99c2ce81d51062 0xdbc04480dd01b2 0xedc2748ac1036e)) (q (w 0x16a448a84bd0936 0x23bc69f86130b5e 0x12c425d8dd9070e 0x6dc0e8808881b3) (w 0x3643eb81910113 0x34fc1c386130b5e 0xedc25e84bb1bb2 0x16a440f891481b3)))) (q (q (q (w 0x3de5cd861281bb 0x1dbc41882b901ba 0xdbc47781d104ce 0xe1c442819106da) (w 0x37606c8d3f09d2 0x37620dbc46916f1 0x167407b40dd81ba 0x146a258c36d06de)) (q (w 0x2b8c37484850a3e 0x64c0df86c50cbe 0x245404684b102f2 0x238469f842508ba) (w 0xe1c4dd841309d2 0x100406e87d71bb2 0x22a448080d90776 0x121647788d10a0a))) (q (q (w 0x2b1a25dc3871bb1 0x64c3628499006e 0x34fc21284b108ba 0x22a41dd84011bb2) (w 0x12ec06c89011376 0xcec67044b1890a 0x33040ea884f0ede 0x3dc2ec85e5061e)) (q (w 0xec421d850b0c26 0x246448a84bb0962 0x36427488ef110a 0x3dc1b64485890a) (w 0x2cbc47744b18b5a 0x22fc05187110e5a 0xdb407b85a908b2 0x101c40688a711fe)))))) (q (q (q (q (q (w 0x221415d83bb0802 0x12c448a88291062 0xe4a258c8a91202 0x1a9c15083951b0e) (w 0x254433189430d0e 0x12ee15d80a3037e 0x36c5c3865d0a91 0x24545a588bf0976)) (q (w 0xeec2038401081a 0x203447f88a91202 0x34fc258817906a6 0xf845a884e68803) (w 0x16842a485050a16 0x10041d885ad0b4a 0x64c24c86c51152 0x1f5c1c38d3f0962))) (q (q (w 0x364242819f01ba 0x2f2a06ccdd9110a 0x34fc6ec8195070e 0x1e5206cc0d901bb) (w 0x2382200c4fd03a6 0x1abc4d385370a46 0x1ecc3ca8345026a 0x2d7a206c1d103a6)) (q (w 0x15f4254830108de 0x17bc2f6853b0a6e 0x1aac3578971134e 0xc061a281350fe6) (w 0x100448c840d1061 0x12ec3eb440d9232 0x203447f819f0322 0x23ba242c35302f2)))) (q (q (q (w 0x1464470449988d2 0x24442d2825512a2 0x12c62d484130b26 0x165c28c835f0bfd) (w 0x2794075829f037e 0x16ec39687230c6a 0x113440688a70962 0x2cbc1ba810c81d7)) (q (w 0x1bdc4b48a5b0726 0x11a415d853b0dfa 0x177c67382d8821b 0x14162d48cd48963) (w 0x1dba275c4eb11a1 0x14dc0b485230a6a 0x213c3a686af134e 0xaec6ec8a7d05c6))) (q (q (w 0x23444288e1122a 0x141e468814d039a 0xaec0848a7d1bb1 0x141c274891509c6) (w 0x23440a681cd011a 0xaec48a4507910a 0x234427789188a6b 0x164e27488a9176a)) (q (w 0x13a42778bb511a1 0x34cc3ca45979152 0x24ea2f2c333068a 0x1c1c26a45ff857a) (w 0x1bbc46881d50772 0x22a41de83d3079e 0xaec44246e98372 0x1ba422e808d053e))))) (q (q (q (q (w 0x11fc3788a03070e 0x1bf431a85ff0ede 0x1ba612a82671062 0x6fc362808d0e35) (w 0x11fc37481790326 0x18d44f285ff0ede 0x99c41882550dfa 0x1174057876e88ff)) (q (w 0x11fc29c846108f2 0x1ba61e9826b11de 0x83432c81250bed 0x164e41885931216) (w 0x18541e784eb1431 0x23404b809d08ba 0x38c427876f0b26 0x1bbc230847908de))) (q (q (w 0x1ba429b853903ce 0x23fc0d8891508fe 0x95428e880d114e 0x24045c083e911de) (w 0x20c413583871152 0x57419743e984ce 0x11fe13382170652 0x240461f8cc50e75)) (q (w 0x3454187896489d7 0x134a2fbccdb0b27 0x2ec0f446e99406 0xb8c66b471b9a52) (w 0x24ee52e845e9063 0x2d824ddc53b10f1 0x2abc0094a5d9396 0x3262560c26518ea)))) (q (q (q (w 0x2bb62698ac78bb2 0x193a5adc46b1905 0x8942b84b7d8de2 0x336c5ee832e972f) (w 0x1fa25cdc153032e 0xcaa5cfc153029a 0x2fb406d4ba5868e 0x2ed621c84249767)) (q (w 0x2efe009800d196d 0x20da5e3cc6515ad 0x349a5e5c7810252 0x5e457842fb85f6) (w 0x66412f4af18906 0x2fbe682857897bb 0x2fc604b81890379 0x134a622cdb910e5))) (q (q (w 0xdaa623c4f5024e 0x16a45184c69870e 0x25be4b781be9907 0x17bc1ca85b50a75) (w 0x250c4b886a70de2 0x130408d4c8b8cc2 0x7f410082ca8237 0x23ac04689848597)) (q (w 0x2eea260c25b1a5e 0x28c0b3498584c2 0x15ba64cc2bb026a 0xac4125808d0d96) (w 0x125a365c21b135e 0x12e41554cb7820e 0x99c47544b9855a 0x335e1138d2899ab))))))) (q (q (q (q (q (q (w 0xb42670c9a716a9 0x8fc2c04ce399a2 0x8ec1708c6e8b03 0x704097810e8477) (w 0x18f46c74c6f837e 0x12ce2598cb699cf 0x32de4288a9b1091 0x133c25085c30bbd)) (q (w 0x17d45e644a18e6a 0x121c01145c38bf2 0x280c07784cf0752 0x1bc42fe85fb146e) (w 0x6a011c3c30a76 0xea65f9832f0446 0x8945dd854d0db1 0x121e11188a50f0e))) (q (q (w 0x121e24382671b15 0x121c1c183851b79 0x65436c4487842e 0x121c197454d8326) (w 0x319c1488dbc979b 0x121c5f9c30d0556 0x1e1a680cbcd04ca 0x2445282b100da)) (q (w 0x1e1e24382651a02 0x1a9c4a1861b0b31 0xaac5f982b3072a 0x1f5406088bd0666) (w 0x2594056876d017a 0x23f45e682db090e 0x220c3c382e30db2 0x186c1338d6c8c37)))) (q (q (q (w 0xcc42438adb122a 0xd246de4487890e 0x3044569461b868e 0x121c0a581510db2) (w 0x31dc03683728f0f 0x28a46c54ad384ca 0x56a5e6cdbd0492 0x121c01b82ef0296)) (q (w 0x99403683688297 0x229401b814b03f2 0xc3424383210646 0xbbe1328c648297) (w 0x17dc1b4c48316cd 0x29bc0ad891502f2 0x233c3ea84f50be6 0xbbc63280a11a8e))) (q (q (w 0xc340a581a9121e 0x23f44528917179a 0x1e4c24383210646 0x251c1c8414b8c36) (w 0x96c5f9836a82b7 0x121c19183210296 0xacc4ad88828297 0x1f541ba88a516ea)) (q (w 0x47c3c3837302f2 0x1f52177c4871062 0xacc05b8883130e 0xac4155815d011a) (w 0x22941ba82ef064a 0x572177c487023e 0x57619282b100da 0x2294177836b06de))))) (q (q (q (q (w 0x1c4c57b42ef890e 0x99c38e82251266 0x52c6aa832584ca 0xbbc133890f090e) (w 0x53c0ab86d88297 0x21b419d885285df 0x17ce0998836890f 0x17de46f818d10d1)) (q (w 0x221448c833b0269 0x9ac5994787909e 0xaec14e4885878a 0x256e2038480921f) (w 0x165c4858cb50ac1 0x19b427789110a86 0x229c27b8a190cde 0x22fc23783f311fe))) (q (q (w 0x1586230891908d2 0x135426b849d0919 0x14dc2308596891b 0x101c070449d8a72) (w 0x1c1a02bc3bb00ae 0x9a42d3440783aa 0xd6453f45978846 0x35c1c9466d92a2)) (q (w 0x19b41ab835f117f 0x35ac0df435f8146 0xd7a336c09108f2 0xfb46c7435f8576) (w 0x11a429c853b089e 0x296c15d85bc9223 0x2540e88d649667 0x2cbc3968635053e)))) (q (q (q (w 0x95441480db0576 0x16a40c8838706de 0x37646a08d3f1aae 0x207c0e78c7e979b) (w 0x2ac42d4876511be 0xe1c69f88291a82 0x346c3624bf38322 0x1e5438388d10a0e)) (q (w 0x245440f81cf09d2 0x2ac45f985f50ede 0x20a406d8d5903a2 0xe1c6a085a91a7e) (w 0x141e5e68dd90322 0x184c1db84c30111 0x21ac449408981ee 0x25ca383c00f0032))) (q (q (w 0x17417d89211552 0x258c08482e31c1e 0xf4c70e486b85a6 0xa7c6f88539011a) (w 0x1abc5c0898b134e 0xbb449082050d4e 0x1bf46fc43d38a3a 0x73404680bf131a)) (q (w 0x21ac0f383d31a8e 0x73c6a08ddd1562 0x1474296870703a2 0x20a413080db0112) (w 0xdb412a85071a7e 0x37641c3819106de 0x30fc2fa8dde8113 0x146412a89c687a7)))))) (q (q (q (q (q (w 0x28c24284bb06de 0x264448a8d5908d2 0xd4c0cf851711a2 0x14d447f880d070e) (w 0x1bf2242c11f0bea 0x28c15d89790e22 0x6fc28c8c3a8a0f 0x1bf437889e5146e)) (q (w 0x28c2fa891512f2 0x494528452d9ab2 0x104c64147078672 0x225a4b9c5bb10d7) (w 0x1b4c07549c789ea 0x229c40680a30e22 0x90c0d440eb91fe 0x168a554c267055a))) (q (q (w 0x26bc5e6c5490c12 0x333c1c383851b1a 0x34fc13388a91202 0x2b5a5f9c1b91bb2) (w 0x1ecc1c380dd08fe 0x24543b784791b8e 0x22a461f8c670592 0x34fc13388ef11c2)) (q (w 0x3042124c119bb2 0x1cdc0f48a47076e 0xdbc1b5854901ee 0x31ac67c829309fe) (w 0x2fcc608838518e6 0x376469f82671152 0xacc19d896e97e7 0x333c48c884f02f2)))) (q (q (q (w 0x8041c184eb06de 0x99c4548bf303fa 0x2a525f9cdd91a7e 0x213c1698a958676) (w 0xe0c275836b1232 0xab41598aa90402 0x2340d4820904ce 0x30466ec8d3f17e6)) (q (w 0x2efc639811118d5 0x2fcc0468aa91822 0x34fc13388a91202 0x2f452341119bb2) (w 0x33e42a48bdd088e 0x7ec1c28c7318d6 0x26a2223c2671202 0x1ecc48a82b30a46))) (q (q (w 0x15241ba8387135e 0x7d46ac8b871776 0x2aa405b80bd0186 0x99c47788e11152) (w 0xf4a4d4cdd91a7e 0x111e69f8dd9088e 0x33441138cb51271 0xb442d4833b0802)) (q (w 0x213c0cc86c50566 0x333c48a86131232 0x2c0c275836f1776 0x26a422382010706) (w 0x376413381110fae 0x44647788a91a7e 0x148c3b78ce10d5d 0xcec3d9840d026a))))) (q (q (q (q (w 0x13ac1b7884f0322 0x44406d88ef11c2 0x24541c1820103fa 0x1c2a200cdd91232) (w 0xe4c54b874f1532 0x1bf437b896914b6 0x2243d9852316aa 0x1dbc23c85e71316)) (q (w 0x2263eb88ff101a 0x100412a826b081a 0x376417889151232 0x14d447788e11a7e) (w 0xbc63eb811101b6 0x1006088840d11dd 0x269c2dd853d0a71 0x1ab4357857d14b6))) (q (q (w 0x7c41a081350d62 0x10043b7808908f2 0x2384453858f1232 0x44406d853511de) (w 0x376413582550fae 0x32d2044c9151a7e 0x111e45485bd1c42 0x100623c84010edd)) (q (w 0xdbc5dd8199088e 0xe541ba833315ae 0x1bdc4b48a5b0726 0x36c29a88ef0dfa) (w 0x2246ec87d70222 0x23ba178c2f1122a 0x100648a87d70802 0x111e1c3819106dd)))) (q (q (q (w 0x148c17884010a71 0x1f5c04484470f66 0x22647788e11bb2 0xbc62d485bb1229) (w 0x34fc6ec8ccb0b4a 0x25a452d839306ea 0x14d429c86fd0dee 0x36c291819f0372)) (q (w 0x23bc04488e10222 0x129c0728a728803 0x6ac04b809d0866 0x196c5e481bd035a) (w 0x1a9c35483f31286 0x604291839313b2 0x369c58686c481cb 0x3941ba836f1776))) (q (q (w 0x148c296840108c2 0x229c4068dd9033e 0x36c29a88e111fe 0x23bc04481b90222) (w 0x11741ee88d081cb 0x6f428d808d0996 0x104c4a186e7037e 0x101c46841ab9696)) (q (w 0x24422e876f07ba 0x8e415041ad811a 0x9dc33183810d0e 0xbe40d68951037e) (w 0xd4c0d586a7072a 0x14d447f880d1bb2 0x23bc470852d0f66 0x24424286f88357)))))))) (q (q (q (q (q (q (q (w 0x279438881ad837a 0x1b140d585370dfa 0x20341b78bbb02f2 0xe1c29a88ff114e) (w 0x37447788e11bb2 0x44406d84610f66 0x356a0d5c0e50112 0xdbc48c8ad70bca)) (q (w 0x184c2d18b030a92 0x25a452d839505e2 0x6ac29c86fd0dee 0x44406d85351a7e) (w 0x3943d9838711de 0x6b40df41ab9bb2 0x246436285e71286 0x238406e8bbb122a))) (q (q (w 0x22408880db0a6a 0x3943d9838711de 0x25c30a41ad9bb2 0x23440df81bd025a) (w 0x744ae8ae31432 0x126436284731ab2 0x37406c8bbb122a 0x147c0d684610a66)) (q (w 0x229c40685130a42 0x44406d88e111fe 0x1ecc1c388ef0112 0x245206ccdd901ca) (w 0x269c29c80dd8ac2 0x276435386af126e 0x163c06c81ab0726 0x44406d85351a7e)))) (q (q (q (w 0x26dc48540d991de 0x184c0f385d90ce6 0x150c2ce83bd01c6 0xe1c22d845d0c52) (w 0x23404b809d0e06 0x254435c86bd0f66 0x163c289851f0a46 0x22a447f88a7101a)) (q (w 0x44406d853511c2 0x36413582550112 0x11bc2308d3f1bb2 0x356423c876f08e6) (w 0x2464477891508d2 0xca45678be081cb 0xd141048795065e 0xe543c3829d0666))) (q (q (w 0x246445489690c6a 0x37407285368357 0x34fc2c786fd0e1e 0x331456f40dd91de) (w 0x6ac1ca8787053a 0x240406e89690c6a 0x95408880db0a6a 0x376406c826104d6)) (q (w 0x2b7206ec9151a7e 0x6ac1ca8787198a 0x2e0a072c90112d2 0x32d4468856f07be) (w 0x16f427484ef0ae6 0x39437e872d0a76 0x179c4c5829d0412 0x22a407589191ab2))))) (q (q (q (q (w 0x22408880db0a6a 0x984135825511de 0x245469f8dd901b2 0x1522044cd4101ba) (w 0x184461f85a3135e 0x99c6678383070a 0x14d46a040d99152 0x376415980d901b6)) (q (w 0x18a206ec0891a7e 0x12c35e81e701c6 0xeec070849b03ae 0x27422d8119185a) (w 0x6044a8808d012e 0x328c1f487b3176e 0x11a43b78d59081a 0x1184237847908e6))) (q (q (w 0x240447f88a7101a 0x37447788e11152 0x95404480d901b6 0x34fc6ec826104d6) (w 0x3094072404b922a 0x14e42f386fd1316 0x147447789150096 0x22406c80db01ba)) (q (w 0x3764130826b04aa 0x12e6a089191a7e 0x24dc4d385610a6d 0x1e1a071c6a70d5e) (w 0x1bf44b483950bca 0x1b142a48bb5093a 0x16942d1891900ea 0x181c1b78bbb122a)))) (q (q (q (w 0x37428e88ef0c16 0x34fc04480d901b6 0x12e6a0804b1bb2 0x36635780e30c65) (w 0x15245da8cd70d89 0x99c2d18a310e6e 0x369470d40e39052 0x3962d185a50a92)) (q (w 0x98467d8acf03cd 0x328c29680e504d6 0x36c16582cd081a 0x213c3ca8a5701c6) (w 0xe54199833b068a 0x24546a0891901b2 0x374025860b0c0e 0x240469f858f1bb2))) (q (q (w 0x147447788e11152 0x15245c3404b8112 0xb2405a80a7135e 0x1132044caa904ce) (w 0x1fe206cc46d12e6 0x1b2c153806d19c6 0x152466788291776 0x28c42d385af0c12)) (q (w 0x179c51b8c3b0826 0x3504133889308d2 0x235446f8dd91a7e 0x23402585f511c6) (w 0x36844c4881681bb 0x168c633847f0a92 0xe14304898707a6 0x1fe45dd83750706)))))) (q (q (q (q (q (w 0x1d8c05d80c11946 0x23406e8d5913b6 0x99c14c889311b2 0x34fc02585f51a82) (w 0xe141e940dd9bb2 0xea2071cdd90706 0x316454a884102ba 0x38c414836b05a6)) (q (w 0x37455481a90412 0x34fc6a082671126 0x17d447188d51bb2 0x22407140dd8096) (w 0xacc1628ccf0eca 0x37646a088df01ba 0x34fc02585f51126 0x1d9416288de81bb))) (q (q (w 0x333c0718d410112 0x12c2fa88930566 0x362072cdd91a7e 0x1ab452d86a7146e) (w 0x5e4332884081b3 0x328c3fc81bf0e0e 0x35644ed80bb0182 0x2aa404680e50532)) (q (w 0x12c2fa8dd91a7e 0x3644a180dd1bba 0x2aa404680e50d4e 0x376469f80890eca) (w 0x22602585f511be 0x2b5c1338c6708fd 0xe4c1ba882900da 0x224c0fe8aa90112)))) (q (q (q (w 0x34fc133804b0bea 0x2102044c0e51bb2 0x2e1c38385490a96 0x2f401b80c11946) (w 0x2364046806d0ff2 0x17d407280dd1bba 0x38c5dd88290096 0x376469f82670112)) (q (w 0x8942a48c7281b3 0x2b9c18b40eb998a 0x82407588410672 0xdac16980d90352) (w 0x17d446c808901c6 0x376469f82670096 0x350407280dd1bba 0x3660828d7e8113))) (q (q (w 0xe4122831f0455 0x368458388da81bb 0x21045a78afb041a 0x22406d8ca3019e) (w 0x12c2fa8d41011a 0x269c23c864e819f 0x5d4357876516fe 0x238c1a6839503a6)) (q (w 0x237c15d80cf11aa 0x2c00881090202 0x36c02585f505da 0xc1419982d31a82) (w 0xedc07b40e58112 0x169405f8bb5084a 0x2f7413085af03ee 0x236469f80e307a6))))) (q (q (q (q (w 0xc1402585f51126 0x3ae6ec80e505c6 0x11b446d85750d61 0xec3b28d590ade) (w 0x12c2fa80ab017e 0x22406d8d410576 0x16a439685ba81ef 0x1d942d2898d08da)) (q (w 0x277c13580a500e2 0x34fc15d80f71636 0x23404480db1126 0x17d44718dd91a82) (w 0x3ac12788df0096 0x374199804b0bea 0xc846ec82e30112 0x9ec64f40dd81ca))) (q (q (w 0x19e433f821504b2 0x6fc14f80650c4a 0x48c09089431316 0x263452886a70e5a) (w 0x237c15d8135169e 0x22442c7823511c6 0xd4418a83330fee 0x17d41a98d3f1bba)) (q (w 0x23404480db0096 0xc846ec83051a82 0x3ae06e8ca301ca 0x237c0bc80d70269) (w 0x38c1e9826106de 0x37465180eb0692 0x3764199830501ca 0x36c02585f51a7e)))) (q (q (q (w 0x35e6a0808d0112 0x3760368c490ff1 0xdbc1ba86e511bd 0x31240f340dd81ba) (w 0x396171889304d6 0x39404680dd1945 0x36c6a080d705c6 0x34fc02585f50112)) (q (w 0x297c35640dd9bb2 0xae42d4839311be 0xdbc3b285a506ea 0x277c51380a500e2) (w 0x17d469f8dd90ff2 0x350404480db0096 0xb8c07280dd1892 0x12c2fa8d3f1bb2))) (q (q (w 0x206464640dd81ae 0x1d940b488d481cb 0x3641b740eb83aa 0x1bf40bb84e901d6) (w 0x376438387111bba 0x2343fb889111ae 0x12c2fa884101ae 0xbb418488191946)) (q (w 0xaec017803701ba 0xbe04480db1a82 0xdba06bc339101d 0x376401787f900da) (w 0x206402585f511be 0xcec067402f81ba 0x42408088df11c6 0x3504017800b0022))))))) (q (q (q (q (q (q (w 0x17d406e884105a6 0x2c1c327402f8096 0x1d9406488df08f2 0x4400581d311aa) (w 0x237c08688d48193 0x2c1c30584e91ab2 0x34b446184b509c6 0x83446d80c91bba)) (q (w 0x1abc4f189a7062e 0x238c19d83910d4e 0x21041698d4101b6 0x40408482df01ba) (w 0xdd402585f50112 0x3946ec802f1776 0xbe06e8dd9005e 0x1a9c09a833b11c5))) (q (q (w 0x36c15d829f1316 0x3744208d41011a 0x17d4044802f04aa 0x12c2fa88df0096) (w 0x5e412a8950805f 0x3764064ca7d06d6 0xaec651802f011a 0x33e04480db1a82)) (q (w 0x250c0df817914f9 0x33c1ba86310d4e 0x22406d8dd90576 0x328c0178d41011a) (w 0x33e02585f511be 0x5e41ba80f9037d 0x32615d8a7d0192 0x74c3b282b914f9)))) (q (q (q (w 0x8206ec0db032e 0x14e429d83f119ce 0x269c150844f01aa 0x1abc4c58a370c82) (w 0x8623586a70d5a 0x29f2072c3271081 0x2ac3b282b9038e 0xf1404680dd0ff2)) (q (w 0x33c6ec8d3f005e 0x22406d804b0bea 0xe1c40940dd9a82 0xccc19c80e481d7) (w 0xa7c4c586a7072a 0x72c12a80390572 0xdb41b58a2714f2 0x14142dd40e5811a))) (q (q (w 0x2fc6ac846d089a 0x29e41b28a3714b6 0x29f435386ad144e 0xdd446f82bb0c62) (w 0x33c06e8ddd01ca 0x37640468d41005e 0x36c02585f51a7e 0x9e4364402f8112)) (q (w 0x113406980670856 0x19c23688de80cf 0x30a45e640678b1e 0xcfc16a8302819f) (w 0x1acc30e86690952 0x1fc0d282590cfa 0x34c022805b04f2 0x3564067846101aa))))) (q (q (q (q (w 0x196c320807b00ce 0x1aa435586ad146e 0xae41c98a7f0d4e 0x235c69f858f06a6) (w 0x22406d87f71122 0x8d41c387ab06ea 0x741b2817901c6 0x17d46a08ddd144e)) (q (w 0xf02022cdd90096 0x14ec29c827b09f6 0x126c46f88d50b76 0x3564067846113ce) (w 0x224c46c8d3f0b1e 0x296c1b28a271122 0xe4c35789a70d5a 0x12c2fa8ddd06ea))) (q (q (w 0x237a02dcdd91a82 0x104c2d285a90b76 0x12c2fa8d3f089a 0x1ee23488d480cf) (w 0x296c02d806711be 0x29fc35386ad146e 0xdd404480db0726 0x1143b28d4106ca)) (q (w 0x1166ec804b0bea 0x15ba02dc2bb11bd 0x10a03fcc4108a6 0x112c02683bd038a) (w 0x1fc6148d591bf6 0x16a42b985a50826 0x11401785bb0b7a 0x1ab452d86a7146e)))) (q (q (q (w 0x36c02d839311be 0x35041ba8d3f0112 0x289c071822106ca 0x1166ec804b0bea) (w 0x1184614807b1ab1 0x289c022804b0bea 0x12c2fa8dd911be 0x18242d18d3e808b)) (q (w 0x37641b280450a92 0x13623c88de808b 0x363c143863d0091 0x16ec2de83f90782) (w 0x14ec29c84a311be 0x296c32089a7009a 0x1d941c986ad0d5e 0x1140b288d503a6))) (q (q (w 0x163c513801d00b6 0x36c44888d71a7e 0xe1c3d583750112 0x37646a0804b0bea) (w 0x732022c0e3046a 0x2b344714049984e 0x210469683390b8a 0x7345fb8d471186)) (q (w 0x1aac4b885f51126 0x377446f82bb0726 0xf1402283730092 0x36c02585f51a7e) (w 0x35041ba802f0112 0x2e7456640459bb2 0x230c471834509ea 0x47c08088190f52)))))) (q (q (q (q (q (w 0x280c1b1802f039a 0xe4c35589710d4e 0x11402d83751bba 0x12c2fa808901b6) (w 0x2212026cdd91a82 0x12462881cd0282 0x34fc0228363009a 0x3764017804b0bea)) (q (w 0x1361358c42808b 0x254235898d1ae5 0x16bc14b405b8572 0x21c56782cd02c2) (w 0x236402d8d590ec6 0x350446a80490322 0x74c3b280db184e 0x314469f804d0ff2))) (q (q (w 0x12c2fa8089005e 0x3764022836b05b6 0xccc010834e80b7 0x26445cd8d591bf6) (w 0x16c47184ef1186 0x1eac0b2889111ae 0xae446a80490322 0x1d9406d8c271a82)) (q (w 0x11402687f903a6 0x37640178c511a7e 0x16e02585f50112 0xd427784e51185) (w 0xd6274817711c6 0x25a403dca9711c5 0x237c01a81690dfa 0x21041768bc70612)))) (q (q (q (w 0x350446a836b00b6 0x74c3b280db184e 0x34fc022804d0ff2 0x2246ec802f18a2) (w 0x299201ac04b0bea 0x14ec6fd88db08c2 0x262c4d3829f03da 0x1ec02dc6a70d5e)) (q (w 0x236a03dc7650572 0x1ac446185750ef6 0x238c23c833b09de 0x235403d84e911be) (w 0x1d9406d8d410572 0x95462887f903a6 0x34fc022804d006a 0x17d4044802f1bb2))) (q (q (w 0xd1c6ef407b8096 0x2104195807f8692 0xd4130836700f6 0x12c2fa8049184e) (w 0x34fc022804d005e 0x2245a940359bb2 0x1140268d4719de 0x376469f82611126)) (q (w 0x12602585f511b2 0xdb4193821d144d 0x21e10e8c1e80f7 0x12403d83670dde) (w 0x12c2fa88931a8e 0x376469f8045009a 0x1fe444980868093 0x12c2fa804919ca))))) (q (q (q (q (w 0x376469f8045009a 0x8a42a485a280f7 0x1ec6ef85af183e 0xdac67282db0ff2) (w 0x12c2fa88930092 0x376469f8045009a 0xce4609874c8093 0xf845e186da80f7)) (q (w 0x83446188db0ef6 0x350468e807b0252 0x2eec1698a2711be 0x22406d836b06de) (w 0xd46ee80451bb2 0x12c2fa80491082 0x21e6078d5880f7 0x269c29d846108d2))) (q (q (w 0x1d3446a86af18fe 0x17d444988df1a82 0x13404480db0096 0xd46ee8dd9008a) (w 0x17d402488411a7e 0x256448740cf8096 0x22406d8d410e9a 0x12442080351bba)) (q (w 0x1ec12a804b0bea 0x210404480db041a 0x237c02585f50092 0x33c46d804b0bea) (w 0x732024c04b0bea 0x12403dc19712c6 0x1260228dd9005e 0x1184234808711b5)))) (q (q (q (w 0x238c63f853b15fa 0x237c09a86af134e 0xccc01a804d1126 0x1140248d4100f6) (w 0x17d404480db005e 0x23546ec8d3f0096 0x19a01ac04b0bea 0x11a438886d30e5a)) (q (w 0x1fdc44888d70146 0x22406d804b0bea 0x1166a080351946 0x22406d813511bd) (w 0x1a9c02585f51a82 0x36c106831b13c6 0x21046a0833b0112 0xd3a024c04b0bea))) (q (q (w 0x19e15c809112f6 0x237a03dc57511bd 0x47c6d084e5134a 0x36c471833b0092) (w 0x350401a8ca30112 0x12602585f51082 0x2d0c27785c50bd9 0x11a422e8d58810f)) (q (w 0x17d446a802f08c2 0x82448740cf8096 0xf042b9827b0ade 0x16ec2de84a309f2) (w 0x269c06785390a76 0x1ab4357898b14b6 0x238c19d81350d4e 0x17d4448858f11aa))))))))) (q (q (q (q (q (q (q (q (w 0x350415d8d3f0096 0x236c420808901b6 0x237c02585f50092 0x293a024c04b0bea) (w 0x1241de833b12da 0x22406d820d0576 0x17d44208d4111be 0x17d446d88e30096)) (q (w 0x11a430640d38096 0x25c404386d51ab2 0x1a9c35589e3146e 0x2354471833b072a) (w 0xef442080351946 0x17d446f82bb0092 0x22406d8d410096 0x16f2024c0d30aba))) (q (q (w 0x1d0c5cc40878e5a 0xbe45c640d38dc6 0x261c528823904ee 0x66a06ac6f312fe) (w 0x1641b78381033e 0x8e41ba827705f2 0x261c52880d504aa 0x3561a986f312fe)) (q (w 0x2cf41268c5b0ff1 0x23640fd821f19de 0x269c0d08ae481bb 0x25c04e80e71a72) (w 0x29443f981bd0d5e 0xaec1a28c8b072a 0x369446d40e589e2 0xef44c080d30ff2)))) (q (q (q (w 0x33c3b28ddd1ab2 0x5a4093846108d2 0xb8c37e80d50a76 0x34fc2c780c90e22) (w 0x328c3fb889111ae 0x237c15d8dd90092 0xd404480db1a82 0x17d446a88e309de)) (q (w 0x261403f40d38096 0x1fe406e8a5701c6 0xbc02585f51a7e 0x33ba06acdd90092) (w 0x108c2d285af00fe 0x37646d280d504d6 0x1d9402488d91a7e 0x356402585f50122))) (q (q (w 0x328c04480db0146 0x1fc4a740d5806a 0x3542a4801b18e2 0x12446c8d3f1bb2) (w 0x35602585f511aa 0x2d3422f84611979 0x51409d87f90846 0xbc69f80d5023e)) (q (w 0x235447184ef0092 0x28c6ac804b0bea 0x328c04480db01a6 0x49c07240d3806a) (w 0x37641a980d31bba 0xd4651808901b6 0x238c46a88df1a82 0x3562069c04b0bea))))) (q (q (q (q (w 0x14ec23480cf0daa 0x225c1ca86af134e 0xaec471834509fa 0x22406d8d4111be) (w 0x34c02585f511aa 0x12bc48d822e819f 0x14741b0861281bb 0x2cbc28380450b52)) (q (w 0x1cb425a80dd1ab2 0x354064871105b6 0x230c0678ddd0292 0x235447182bb01a6) (w 0x328c6a0804911be 0x22406d802f006a 0x236446b88910fee 0xbe6ec804b0bea))) (q (q (w 0xd62ad85590c25 0x116099846313ad 0x1e3a024c2e5005d 0x1f4446588e90a2e) (w 0x28f44c7404b91b6 0x28c3e8408997da 0x1d8465688ec819f 0x35613385a281a7)) (q (w 0x2e9206ec2dd005d 0x2b6444540e385ba 0x4d40de87d481cb 0x32fa073c96913ca) (w 0x1c5a07bca0f0d26 0x29bc67d40f987ea 0x4a426a4101848a 0x1cc523891e8223)))) (q (q (q (w 0xe841d1845e80e7 0x117c21b845c8243 0x49e2ca88e88247 0x4ee1398b0d06e5) (w 0x17a454881010661 0x2db4570828b05ca 0x2b6a0aecd15020e 0x109a0d0c041007e)) (q (w 0xe1c65f41a58012 0x1fd42cf864306e6 0xdc091845f034a 0x24172815702a2) (w 0x330a0d5c1a10016 0x336c2cf8c650502 0x6b61728331043a 0x163c0d6802b0ba1))) (q (q (w 0xe4091845f034a 0x68417281ab0662 0x6ae01c8e00834b 0x181456489650ea9) (w 0x6b617285d10bc6 0xc3c5378af11a29 0xa34460835109ea 0x22dc17281ad0e26)) (q (w 0x1e144578adb023e 0x22e44e388c0838b 0x29bc1458cfd051a 0x2bd40bc8ae116da) (w 0x36c09a86a71286 0x22bc3e281c50352 0x5140ab81510f0a 0xccc0d082e515b6)))))) (q (q (q (q (q (w 0x21cc45e81ab19b6 0x2c544a6890e838b 0x72e632830f04aa 0x15d40e5828119f9) (w 0x336c43988b91182 0x36c10e8209117a 0x6940e282290446 0x95460587428397)) (q (w 0x230432185750bd6 0x1c4c2e885d90c0a 0x8a406d88b90396 0x21cc0e282090446) (w 0x336c19981a5117a 0x6c45941a585ca 0xe1466441c5834a 0x1c643f88185061a))) (q (q (w 0x22dc58a8d150a8a 0xc8c1728a0f048a 0x2d6414a8a348397 0xc3c66488bb04c2) (w 0x69412281c50396 0xa2c4b141c5916e 0x20cc06d41cb9062 0x250c35386310726)) (q (w 0x5e40cc87c5037a 0xb9441883730fe2 0x8be08f88731116 0xc9406d82bb0f31) (w 0x6941ba822f04aa 0xcac1048873117a 0x1fc211cc2e5038a 0x8e4126ca1f12c6)))) (q (q (q (w 0x69417281c50656 0x8e627a89f0838b 0x5740a785d9115e 0xdd443988b70fe2) (w 0x9ce46082e5049a 0x1f140de842d1161 0x9e608f87ef1112 0x55445784f509a9)) (q (w 0x8541de867904f2 0x157414689431406 0x1c4c3538a7f004a 0x6b431882bb0f32) (w 0x2b4c135806f01b6 0xd243c288c104e6 0x9541458cfd046a 0x9341ba830d045e))) (q (q (w 0x2b6c38e811f0666 0x22dc45e8873038a 0x7160d282e5062a 0x25a4378857b1375) (w 0x120c26886e31406 0xdd41f186051a2a 0x6b43898abd005a 0x47c00a835103fe)) (q (w 0x6b638e81851856 0x330c2c6856d147d 0x362a10ac3490292 0x24bc1de8215035a) (w 0x9ac037807708be 0xb9409d84610516 0x8be0c28c2b0e3a 0x1e8c43c85230e3d))))) (q (q (q (q (w 0x6b2126c7bf10ee 0x16a42d28385042a 0x24bc61582bb0b76 0x39c39683bd00ea) (w 0x5e40c28195049a 0xac406d8199023e 0xccc172837300da 0x251c3ea40e78e3a)) (q (w 0x117c12680e70722 0x6540cc807500da 0xccc117837302f2 0x11840c283750e3a) (w 0x39e08f82e50276 0x2ff4318847b0a71 0xe4c1598ab701b6 0x1bc43538461002a))) (q (q (w 0x1f2c2918538835b 0x36a10ac6af134e 0xe4c31882b3156e 0x1f5404187c9042a) (w 0x540d68943037a 0x5e4230818506ea 0x6641268199032a 0x4ec2308179032a)) (q (w 0x2bda041c11f05ca 0x117c30b871309be 0xc4c2ad8cc88277 0x4ec10f85690ba2) (w 0xa2c037807708be 0x39c0418ae11656 0x286a041c18505ca 0xa2c08080e79986)))) (q (q (q (w 0xc3412282e515c2 0x6b630285d08277 0x1a4c504421585ca 0x117c10a85691986) (w 0xc3409d807500da 0x20c198832b048a 0x572041c2e5030a 0x20c117c1eb0c0a)) (q (w 0x2d3c3df424d8aaa 0x1a2450a81bf0faa 0x24ec199808d0546 0x95406d8e450ad2) (w 0x33e40d18b5902f2 0x330c1268b6d0c86 0x15540f5815d061e 0xcac12282090106))) (q (q (w 0x792126c2e50662 0x8541d28b6d124e 0xb94198824d15ee 0xe9457b424d8106) (w 0x258c139c1e703d6 0x2b343c042798c86 0x25c43538391110e 0x8ba143c6611286)) (q (w 0x93413c82150aaa 0x20e0d281c50106 0xcac198813b16d9 0x2b1c623413b85ca) (w 0x7164ba8134834b 0x20b2064c0a30191 0x304c09a42158332 0x9362778536845f))))))) (q (q (q (q (q (q (w 0xca2146c0a30e21 0xf0c38442958092 0xa7664581bc852f 0x1662165c22301b5) (w 0xcaa16ac2c51ad6 0x2d9c3e942db864a 0x283c0168e2d02a2 0x1c4c0f5848317ae)) (q (w 0x1e4458a8d1502ba 0xb6c1a3830f1226 0x614321875502f2 0x80447c8d3f16da) (w 0x38b4269415d8706 0x6040de42df919a 0xb7c3e788dd0fa6 0xe4435389431406))) (q (q (w 0xccc1a483870f5e 0xdd410f89130e3a 0x4ec08f828b19ee 0x22040048d3f06ca) (w 0x1c4c0d642e38906 0x5741718d3f05db 0xd943cd828b15de 0xb8c3028d1485c7)) (q (w 0x54437f42e39a7e 0x250c0de87d30332 0x47c41883910d4e 0x5e4199824515b6) (w 0xbb2178cd3f15c2 0x33dc178871d043e 0x34fc17183851102 0x33da171c37502ba)))) (q (q (q (w 0x34fc38e8217070a 0x350a178c2e302ba 0xc0e69f8199032a 0x65c38980f719e1) (w 0x3de69f89270326 0x31dc154829119ed 0x3dc37f81ab0446 0x34fc1b282f10606)) (q (w 0x3de171815d11f2 0x280c68a848305bd 0xe444f886a70bb2 0x28444089131c5a) (w 0x33dc19981010692 0x47c12d8265064a 0xb8c07b813b15c2 0x228447c8d3f06ea))) (q (q (w 0xda42c940f782ba 0x233471687d30356 0x244c3c88d4704f2 0x85c1a48adb0142) (w 0x23e412d82db19ee 0x190c0c2815d1142 0x34fc07b8b6d02f2 0x9e40a283508143)) (q (w 0x20a080cd3f030a 0x95444081939be6 0x40456d82090666 0x36c3aa81fb0c86) (w 0x34fc0ae80f70142 0x1fd463e83508553 0x65c13982290e26 0x40456d82a90fa6))))) (q (q (q (q (w 0x7ec0c28b6d02ba 0x3dc32180a10eaa 0x9e419540a19a7e 0x3dc0c280a119b6) (w 0x61413c40a19a7e 0x20c40e5826e81ef 0x2bdc38981eb044a 0x1962080cd3f1266)) (q (w 0x155412f415d8146 0x40469f80f706ca 0x156c67d41cb843e 0x87c0e585d10626) (w 0x3dc14583650e3a 0x72e69f8cdb0656 0x20a12fc7a90fe9 0x1c4c12f87c902ba))) (q (q (w 0x99403780db0396 0x2842fc825506ca 0x4407b811f0412 0x336c38e832b0202) (w 0x5240eb415d9a7e 0x4c10f87130fea 0x274446c8383070a 0x440ae8ae1144e)) (q (w 0x1c7419580f70202 0x17e41a98d3f19b6 0x56c43b41018142 0x289c1ba815d8f92) (w 0x69444341cb82f2 0xe443c08875050e 0x19844a189fd0d4e 0x17b20d2c333037a)))) (q (q (q (w 0x13d4501897115da 0xe443ec86a70d56 0x6943ba87c70f7e 0x40469f83750666) (w 0x72c0ab814502a2 0x34fc3218ae102f2 0x40419980a10bf2 0xc2c2d941a5823e)) (q (w 0x1c4c11d8a450c26 0x8042f18b9104de 0x34fc0d0800903fa 0x92407389648477) (w 0x97c2a387f484bf 0x404191826f04bf 0x34fc0d5800b0012 0x6940ab83650476))) (q (q (w 0x8ee0a281011592 0x97a13cc5591c4d 0x2db4537879b0516 0x2c0d581570476) (w 0x4041918d3f0012 0xe1c0eb423b834a 0x75e69f823b01ee 0x238a073c0e719f5)) (q (w 0x230c6f188770472 0x1a9a11cc3750bb2 0x238c1c884f50dd2 0x120c4618de310ee) (w 0x75c0aa82391a2a 0x47c19980a10bf2 0xa2c073834906ea 0x69411d80f7061a)))))) (q (q (q (q (q (w 0xd420d2c1011a7e 0xe146ef41d78842 0x36a11cc64318ca 0x1f2410483330326) (w 0x2b6c122823904aa 0x21dc69f81a50202 0x2e420c9c0a10bf2 0x96c11280e70e26)) (q (w 0x34fc0d28adb048a 0x91411c81930202 0x17e408081a515b6 0x75a0c9cd3f0142) (w 0x8e46d987f518fa 0x9140c98199032e 0x4040d28adb0276 0x219c69f80a10bf2))) (q (q (w 0x40600885e88143 0x2f620c9c00b1c8d 0x2c39241a59632 0x8e61d88d6e83af) (w 0x1602103c207177d 0x1b4039423b8a9e 0x97e0cc8ac080e7 0xb5202bc1ff00ad)) (q (w 0xaf4336428788da 0xb561af84ba8553 0xc02010c0950041 0xed411c42db89fa) (w 0x1ce00480728473 0x97a16fc14f0ebd 0xae445f425f816e 0x2fc40df42e38122)))) (q (q (q (w 0x134c6cc85ec85e3 0x17b40128d4c8603 0xc0e02f8d0d1686 0xc2e1b980770f35) (w 0x76a186c13f190d 0x25a41c88c4d0592 0x357a189c4d30dc6 0x120c2e985d913e2)) (q (w 0x372c27a82af0626 0x131c0af803d1bc6 0xbec1ba8cf301d6 0xdb40508d3f06e6) (w 0x174a189c1cd023e 0xc4c081831f8c0a 0xc4e1b68d3f039a 0x134c09485c31081))) (q (q (w 0x28469f85d30906 0x1752190cdcb09ea 0xc840f381eb074a 0x27c435385d91406) (w 0x372c27a8d5f0722 0x9941ba8d3f1bc6 0xdb405082fb06e6 0x12c2189c313017a)) (q (w 0xc6417b84ad01d2 0x4a419e8a8902d6 0x1b8c34f865709ea 0x39a190ca030e72) (w 0x15bc2f182af0496 0x241c2e980bd044e 0x373a191cd3f0dfe 0x174c2a3824b0bc6))))) (q (q (q (q (w 0x89c2b8856f017a 0x17e446c88db144e 0x2f9445d83c30646 0x135426983bd0906) (w 0x96c6e584f50642 0x65c0cc83530b7e 0x15fc0948d3f098e 0x17e437f43238142)) (q (w 0xac405e81cb064b 0x1a9c4f1831b0412 0x357c1ba83390722 0x15fc094832306d6) (w 0xc4c0cc81971bc6 0x1d346c541cb8142 0x17642f6874312d2 0x134c6af84830ba6))) (q (q (w 0x372c27a833d0642 0x36c1a98d3f0b7e 0x2842bf81290396 0x1d8432741cb9bc6) (w 0xcec1c886af134e 0x28cc1ba8d5f1a32 0x2842bf84c706da 0xc4e0e581d31b96)) (q (w 0xc8e0cb8325144d 0x25a41ca82c51b15 0x1dac29185370dfa 0x15fc19d85f90f5e) (w 0x184a193cdcb0142 0x125c25983b70b66 0x3482194cd3f0ba6 0xdf4293852908ea)))) (q (q (q (w 0x31544cd8cfb06fe 0xca42ec85e313e2 0x224446b87ab0eca 0xcec19388d90fee) (w 0xd9468c8d5f09de 0x131c0e98313032e 0x2842bf81cb01d6 0xc4e69f825b1b96)) (q (w 0x4e4613813f0649 0x4e60e582650626 0xe0c05e8aaf1aa1 0xdac0cc8323070a) (w 0x134a09cc13906e6 0x27c450185d9164e 0x35a419d84ef0d4e 0x47c0e98d191b96))) (q (q (w 0xd945778d5f039a 0x15fc69f8375070a 0x72c09c80db0142 0x8405f88ba8627) (w 0x1d9415c8a9700b6 0xc9c44888d70f56 0x15fc0b280eb09de 0xc8c0e980db0142)) (q (w 0x72c09c836d0332 0xc4c6af8d191b96 0xe0c3aa405b84aa 0x71c1b942018402) (w 0x13bc08641c780b6 0x18143058d8b1b96 0x10c68c83df1176 0x1c4c0278221038e)))))))) (q (q (q (w 0x34fc50e87f5001a 0x4e410080db098e 0xdac1c28d5f032e 0xdcc0cc8323027e) (w 0x1d6a02dc1cb00b6 0x17ec42a413983a6 0x16c43341c7913e 0x8342ba89b480b7)) (q (w 0x8062778c548397 0xc4e44985f91141 0xc961c283831985 0x324c12580c104c5) (w 0x702131c3df0cba 0x2a8c3dd43278c9a 0xfe417a823a8653 0x1a9c2f585ed0722))) (w 0x77415a82bb12e2 0x294461c86611286 0x4cc0518bed13f6 0x67f))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,126456119214177),(16,53337301812014360908795231627752177681),(17,155185875094005305429377127046689518272535),(21,134706483552362),(22,1753174),(23,242),(26,15369732284),(34,3210102802481504575502),(36,12550856883),(37,1035945572643831910),(38,1058449279075737739),(41,62870636635067122243977356),(43,4401807832231444413006250855481484),(45,128654807130199),(46,12215115830),(48,747805852612901954708832616486),(49,454634856505781752285016908601761049657410),(51,2398328957002448101393),(52,1058472916629209118),(57,7896138809287613046923),(60,8412683683694915035271),(61,66527500755034),(62,129207784546474),(63,833266547921461338),(64,133605495595214),(65,133603213631566),(66,1523819),(67,1945617168411000880),(68,2914918868504595914774),(80,15704973490),(88,8596691704486682099791),(89,927841585306673206),(100,56523849616824347482513439),(101,927837191354318991),(102,963870386419859607),(103,8486213898727913283599),(104,10200784913),(105,13825605713),(106,1062978719843836079),(107,2398324455051618361358),(108,806231205188165775),(109,1425454),(110,12282405043),(113,1094475326912929942),(114,13960241230),(115,8965928365623847772328),(117,102816283877533),(119,562165413741641321675455296180960576946210),(121,842269899086766219),(123,8965964399369407094918),(124,297137347494756763937762803746),(125,1589832797848731696),(126,963870386016690230),(128,134156727279763),(134,604181234260745436961408819247),(135,123615100178952994481725446),(136,12617969311017995788313),(137,1058448728716075162),(139,1094492921246490777),(140,1058459725644046478),(141,995394484165582994),(144,13893132430),(145,113813212414094),(147,1884256),(154,1441214007528063023),(155,118477903405421912725274630),(156,837756952133451792),(157,1094477526070411414),(165,102816619552880),(173,2398346976348290105366),(174,5829576484247788797974),(176,1026919683100868776),(179,1445681871819456526),(180,1585329197751664657),(185,1094503917571096746),(191,85765866643483),(193,711654509138894875),(194,1094478076094898315),(196,117570471175457090184601610),(199,1825580289944514897476308764278790),(201,8486470650642897944723),(206,927828391167139870),(208,1094484123408851079),(209,1094478076094701715),(210,972895730300936330),(212,1058448728514674830),(213,1094477526070321287),(214,133605830926514),(218,16376553667),(219,1445717609303179343),(221,10552249214089105162254),(226,36574286196931570010882095),(227,15704997955),(228,6973549339143292837902),(229,36574175471421784959868953),(235,8486344547653704138899),(242,873790146729820294),(243,873792345753075846),(244,873796743799586950),(245,124804368777350),(246,11142297321521979711530),(249,14905419600110310195234),(250,873791246241448070),(251,873793445264703622),(252,873797843311214726),(256,4464634536726975143992),(259,8412526041763293757582),(264,411078048925822023393198867443441444667426),(265,10847144907794660253702),(266,6774859662703291808601837316735055),(277,819750800968704134),(278,1035927981531660455),(279,34154552733074675485499430),(280,1035927981128999046),(281,1035927981531652230),(284,118210990121095),(285,277330306866150144393750085666),(294,1585333595798208599),(299,7932924206644854997131),(300,10994736881380184383498),(303,8412557569709665673355),(305,127007485976711),(310,837765199746654346),(311,1053937981860438154),(312,1053944579064422538),(313,73449143448125039587704966),(316,130304208887976),(319,25942769225122153660684405521167855167062856146970),(320,1094503914618151085),(321,8412692695292820635790),(323,34156139256653302219358225),(324,1026919682966642856),(326,8782530970267750569991162705494047),(330,102816686727334),(331,12618523262569463603279),(334,2454451365810428662616239160639510),(340,34156139337708199907377169),(357,100616522227758),(358,11879694480),(359,3023159),(362,2292159897099179059767403927011354),(364,11289920815357093109778),(365,20106885910746344471050343242298236950),(367,8486470661088258408595),(369,2398346971400487780369),(373,837769598330101906),(374,1094503367748067506),(375,968374535333167216),(376,963203791195346241407481536538),(381,12215058489),(382,123615100291544634567647238),(384,511841506800300719987525046715560516452374),(385,34348745257497599698115149610225852366472685510671),(389,8633990560036710367386),(390,788217356300263559),(393,1917123),(399,133604757184690),(400,103669853657478479611355161),(401,8633918487047965851782),(402,124807254859944),(403,34155733428288628411514894),(404,819742001720664094),(406,133605092925618),(415,20106926448326941237111782343765778463),(422,12416630936),(423,1441187618644942865),(431,4169319980767008645151),(448,247606446115881701997610811420),(452,103915124400186),(468,828762948495392865),(469,2434136767347830231678982132613144),(476,963870386419859479),(479,2069053383298060412922936460328966),(480,32947139713123221101887532),(482,1058448728715944075),(483,130881457249631660283256854),(484,12027664488512367419398),(485,12027736546106405347334),(486,12027736550504451858438),(492,1058442681200525451),(497,10201276503),(498,4665414777546453007189362027659311),(499,2941263),(503,891425031574052344718489354278),(509,13577348635934797389872),(511,4464634531228745654297),(513,1026942225639629000),(514,5829855740962542395422),(525,12175328519691929477130),(527,188580270710872),(528,133605830910133),(530,113263389532298),(531,128656552321162),(534,122407096840658888262115334),(542,14362542169),(545,1058467422225785007),(546,31131869222130632009891854),(547,102815747006621),(563,133605830877365),(568,122407908650548009959440401),(571,1771099123350428139537),(573,85769423954013),(574,63173938059685388611739663),(579,102258474164279),(582,846853145309220564801958363154),(584,118211795427475),(585,972895727415115923),(587,117661972979858),(591,34155733486838173420216342),(592,123323051700608133906350132),(597,16617236399593237087901235419493253126),(599,8412683685340961161351),(604,8486322025807343861928),(607,1288072926217814033),(608,3935250505580004629115792775176214),(622,500915750973232424705161973518060919259202),(639,129206173704365),(643,18777373921610477701906416211834716191),(644,7626485626920758319577906935300162),(651,436899197472727065),(661,3431499767861029175324),(672,1058470169058599051),(673,194621209395299),(675,68613440138143526198296711),(676,16242229475),(678,842259452384034928),(683,127008962429102),(690,129206173802666),(693,127008761389254),(700,1523808),(703,15704965174),(705,13282196222757367775272),(706,6825804271210400849968),(707,936862535235281035),(708,128108541436054),(709,15638249640),(712,29319845736436971480891418),(714,843872),(715,1058470171138973835),(716,1288072926217846801),(725,1855545175393804336),(736,1040455770481934478),(749,13872496542212319518776),(750,1058459725644292241),(751,1675403390463148084),(755,124523824041332732282282032),(760,972895730905047175),(761,819702965232459799),(763,102262097829915),(767,11142342353119804121105),(774,12322785372643577421855),(778,14351864145614343323654),(780,14499438098204019736582),(781,833266547921461360),(783,10552384389707555135502),(784,14315123789751604543522),(785,2312442300355490579888528234397714),(786,14942159955973048975366),(787,73450766883216111613165715),(788,15089733908562725388294),(789,15089887040847405711394),(790,3431504269261834280974),(791,3449143),(792,1441214007528095791),(794,3547439),(795,1860017436120989718),(797,102816485294234),(799,819754099772031030),(801,1094478076094898346),(802,133605831155925),(803,14499591230488700059682),(805,3318037),(807,12987471685631076999248),(809,3449113),(810,3514649),(811,3547417),(812,1734183115005848895502),(813,3416349),(814,1044962120431952007),(819,123616354638624696635285538),(820,14647165183078376472610),(821,14794739135668052885538),(823,3187015),(824,932341891634380939),(825,1040445877024596103),(826,3186987),(829,3252579),(832,74055672636498179599646886),(833,3793251322183958780422254418452494),(835,3481903),(837,34155991687194967395319822),(838,3186995),(840,282270278373146871828672757766),(841,842270998598623371),(842,3252585),(843,2892087),(844,299601136580997818180438376462),(847,3547447),(848,6308998163283954548750),(849,7711175922554062979094),(850,80273610948675),(856,4169432579004432842800),(858,1040455771757142191),(859,3318087),(860,14942313105852063088706),(861,842260551895662712),(863,1035908187906162790),(865,8965991420966902775942),(867,3187019),(871,2951834876848101343246),(872,3514703),(876,80273610948720),(877,118211594469399),(878,85768417288256),(880,3514711),(886,1585329197751664719),(889,1771099123350428106766),(893,80273610948728),(895,1053922586415644778),(896,1058460275534192779),(904,8782530966338704686193726175043598),(905,15705358563),(907,297137347494716231541116469282),(909,512565815771121345115649622159),(910,1094477526137757862),(911,3579082725447916797974),(912,16443400371),(915,3579082724901046706193),(916,4316799350066922192914),(917,932345739992227975),(921,1819518578539003956),(925,102816485359786),(926,122408203798455938494070850),(927,917563),(930,13577348635934461657136),(931,222109201236019),(932,1040450275608019079),(933,96768768655499),(938,8633923006042299809964),(939,8966090515553747280019),(945,129206509478058),(953,47152571581492864467042329),(956,86321931173904),(957,1040450275608092807),(961,18438295717155610424459286),(972,2398346971951317467174),(973,8633918497494601515146),(974,73449401725068867697614982),(978,972895730300870791),(987,1445717610041311280),(988,1035945575864393792),(993,128104850071694),(1005,8560329705972183711912),(1006,193528609906768),(1008,819735405792378934),(1010,837749804301860922),(1012,80273610948672),(1013,4169450593402942357552),(1014,1053956125748215946),(1018,1094498968627724434),(1022,80273610948704),(1023,1917157),(1025,10551947485560401289245),(1027,133605831123122),(1029,1053956675907190982),(1031,2066283061724846432270),(1034,7600878300365559554063),(1038,1058460275534569670),(1039,4169450602750334599185),(1040,767579348133044891700750114838),(1041,5313130711024602046502),(1043,4169432588351825379376),(1044,1058449279075868826),(1045,8966176092744169619654),(1046,827009236169709322316370542671),(1047,767592344306962147308412084274),(1053,1094503917571219669),(1055,96768768655375),(1061,128655344189494),(1069,963872582959571002),(1075,1917114),(1077,1058448728514207819),(1095,1292595221972615247),(1099,36574175471422335386771481),(1100,1094493471136465043),(1102,1022417731398590602),(1117,15705161806),(1119,2398346971950243594254),(1122,11437733493362508881970),(1123,117581244339748101828427814),(1124,1950120765420929071),(1139,2398346975798534291481),(1141,96721223748140282277273656),(1146,1035926881885814886),(1159,11142342363015744405542),(1160,67797768020189296992907233754454663182),(1165,8523422700980246069390),(1166,95665095319569),(1168,1441251946517766192),(1169,12322934001327489499206),(1170,103366643826715),(1171,133605830647955),(1172,1026942225639678146),(1173,11437526296992653131814),(1174,118211527385238),(1175,113813011112078),(1176,3023207),(1178,1042418959786412277015595376678),(1179,3383655),(1181,1053956125546889354),(1182,932356186829086859),(1183,529884280459909142792360173615),(1184,36574175471427285001297968),(1185,3383583),(1186,2629919),(1188,15839617219),(1189,62871780463815627174445190),(1192,1771099123350428139534),(1193,126451421356128),(1194,126454038577241),(1195,69518842983037269615321177),(1197,119311039037584),(1198,972895730972352647),(1199,10201464921),(1200,6420237140058287759494),(1202,68915671633582329186009230),(1203,1288059732078305294),(1204,3547457),(1205,238056146214968),(1207,2398328957551734112270),(1208,3449209),(1211,29319808829440772280672285),(1212,1585329197751697487),(1214,837722313356206107),(1215,1771099121151404851214),(1216,1058460275534078091),(1217,1094503917638443206),(1219,2398346971950243561486),(1220,8412692696941886718105),(1221,3383599),(1222,130872972157190267312922638),(1223,12322780866295170981919),(1225,932332544376094859),(1226,13577312604388730871887),(1227,207264452149336),(1228,36574175471427284195803161),(1229,4464634536726706651192),(1230,3579064711049407315982),(1231,581900735058207613704614723754),(1232,8486322025257252274310),(1233,34155733468823774910734358),(1235,3514721),(1237,102264380407942),(1238,1523832),(1239,1040428282691272873),(1240,255041945181199821217651351566),(1241,12483543070),(1242,4464580488031405129753),(1244,1523824),(1246,3481935),(1247,15436562534),(1248,1035907085978312785),(1249,3247018808625449869326),(1250,33853022344527157685223464),(1252,3579082724898160984081),(1253,3481959),(1254,1044962122311000233),(1255,100617260703894),(1256,707150362641645626),(1257,1040449725382910154),(1258,3579064711049407315990),(1259,1288077325875011598),(1260,3579082729848245289008),(1262,837701418608730139),(1264,1693488165703065656),(1265,3383607),(1266,3547423),(1267,8412670175645416308881),(1268,238046348001294),(1269,14462706746241732370438),(1270,269902968788123804504984715298),(1271,36574286156372784414244886),(1272,4464634531777360658488),(1273,6973639411135840378894),(1274,26296534905579585715617823),(1275,2398324453952576495638),(1276,1292563332980850710),(1278,3449175),(1279,113647623771502378138214455),(1280,3247018808625449877526),(1281,3383639),(1282,3088727),(1283,10588822942266880737311),(1285,26599578134329822517215302),(1286,8486322008206566809616),(1287,1040432131183337622),(1288,117659958714422),(1289,3579064714901121007638),(1290,3514655),(1291,12214599737),(1292,14315123807345938333762),(1294,16309330098),(1295,103366643826827),(1296,1589797059895279630),(1297,716152614697943104),(1298,7932924192900087103622),(1300,8670811988390934077609),(1301,788217356300238987),(1302,842269348257251467),(1303,14430003350),(1304,1062978718233223343),(1305,932341340804694166),(1306,1094504467595583658),(1307,3383631),(1308,34155733468823776722804767),(1309,968388282987126926),(1311,1035945575462789254),(1312,936862535235526815),(1313,1914091971287842864),(1316,8486340029205837258813),(1317,842269348726947979),(1318,15503745190),(1319,13208413754460270542886),(1320,2398328957551734079502),(1321,194068164837424),(1322,36574175471427284128694297),(1324,977394931881607310),(1325,3481969),(1326,15680277460337350688838),(1328,1053960524197863574),(1329,4464580488581832212536),(1331,1035877396009836583),(1332,1035927975893524519),(1333,968387732895285383),(1334,113808983597127),(1336,2312420019852856447709170228224006),(1338,2028404384168011861222355525255174),(1339,122406174417886809864421391),(1341,13872496542762679066649),(1344,936862532081139847),(1345,175934544551992),(1346,83567246254135),(1347,7932942212247137140871),(1349,13208332681418425950255),(1350,113647550331341190040584248),(1351,129207784136843),(1353,129207784038539),(1354,4464404830053416173606),(1355,11806461178466844139537),(1356,111225640025575111036100625),(1357,13872496541113814548536),(1358,896313094615187591),(1359,1058448728581857422),(1360,202864257859632),(1362,13086695479),(1363,1058442130840871051),(1364,1058448728514699406),(1365,2398346976349900914710),(1366,103915594293390),(1367,96218677321870),(1368,95667175825457),(1369,9664077871),(1370,3023191),(1372,972895730905194646),(1373,3449191),(1374,1040449725315760270),(1375,118211594215559),(1377,8412710711340798976150),(1378,99517681959056),(1381,68916926151810173283926151),(1383,100616656593031),(1384,7637740263871517638790),(1386,8486326530506415587462),(1389,1094477526070509718),(1392,1094477526070542490),(1396,2398328961401300058134),(1397,6715263390866586460175),(1399,1053937981860438159),(1401,102265252945936),(1403,1094498968359362743),(1404,1099011915513651410),(1405,2066283061724846407694),(1406,36574175471422335386845231),(1407,3579064714900986707990),(1408,15938405764483546472462),(1410,3579064710499651502097),(1411,1040449725517127830),(1412,1094490172064940138),(1413,62871780463815627778539664),(1414,114363102093451),(1415,36574175471427284195876889),(1416,129207784562893),(1417,8670987641422597144714),(1418,1099011914909311159),(1419,1040450275608510671),(1420,14497276099),(1421,7158160946752088260742),(1422,1585333595798167632),(1423,3209985700644520189978),(1424,2066283061724846440470),(1425,111225640025577860218232911),(1426,3247018808627060531226),(1428,4169401058206027432006),(1429,8966176068551893532811),(1430,1585333595798102089),(1431,111225344855148633803726895),(1432,73450914385104509913620614),(1433,15680241426590985625647),(1434,31133418919791602235465750),(1435,106397794988027802357981198),(1436,73450656103665879947215002),(1437,4169319985712931749905),(1439,71032767661031459896041606),(1440,12322861933837510909966),(1441,11437373169657520209951),(1442,26296534923594534450774047),(1443,932356186828955787),(1444,118761685926023),(1445,114363102478471),(1447,4169256925423617753102),(1448,7932973744041330139274),(1450,1585329197751697425),(1451,1094477525197996179),(1453,3579082724901046591502),(1454,1288077325875011610),(1455,289712427268365160154757873716),(1456,13208413754460270772294),(1457,1040455771153162409),(1458,1288059732078313497),(1460,1040449725516734599),(1461,972895730904776839),(1463,52896666536813259746492494),(1464,2914801762269296582678),(1465,118211594018951),(1466,7158129430352400441490),(1467,166582521888848),(1468,176478126538832),(1469,827042477460455760500823244872),(1470,15201080974476223193168),(1472,1026942224498704541),(1473,69823436044572409723961478),(1474,1094504467595583690),(1475,8670987641421523443850),(1476,1094478076094660755),(1477,133605831139541),(1479,972895730301067417),(1480,133605830860978),(1481,299610809352784943350660063249),(1482,36573585126071831024336951),(1483,1040455772025577647),(1487,968361341193633856),(1488,73450914551752541345202310),(1489,127008761258150),(1491,71032804635587153480974530),(1492,8670987639222433071242),(1493,8744783628215627874498),(1494,12483739702),(1495,4169432579004432842769),(1496,1058470171206344843),(1497,1288125156241432598),(1498,121509860958346),(1499,14832705692),(1500,2373324208112046637570627813646370),(1501,103366643761299),(1502,968374537145409671),(1504,1044962121035997319),(1506,1040449725315375251),(1508,1288079523287638030),(1509,819738700904136727),(1511,8412692696942356586638),(1512,968388282986668167),(1513,1094503917570941109),(1514,113652751966364216383176756),(1517,571996609764109550677930729494),(1519,7932816107058786025568),(1520,873796744135131270),(1521,8966135548799832473746),(1522,8634008580482332352650),(1523,8412683685342639022215),(1524,8486470663288824971407),(1525,8486470663288824971398),(1526,1288072927291629590),(1527,12684951648),(1530,7158124910807975280774),(1531,968361341193633882),(1532,8523413684433464967302),(1533,8523413682232025497734),(1535,968361341193633816),(1536,1040455773166624934),(1537,69823878766432928203858114),(1538,69823804979453883109982342),(1539,837748699420827695),(1540,11031603344631304355874),(1542,130307833036971),(1543,69823140860631284177846410),(1546,127008760782983),(1547,1040450275608436886),(1548,69520134529876093897367686),(1549,1040455769877831815),(1550,963870386017198219),(1552,1035927976296177703),(1553,2398328957001978265617),(1556,1040445877024710791),(1559,837768498281513018),(1560,15680196381248863199246),(1561,1441218405574606903),(1562,12617969311018801094687),(1563,34155954726156673856249878),(1564,3209985700644520189966),(1565,12322934001327489499150),(1566,927828388952268815),(1570,113261912113209),(1573,98967590600768),(1575,824256600088977543),(1577,7158151948349799022735),(1578,4464634536726975152184),(1579,842260551895662656),(1580,12416606375),(1582,8523413693231168536710),(1583,1094503917571063974),(1584,6862837375893064073265),(1585,1094503917638443174),(1588,102816283967645),(1590,121510397894802),(1591,1012721392766761445256419581966),(1592,129207784399021),(1593,129207784300717),(1594,842269349196808334),(1596,1002758937318736161087940681743),(1597,716157561896435770),(1599,83569394008153),(1600,102265051127866),(1602,73450730012249808406995078),(1604,968370137823658119),(1605,86744892178375571109584952),(1607,127008760987814),(1608,65289927304997658451706002),(1610,792729753027223687),(1611,788223404620783751),(1612,34155069282441685553725471),(1613,96768768532615),(1614,129758144512139),(1616,134705611301043),(1618,15704768542),(1619,1094503917571219657),(1620,1094498966211584147),(1621,58639691477383589835980938),(1622,927820695659610193),(1623,932341339932188702),(1624,932341891634348167),(1625,1771099121151404851217),(1627,113647513365766309310562358),(1628,98967590600824),(1629,8671005660219421343883),(1632,968375087236792473),(1633,124806650757288),(1634,8412557571359201657000),(1635,1026919682631073959),(1638,13872496542763753201720),(1639,8670843516337842946223),(1641,188022327369750),(1642,96722736412686121257410616),(1643,1040445325121503367),(1644,129205167022126),(1645,1094477526137757831),(1646,68915671629080378624761991),(1647,8634121186418619629703),(1652,116561924391024),(1653,7158129427602614665262),(1654,968376736571383955),(1657,102816485359770),(1658,19647258430254539801411598),(1661,1026919682631098536),(1663,8486430115490425069607),(1665,133603750527158),(1667,8486186877128538316823),(1669,1035927977906790439),(1670,11437373169657520111647),(1671,1441187618846277677),(1672,101716705263788),(1673,4169432579004432842799),(1676,1917024),(1678,34154552728568326877552662),(1679,1441187618577784849),(1681,792729753027199111),(1682,932341341543014539),(1684,932341341542989959),(1685,53332354474071),(1688,118761685377159),(1690,14362820694),(1691,34155364430346315352104985),(1693,73449401725068868234485894),(1694,824254950418817166),(1695,1982698),(1697,601707774764319385980985639051),(1698,571996609764109550677863374870),(1700,129206375235754),(1703,15704752156),(1709,1022419930287661190),(1711,1916992),(1712,113256207958097),(1713,2914878330610391531537),(1715,819734301381173264),(1716,11806735941475494232111),(1720,1916987),(1725,1288116359141736462),(1726,2066283055127776673814),(1728,85769423413275),(1729,1044962121572802695),(1730,34155733486838174628380719),(1732,1292663392767180848),(1733,1917040),(1734,68915671611059932532818076),(1736,1916995),(1738,16617317571321613030285861654378921990),(1739,12483428368),(1741,1523776),(1742,100616455241785),(1744,963870381855465495),(1745,15571148995),(1747,86871888846983),(1749,1040455773166362759),(1750,6863008500583537827867),(1753,8634098644228005576842),(1754,113643491624268673533354039),(1755,13208332681419566997542),(1757,6715425585332478287929),(1760,93698687838172068329078806),(1761,7158178969948368552070),(1762,128658296324187),(1763,3579078221848289452046),(1764,983147),(1765,1917048),(1766,15705358438),(1767,8966144558197707735208),(1768,7600896314764337471503),(1770,6936818042712249041042),(1771,12483493912),(1777,15704719384),(1778,12987435631543679942720),(1779,15704998000),(1780,1035889492785487943),(1781,927825092632322126),(1782,1585352838258368600),(1783,837753100084912186),(1786,1035927977369919527),(1787,1094503917571096749),(1788,1585380328733417564),(1789,927820694115704847),(1790,11142761241214684880934),(1791,436896996905967641),(1793,13825949774),(1794,119310770569368),(1796,1040450275608486038),(1797,1058470170803527819),(1798,2398324453952576544793),(1799,968390482211307670),(1800,69823878775441777262977166),(1802,4706083593994918287299230551261320),(1803,1035937327380496551),(1804,1040455771018895529),(1809,927820696128970767),(1810,702640713217318928),(1813,188030850195478),(1815,7158178974346951868550),(1816,1040455771018821678),(1817,1040432681274704047),(1818,1040432681274703918),(1819,14362214489),(1820,117660227149882),(1821,65977207988253),(1822,13208765039629923311714),(1823,1058442681200550027),(1825,569498362639491122309402132527),(1826,73450729886136376067539078),(1837,84122370834460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c33c83c30425 0x280c31281ef1a1a 0x784078869113c6 0xdd41c88aab0d4e) (w 0x17c04f817906da 0xd4c5f689d716ba 0x157c1e540f18266 0x78407a84d683c3)) (q (w 0x17c012869083c3 0x2d746868b4306fa 0x279434f839113ae 0xc0f041ef92d2) (w 0x1cd43468bd505b2 0x7cc31586210d6e 0xe5411b82f506fe 0x1a9c6868b430722))) (q (q (w 0x4cc33089430c5e 0x8dc18041e18676 0xe54279837f06d3 0x1d0c35381e10722) (w 0x2c7c6be89430dc6 0xcec0c0880303de 0x8dc1c043b58266 0xbd61ca82f504fa)) (q (w 0x2d744a186a70722 0x24940998b1f1afa 0xf4e3d783cb870e 0xd4c69f85bf076a) (w 0x2842bf833b10ce 0x16c6528dcb1abe 0x17e444f88f7100a 0x219c1a983d2876b)))) (q (q (q (w 0x32946e58d5f0676 0x2014050857f00b6 0x146a1e9c5f911ee 0xb6429284150916) (w 0x7cc180868f0e7a 0xdf41bf82370cd6 0x1d0c3538391072a 0x35f44a186e30dd6)) (q (w 0x60440181ef163e 0x23dc44f83b507a6 0x34fc2df85f9100a 0x357c19d886706a6) (w 0x16c65281331b96 0x84a1dac0a10afe 0x3d426b83c3067e 0x13b42ef82d90006))) (q (q (w 0xc0439a868f0cee 0x8dc315866b0c8e 0xdfc4a186a7072a 0x2c7c6be8b5d06fa) (w 0x235c3fb813302ba 0x22440f787430dc6 0x13bc68c433f8676 0x1b8c099830107a7)) (q (w 0xcec44881ef0e86 0xfa669f85bf06a6 0x2aac04f837d14e9 0x4cc19d83e915f6) (w 0xfa646b88910fee 0x36c2608cf31b19 0x8d416082b70eca 0x372c6af833b10ce))))) (q (q (q (q (w 0x15fc02d8ca50266 0xed444988d90142 0x250c04f89d68583 0xe4455586a70d22) (w 0x5f409981f106fe 0x3c4264848c83e3 0x250c4f186d70606 0xe5404f86a7021e)) (q (w 0x1d0c371813314a2 0x5ec1a9833b03de 0x3c416083e881e3 0x5e40bd817d03e2) (w 0x34fc2df819f067e 0x15fc19d886706a6 0x32946e58d5f0142 0xed444887f700b6))) (q (q (w 0x43e1e587aa81e3 0xcec433835301e2 0x16c6528dcb1abe 0x235c3fb80a10afe) (w 0xd4c08740f1876a 0x372c6af833b10ce 0x2842bf805b194a 0x43e1da88d70fee)) (q (w 0x1a9c4f183d30605 0x1d0c1b683750722 0xed4448810f03de 0x2842bf8dcb0676) (w 0xd4c02d8ca51abe 0x5e469f85bf10ce 0xe441bf830082fb 0x78416086a709e6)))) (q (q (q (w 0x275c5288c391286 0x1fdc099817902fa 0x1b8c0cf80f111ae 0x224408781ef0e86) (w 0x15fc6e5833b076a 0x16c6528d5f0142 0x34fc2df886706a6 0x13cc1b4839482fb)) (q (w 0xdfc4a181e10d4e 0x57458f8d7d16ba 0x7bc371874302fa 0x224446b80f1021e) (w 0x329409983b50fee 0x372c2bf8d5f0676 0x28402d886706a6 0x346202dcd3f0b7e))) (q (q (w 0x1cd42ef84a90a6e 0x17bc2f6823f0c56 0x34fc2df86f10e72 0x12546ea40f1872a) (w 0x157438985d710ce 0x19dc18b829b0426 0xb42df86470c46 0x362a087cd3f00b6)) (q (w 0x4ac097810f0586 0x250c4f181bd037e 0xdd41be837f01e2 0x6e40cf8391072a) (w 0x148c4488d9481e3 0x26468c8537165a 0x1744389891b1176 0x4ac097808d0bb2)))))) (q (q (q (q (q (w 0x6f40df85ed023e 0x1abc4a18971134e 0x287407886a70d56 0x3c669f805b005a) (w 0x3c447b85f911ad 0x3c60508d710afe 0x19dc09a80030425 0xdfc323823b0c46)) (q (w 0x153c1fc823f06fa 0x17ac18c8391072a 0x250c4b8862f0d4e 0xe0de8d7d0cc2) (w 0x138a087c2b3107d 0x1c4c2ae8003023e 0x16fc2e985d70bb2 0x15fc69f805b005a))) (q (q (w 0x13a443383530142 0x15a4525415d81e2 0xe943a484e517ea 0x1f0c4e6417d892a) (w 0x2e445fa86931b1a 0x28c06d817d1b56 0x47c046891b1176 0x6e450e81bd037e)) (q (w 0x34fc24a83a510ce 0xc5a0bec05b005a 0x188c323813513d6 0x153c1fc823f0476) (w 0xc2f5812b025e 0xe441bf837d072a 0x24ac09582d88007 0x1a3433582371afa)))) (q (q (q (w 0x12942ef872f0e62 0xdf41bf80030aa6 0x18bc3538391072a 0x5f4330894312e2) (w 0x67c69f85bf0aba 0x219c1a980a10afe 0xe0ae80f109d2 0x3c62f585751b15)) (q (w 0x6e40cf83751ba9 0x25c4078417d90ce 0x37340be83910d56 0x34fc38985d10bb2) (w 0xb4001815d092a 0x1fda001cd3f00b6 0xe00188050bf2 0x576050833b0afd))) (q (q (w 0x287c0d18b6903d5 0x360a0bec5d30c0a 0x2d2c3aa88bb0162 0x303421d85b10882) (w 0x362c02d802d0b52 0x2c6433836b1a32 0x2edc201892913a5 0x13a405886130102)) (q (w 0x287450f81eb0ef6 0x5f42e38495074e 0x16c01688670e26 0x13a454641e19a7e) (w 0x4320f7c77b0442 0x50c45d8de309fa 0x36c57781cd08be 0x66412f83730616))))) (q (q (q (q (w 0x34646c581ef03d6 0x5740be85c7092a 0xb44338713143a 0x852086cd3f00b6) (w 0x136445d81eb08d2 0x43426f83db07c2 0x1a9c3558a3712e2 0xe0c192860b0722)) (q (w 0x12540f08375070a 0x1c4c6c58d1902fa 0x16c016815d1a7e 0xf842b5410d90ce) (w 0xacc691417d8ef6 0x96c05e8395001a 0x7143a180db12d2 0x5f46e685750bd6))) (q (q (w 0x362c1b58a1f03ce 0x219c0ae8a1d0c0a 0xe942e885d91722 0xb469f85d7092a) (w 0xc652810d00b6 0x353a001c15d033e 0xdb20bec86701d6 0x34fc1c385d71ab6)) (q (w 0xae423b41e190ce 0x1bfc0ca836c83df 0x16c01681e1092a 0x78643383871a7e) (w 0x362c01582d51175 0x36c137828f0c26 0x219c6a783871a7e 0x5da0f8c8f7100a)))) (q (q (q (w 0x25940a3804f035e 0x13f410c8d311bc6 0x178c4cd800d09d2 0x34644338d3f0bb2) (w 0x13945a88de2835f 0x2c41f084e909fa 0xb42e886130e26 0x34640048d3f00b6)) (q (w 0x6bc23488ba8163 0x362c68c80b10056 0x34fc02d802d143a 0xe1c1b6825b1142) (w 0x240ae81f110ce 0x32946a785f903c2 0x2f42058c00302fa 0x2c41b541af93ce))) (q (q (w 0xc6a78867070e 0x13f414e8d8a8163 0x8e468c8de3024a 0x22840f080b11702) (w 0x16c0168a1d0bf2 0x2842bf815d1a7e 0xc6a7817d194a 0x1a9c17a83188163)) (q (w 0x35f433089430c5e 0x78609288e7037a 0x12ba0f8cc8b1b15 0x13a40f881bf011a) (w 0x28741ee84e51a32 0x7846f181471a7e 0xd4c05887f711ae 0x15fc0be8ca510ce))))))) (q (q (q (q (q (q (w 0x16c016815d0006 0x16643bc41f18142 0x17640788dcc8427 0xb42a385d11b56) (w 0x3c64338d3f00b6 0x2cb427b84170a55 0x34644e48b051682 0x3c404680ad0eca)) (q (w 0x19844b888dd06d6 0xacc3788663137a 0x84c4a186a7072a 0x7846f181f11176) (w 0x15fc1a987f711ae 0x32946a783870162 0x284433800302fa 0xb546c5421382ba))) (q (q (w 0x7c445d821301b6 0x329405887f711ae 0x1d920f8c00302fa 0xdc412a81d503de) (w 0x7c43ce89d101b6 0x235c44981e11bc6 0x353c1c380b10fee 0x219c2bf8ca506a6)) (q (w 0x2840ae800302fa 0xe6e58d5f1a7e 0xf6c0048e110349 0x2c66028c01182a) (w 0x5f64978bab08b5 0x78643389250005 0x1744064810d1949 0x34fc3028d8b1b96)))) (q (q (q (w 0x219c0f08d5f070e 0xbb2064c0db1176 0x2bbc03b80c9157a 0xe1469f805b005a) (w 0x5e41b9886703c2 0x5e43cd88670006 0x2442064c8670006 0x1abc4d386a7146e)) (q (w 0x1c4c32e81ea821b 0x174c2e8849509b2 0x27c42f785d90ae6 0x25c402d802d09d2) (w 0x372c0ae83910d56 0xc0bc837304ca 0x357c1ba8d3f0192 0x6b20f7c86703c2))) (q (q (w 0x864078824b19be 0x25c41c180e71a62 0x372c0ae83910d56 0x324001817906e6) (w 0x7846af8375070a 0xb469f81ef10ce 0x125418f40f180b6 0x7bc58c80f103ce)) (q (w 0x784064837304ca 0x34fc02d802d10ce 0x219a001c00302f2 0x2772050c0a105ca) (w 0x2543b640c982fe 0x2e1c5498aa881e3 0x1e24092884082bb 0x1dfc1a2886c835b))))) (q (q (q (q (w 0x7be1c3879c83c3 0x7c64e6824b135d 0x1f14458818d10b1 0x85612e84b88427) (w 0x8ee24a82e90bad 0x31e0058011018d 0x1f6212ec2f30d21 0x121c41a426f8652)) (q (w 0x220c19d8916851f 0x33343ec429b909a 0x2954441429d8fa2 0x21cc43f88870f02) (w 0x30ec65642b990f2 0x143c36742c1889a 0x28a4124871c85ab 0x37ac44b4217842e))) (q (q (w 0x22e445e87851182 0x1f5405188bc85db 0xc0619e8a5485eb 0x8241068c011b99) (w 0xc2e08f8aaa8607 0xc7e1068dc514d1 0x2cba194c33b1555 0xaec30985a91542)) (q (w 0x20b43e4433f9abe 0x361451b85230c1a 0xe1c1c78d4f0d4e 0xef419f837506c6) (w 0xcec27184e50b96 0xbc00182e50afe 0x357c15d8dcb10ce 0xcfe6c58d1908d2)))) (q (q (q (w 0x47c18c89e30bcd 0x34641698469067e 0xc172857f0676 0xaec6e58867005e) (w 0x2c5a19fcd8b1abe 0xc0c1b4c7130b9a 0xb4c19f822f1176 0x15fc6af833b1b16)) (q (w 0x219c0018dcb05ca 0x1c6c158433f805e 0xed61ee893a871f 0xe3c13286c30182) (w 0x219c00182e90626 0x16a43db43cb805e 0xd841598613072a 0x34c42e582b1055e))) (q (q (w 0x31bc08643d39692 0x371c4a1854f1122 0xacc04686a70d62 0x353c15888eb194a) (w 0x7bc132825f0e96 0x22ec23483d303d2 0xc4c10481dd0796 0xcec6c587ff05d2)) (q (w 0x372c172857f1abe 0x219c00182e11a32 0x43619f80db005e 0x33ec3618d311a45) (w 0x1a9c475826504b6 0x24ac54a89e30566 0xcec19f80db021a 0xb4c1898d5f1b96)))))) (q (q (q (q (q (w 0xc172857f05c2 0x4363ff8867005e 0x25743f6843f1595 0x2043ff80091a62) (w 0x14e219fc02f021a 0x47c230831d0d2e 0xeec1e78a611016 0xb942bf82d30626)) (q (w 0xda45c5851d0ffe 0xc68c810d0102 0x7621e9c02f10ce 0x14bc22d80b90152) (w 0x7a41e9843f0872 0xc1748313067e 0x434017808110ce 0xc0c1e580da8173))) (q (q (w 0x2041b480b90412 0xc172857f021a 0x18da05cc867005e 0x4d458386a7023e) (w 0xc0c19d87130b9a 0xf2c06d8d8b1b96 0x824172857f05a6 0xbc43380031abe)) (q (w 0xa42ba83be821b 0x17bc11b82bf05fe 0x4d41ca83910632 0x25a434f89710aa6) (w 0xcec37e86f51336 0x362c6e584690dda 0xb4c6af810d1176 0xbc00182e50afe)))) (q (q (q (w 0x2e42748d1910ce 0xc7c2bf402983ba 0x219c017800305ca 0x14ec2da85ee821b) (w 0x1a744f189a70e72 0x372c4958a950676 0x13a40148d5f1b16 0xb942bf8d190172)) (q (w 0xc433802f05a6 0x7046c485a48053 0x1d7449e806f123a 0x11844f387e90f7e) (w 0x11640468d311446 0x220c43e887108be 0x47c2708495091e 0x169a05cc87309ca))) (q (q (w 0x293a0ecc5a104f2 0x2dba11bc44f07ce 0x9e60d481970082 0x36a15fcde91179) (w 0x17f443143038432 0x11a4439431f91b2 0x5c4d5433f9106 0x1b7a1b4c013001a)) (q (w 0x26c448443bf94ba 0xfec46043cb917a 0xf4e2dd84691172 0xf9e1fd893116c1) (w 0xfa63ba83450fb1 0xccc1958cc102aa 0x9fe1f9827e87e3 0xfce1c38cdb1a75))))) (q (q (q (q (w 0x32da200ccdb1c89 0xaf44d840fd81fa 0x2449d4403812a 0x21fc3a28886880f) (w 0x43454a440d9106 0x436169857f1b96 0x3661b780d906d5 0x21740c081830f41)) (q (w 0xb4c001417f82fe 0x10562df802e8307 0x33a220bcdad1081 0x16a423084410b6e) (w 0x114428a80448857 0x10ce55480da808b 0x16ea21bc3670005 0x1c45c144398576))) (q (q (w 0x10ee4ae89d308ba 0x321213fc27f0a6d 0xe8c2d3443f8016 0x3354220c267074e) (w 0x34fc170800288a7 0x11d65b18c8e88c7 0x11de247850109c5 0xf5465381a51745)) (q (w 0x30c4331447f8a8a 0x121625f846b0126 0xac44d08041080d 0xfdc25544078186) (w 0x4f40a387e8890f 0x123658689928917 0x11b43458575110d 0x20dc4418ab3041a)))) (q (q (q (w 0x21fc0468d9b0356 0x2c511803918be 0x2ac3ae80bd01b6 0x1412c44998076) (w 0x9d431086230cea 0xc6c15082f3047a 0x198c3178687063a 0x29c2002c1c30cc2)) (q (w 0x285418d81c305e6 0x111434286890c5e 0x25fa0e1c20d0546 0x10b433f825904ea) (w 0x143f3886f0316 0x20dc099820d0386 0x2346cd85fd0356 0x21bc43d858f0b7e))) (q (q (w 0x12643df801d0fce 0x317c43f887510ee 0x1606d80390076 0x366c24281ab0be5) (w 0x30443c88730eba 0x21fc43a8005015a 0x1efc01c803b18be 0x173408940058932)) (q (w 0x5e40c68853170e 0x3043ae8873160a 0x12643df8009015a 0x13942748b7310ee) (w 0xec43c8005006e 0x75417d82b88387 0x21dc3df81810f46 0x6ac0e184990196)))))))) (q (q (q (q (q (q (q (w 0x32e01c803b18be 0x1efc046833f1339 0xdc27284e90932 0x32c01d800510f2) (w 0x11e444140cb9b36 0xa8413a8258847b 0x1bf433f86350546 0x267429d818b085a)) (q (w 0x6ac41b820d047a 0x2bc3ae85fd10a6 0x21e40e180db0196 0x21dc00284e509d2) (w 0x1f9c437858f011a 0x1efc43f8037003a 0xe401d8c5f0932 0xe63618112800b))) (q (q (w 0xbec4f785751105 0xe406d820d110e 0x20dc00288711b36 0x21c45f085d30bb2) (w 0x1fa4245814f092a 0xee43f811f000a 0x18d415182551a91 0x130c2b383bb0e1e)) (q (w 0x42c2e9853f041a 0x1b0c11d883701b6 0x11246cd80830072 0x2fa41de83cf08ae) (w 0x1fa424a803b09ce 0x14438887d011a 0x2a4559403b90fe 0x17341e28d7a8197)))) (q (q (q (w 0x47c05281ba8387 0x14640e18be91566 0xa84065887308a2 0x1c3431a89e50da2) (w 0x23429f85670e1e 0x2a4c43f803b10ee 0x21fc41b803b041a 0x28c43048828814b)) (q (w 0xec03880a501b6 0x13840b78158814b 0x44c1de85cd17d2 0x440028b2b014a) (w 0x2ec54980b700da 0x8f44ce40cb9b36 0x1d743df84e910f2 0x10fc27180c3016a))) (q (q (w 0xec08380ff02f2 0x1404680cb0fd2 0x20c1de80a48197 0x63427488530172) (w 0x220c55982a9103e 0x1d7406580db10ee 0x1b42d285a910f2 0x14062896100e2)) (q (w 0x29622487bf0196 0x41c082858f1611 0x294054803b0fd2 0x108c49e403b800a) (w 0xeea052cb8307b6 0x1e205cc83b194e 0x184a065c0ad153a 0x20c017416f8056))))) (q (q (q (q (w 0x366c0c6c4490107 0x1db404887d48377 0x243458e88e88123 0x28401741c39196) (w 0x8f662f802e8143 0x2a0213accdb005d 0x1425742a9806e 0xb34129442d90fa)) (q (w 0x163c2d7816e888b 0x17bc464874282df 0x115e15d882688a3 0x115c159872b01b5) (w 0x14ec37b8a5b0b7a 0x15d45e089be890b 0x15e4242848b8ae6 0x13a40dd89b9135a))) (q (q (w 0x122c4dc449988c2 0x13bc242448b935a 0x26e44d685790916 0x11840ddcd350376) (w 0x17c224cc4990be2 0x6ec2bc848509d2 0x6ee2458d9b1372 0x11461a284f508a1)) (q (w 0x121606d8d9d15f9 0x34f462782dd0511 0x2bc2428cb11a52 0x1d0c4b58cb085bb) (w 0xd1422885ef01b6 0x10427782dd1bae 0x2f4422e89bf1a6a 0x11e46cb80af0ce6)))) (q (q (q (w 0xbc15481bb0af2 0x122c6cd89ad1372 0xc7a057c18d0932 0x15542ad802f162a) (w 0x4ea057c0af0377 0x2bdc3fa81070206 0x6c2bc42dd85ca 0xb9c0578a0f05cb)) (q (w 0x180c0b74451831a 0x2bc56a85450ba2 0x1144136828b0006 0x26ac017818d05ce) (w 0x5a0b7c18d015e 0x6341724017939e 0xc2a2828b815e 0x63405789ab05ce))) (q (q (w 0x121605782e488a3 0x168c23385af002d 0xb9c50e800308a2 0x2bc0c6816f1356) (w 0x5dc6eb4017805e 0x318c267825109ea 0x12dc10f8b631406 0x34d465d87230906)) (q (w 0x2e2c32285bb0b9e 0x5f423083bd0bc2 0x26e415d8bb108be 0x16840ec80db0b52) (w 0x5423385971526 0x63418f8d9b135a 0x5c0508423005e 0x5c2a28484802f)))))) (q (q (q (q (q (w 0x5e0c680a1005e 0x120c2dc8ab509ad 0x34d406d85cf0576 0x38cc1de86810ae6) (w 0x317c5268c631802 0xda410f8b631c32 0x5c08f854517a6 0x16a4017831f1b36)) (q (w 0x63405089b90b5e 0x5be0c680af05ca 0x108c4d58be11951 0x25241458545170a) (w 0x2bc01780a102de 0x306200bc017031a 0x1392057c0090176 0x2dc06d416f9c2e))) (q (q (w 0x76664d80da82fb 0x2b12080c1011131 0xb84017425183fa 0x182403a836e8517) (w 0xb960178a3502e6 0x306a173cb490059 0x89c2e04369807a 0x11d41974451982a)) (q (w 0x93c64744758452 0x189c273424f8ada 0x13bc1734485892a 0xd9c15842e789d2) (w 0x2f411181cd0662 0x6de0db81348917 0x12665fc84df17c5 0x73224ec03d095d)))) (q (q (q (w 0x26d447844a7823e 0x14e2254c8430f16 0x2ec37d40fb81f6 0xaf45108b548963) (w 0xbc40bd86148967 0x27b20bdc3370c42 0xdc0d442f18862 0xcf418d4431807a)) (q (w 0x44627a8110896b 0x12de11182250035 0xf345bd80010835 0x2864031866f0d8e) (w 0x2cb427b852909ba 0x296c4d3853b0a72 0x1a9c35686af146e 0x29b429d400188d2))) (q (q (w 0x250c4fe86f109aa 0xf6c21d40638cc2 0x106e2118028879b 0x10ee28f85211431) (w 0x12e63ac80931079 0x24e3b880931181 0x113a25dc4e91339 0x100c459444f8da6)) (q (w 0x23a4421876711da 0x12a2201c0d3104a 0x308447488ed0aea 0x318c01744a991e2) (w 0x5a471285368983 0x1db404a83ca82d3 0x7321e5c449109a 0x175c01744c397d2))))) (q (q (q (q (w 0xf9660383e48993 0x24f21e5c3cb1179 0x2f141ed86fb00ea 0x10de1338436899f) (w 0x241421b849d1a51 0x2c2221bc9ad0182 0x41c471802f0bf2 0xdfc311449d820a)) (q (w 0xcdc19a848901ea 0x221c18e84d70726 0x250c31789fd0d4e 0x4cc5ae8d7d0cc2) (w 0x117c4288209077a 0x234c47187b50562 0x65405d807500e6 0x1aec37d84cf0fb2))) (q (q (w 0x5e4408890319ae 0x22b45ba82b306a6 0x112404180ae80e7 0x18bc1c48dc081eb) (w 0x4cc5ae819b0cc2 0x2abc1a981790372 0x234c104818d10a2 0x1bec69480c1086e)) (q (w 0x36ea07ac07301ea 0x12745ba82910706 0x1f620c6c887115a 0x65604680c30382) (w 0x278c18d818d06e5 0x32e41c983070d4e 0xac455682b30412 0x21444438375055a)))) (q (q (q (w 0x18bc1598820831b 0x1f64330849d130e 0x30c06081950df6 0x21440c6808d0176) (w 0x63600b888706ea 0x46c0bb419586de 0x296465089210c26 0x31cc2d7888718b2)) (q (w 0x1a9c01782e11972 0x37c169831d13c6 0x11743ec819106d6 0x21440c680f51276) (w 0xa9c10482b3002e 0x24456849d16ea 0x6540208033007a 0xa9c03989a119ae))) (q (q (w 0x65424e8b75002e 0x12c41584033915a 0x65424e80331a52 0x1ce5ab802e8067) (w 0x30437d811b893a 0x7da0bbcaaf1a4a 0xa4455686710182 0x22b431d836f1972)) (q (w 0x3d20c6c11b02ee 0x190c01740f58236 0x3d607a818c832b 0xdfc68f88c70c41) (w 0x27644b4893706fa 0x133426586fd0de2 0x148c2c885390912 0x1dc401988f1110e))))))) (q (q (q (q (q (q (w 0x163c209846101be 0x82448688d310a2 0x24ec22f845d11c6 0x10dc02082230f6a) (w 0x6640c882b119ae 0x3d43ec8caf0d76 0x6340bc8b750566 0x5dc45688111206)) (q (w 0x28c46e540338236 0x245c23687eb0b52 0x1c41598771110e 0x230415882ab014e) (w 0x29e1b783750066 0x2fac2e6815d1b95 0x37e0048033023e 0x234a07ac9f9097d))) (q (q (w 0x230407a813301be 0x97c3ec837305a6 0x82442889050c76 0x8c412180f30ee2) (w 0xcc0538ae10012 0x37e1c28cb8814f 0xdbc31d82ab0432 0x113428c88e281e7)) (q (w 0x24c3b881bf08da 0x1a9c64b8943146e 0xa441c989171972 0xcc46080f30566) (w 0x18ec1b787d906ea 0x2f45574093910e 0x3d605e8aac81e7 0x24c07a80f31971)))) (q (q (q (w 0x18ec1b780a70d86 0xac2049c8ad06e6 0x24c01740a7957e 0x18ec06f836e8127) (w 0xb241458cb881bf 0x244c667836b058e 0x112079c8ad1b92 0x198c46989bd0786)) (q (w 0x238c42881bf087e 0x23407f890d0a92 0x2aa437d89af1452 0x3cc1928c970592) (w 0x5e413380331182 0x99c06f40458fb2 0x86c12584c081bf 0x99c06f8093135e))) (q (q (w 0x2cec435828681bf 0x23040bc8917110e 0xcc3b887d901be 0x1bec05e80ad04ce) (w 0x3ce06f806d020a 0x2dd415988bf110d 0x22b404687d9018e 0xdd406f81790066)) (q (w 0x31e13380f306d6 0x2e1a079c0bd0d75 0xcc03680c7008a 0x11606f80f304ce) (w 0x2c00186c31a7d 0x1146e540118022 0x31e21f802e808b 0x249c2e886051711))))) (q (q (q (q (w 0x44c06d40df85d2 0x3c607888bc81e7 0x1f6207aca35005d 0x178c017411b880a) (w 0x6362e8802e82ef 0xba111c5cf005d 0x151401742878ba6 0xa9e361802e8523)) (q (w 0xba155c5c9005d 0x171c01742ad8b9a 0xc1e2f0802e85c3 0xba015c02b005d) (w 0x12540174389891e 0xba6174802e880b 0xba0d1c1a3005d 0x2cac01744379662))) (q (q (w 0x11b656d802e887f 0xba244cb09005d 0x260c017448f9716 0x45e08b802e892b) (w 0xba24ec807005d 0x20ac01744b1970a 0x132e322802e897f 0xba266c757005d)) (q (w 0x2e4401744cf9712 0x13ae5f1802e89a3 0xba210c421005d 0x119c01744ed97a6) (w 0x13ce3fa802e88cf 0xba0b9c173005d 0x2be401744f59bee 0xcb6196802e89f7)))) (q (q (q (w 0xba280cd43005d 0x61401740818102 0x141659c802e830b 0xba140c281005d) (w 0x340c0174515926a 0x1496570802e8a37 0xba294cdcf005d 0x39c01741b5836a)) (q (w 0x9ce139802e81cf 0xba09dc13b005d 0x6ac01740f781ee 0x14ae50e802e8357) (w 0xba0d0c1a1005d 0x8ec01741ef83de 0x1006200802e8477 0xba1f9c3f3005d))) (q (q (w 0x11fc0174217842e 0x1216242802e88ff 0xba05cc0b9005d 0x12640174005800a) (w 0x406080802e8933 0xba01cc039005d 0x10b4017447788ee 0xb7616e802e885b)) (q (w 0xba01dc03b005d 0x37c017452d9742 0xbe071802e81bf 0x26b2071cd670eb9) (w 0x245a297cbad0676 0x5ec1c045338576 0x296c1c98439050a 0x1bf437b896913ca)))))) (q (q (q (q (q (w 0x22ac4088335066e 0x14d615d833b1206 0x160c29ec27b03d9 0xfe435c871503e6) (w 0x1a1c21c85bd086a 0x240c455881114b6 0xdfc0bd44358576 0x198c1c981d50f6a)) (q (w 0x14ec29c84350d5a 0x126c14d82bb0a6a 0xcdc23089e7142e 0x20445528a85066a) (w 0xcec48289031156 0x10a0bdc31504de 0x383c28584d9081e 0x10d60a9848a8087))) (q (q (w 0x39a21cc1a90051 0x1c4c12d83670842 0x632073ca9f16ea 0x122e1b583250c0a) (w 0xdac01982ad170d 0x276447583750676 0x14dc37e896904ce 0x10b419f840c8937)) (q (w 0x1bdc1598a5b0936 0x49c0148537153e 0x10d402e800f0012 0x2f40a984e9044e) (w 0x2402081a5157e 0x5841498612834b 0xd8c1458721006a 0x147407382a50916)))) (q (q (q (w 0x89c10c8abf034a 0x2f4644800f0016 0x39e71d88f0806b 0xd605e80350871) (w 0x6962678dc306dd 0x7ac5688b870645 0x8660cc8035032e 0x472149c4410071)) (q (w 0x5c425e81b30622 0x133c20284e30216 0xa2085c14d05d2 0x47610c80350526) (w 0xd401482e51341 0x47412b80b704ca 0x9a44d040358432 0x235205bc009016e))) (q (q (w 0x3e42dc41719a56 0x7443d640f98b76 0x86666a80da8367 0xa1a12bc3b11c09) (w 0xcec1004105820a 0xa468c8d5f005a 0x216c4bb87bc8403 0xb43d0885d10be)) (q (w 0x3b417b86228527 0x2fe2152c3170636 0xc4600480151806 0xf62191c14d17bd) (w 0x7e40fe822b18a6 0xd9c2cd818c87b3 0x90417c8380885b 0x4d43188457050a))))) (q (q (q (q (w 0x1bf44b48469165e 0xe0637686f714b6 0x89e05e82270561 0x10d62e080c318b9) (w 0x962070c0e103b5 0x2a54482443984f6 0x36c47a82bb041a 0x354423855705a6)) (q (w 0x155418f81bb0a56 0x8140ff8c4b0ab2 0x3563ff88fd0406 0x6ee2698a050bdd) (w 0x32ca0ffc4ef1425 0x12041544203857a 0xedc1d9801702c6 0x1efa102c103092e))) (q (q (w 0x10c436f80db1666 0x13bc2ba89b309a6 0x1f443ea87cb0fb2 0xfc01e823d023e) (w 0x27d404b817a863f 0x284415d820d12fe 0x11840168a131c6e 0x13bc4bb8e5a82f7)) (q (w 0xb40bd8837110e 0x7fc486417b8bfa 0x47c21880db02f6 0x118400e80cd005a) (w 0x2eb40ea829282f7 0x120c2fe817b135a 0xf411e80cd040a 0x40c00b8163007e)))) (q (q (q (w 0x125c1db8427063e 0xdc01f845f0012 0x58c01682a908c2 0x3360818483002e) (w 0x5ee47181ff11a9 0xfc01e823d024d 0x109c08f817b019a 0x117c0048497076e)) (q (w 0xaa42308037007e 0x5c0818163005a 0x162c20840cd8906 0x5640fa83bb00aa) (w 0x6bc1e68587103a 0x5c08183a513ce 0x3341c484df09b6 0x115470a405581aa))) (q (q (w 0x7ac2d3807d0b16 0x58e06a81e703ea 0x1d9446f8a690405 0x290c6fa417b8f92) (w 0x2340e0897f0cc6 0x8342ba868a83ff 0x1eec3e887d50fb2 0x16a4559808d03fe)) (q (w 0x11642d280db08c2 0x58c21180bb00de 0x2fe2037c389074a 0x267a052c0a50522) (w 0x252c4b084230816 0x632062c0d5018a 0x7ac5f085a30c02 0x40c1d280bb03ce))))))))) (q (q (q (q (q (q (q (q (w 0x2ec062806e8177 0x1541c48103023e 0x136c26f8147014a 0x1be1d28017019a) (w 0x2f84052c02b0319 0x1bc22f842303d6 0x137c08183a5028e 0x5ea037c0cd0b1e)) (q (w 0x3205dc3e50bfa 0xb341a6825318e2 0x31606a80bb0842 0xd34129832506d5) (w 0x2ec2cf82ad059a 0x15408f80db018a 0x117c01e823d0062 0xdc09183bb0812))) (q (q (w 0x25741d2838909be 0x40c00b806f02b2 0xc606a80cd09b6 0x29205dc59f1a51) (w 0x32c42c7825105d6 0x117c01e80550176 0x10c406684df006e 0x5c03781590062)) (q (w 0xa406640318206 0x34402340318062 0x191c3248639022a 0xff425680e90cd6) (w 0xc6411f827d05fe 0x2484619816d02d6 0x1b8c4b486570d3e 0x23c426983ff0376)))) (q (q (q (w 0x1fec241811f07c6 0x1e2c43c833911ca 0x131c0af801d1086 0xc8a023c0170206) (w 0xc4023802d0836 0xaa420f84d2808f 0x47c016815f087a 0x15600b81030906)) (q (w 0x1f8435f8c3701b5 0x2e7c5c18bff15a2 0x40c1d2811f0db2 0x136c0188153002e) (w 0xedc24b406f8836 0x11c0378054814b 0x7d40fc8528808f 0x40c1d2842303ee))) (q (q (w 0xc40238143027e 0xdd4194405581aa 0x357c169836f1b96 0x47c001857f10ce) (w 0x109c03b8075002e 0xc40238143014a 0xb2023c0550206 0x47c1de84df09ae)) (q (w 0xcec6af40558906 0x15fc16983191b96 0x1b8c34f811f0006 0x323a02ac01700aa) (w 0x382c17581fd0456 0xa440f38269093a 0xecc51f805502e6 0xe9426f803f092e))))) (q (q (q (q (w 0x15602380170206 0x7ac5f085a70005 0x11c08183a503ce 0x11c02a8b4680df) (w 0x2fc22f40a58062 0x11c01880a500de 0x3541dd403180aa 0x15606a8988808f)) (q (w 0x1e2037c0d51585 0x354141407981aa 0x4e06a8012814b 0x12fa006c0d50019) (w 0x3545f340bb81aa 0x33606a8b80818b 0x582068c0d5095d 0x3545e7410381aa))) (q (q (w 0x51e06a8cc4827f 0x2b2a0afc0d519b9 0x3546c6416181aa 0x5ee06a8cfa82c7) (w 0x81a0ddc0d50a09 0x35412f41f781aa 0x7f606a828883f3 0x2e9a0ffc0d513cd)) (q (w 0x3540d7420381aa 0x81606a8cc6835f 0x2e2058c0d50161 0x35406540b981aa) (w 0x81e06a85008197 0x12d206ac0d50621 0x121c0b6422b8252 0x2242128c42f02d6)))) (q (q (q (w 0x4cc715425f8bf2 0xc47044269911a 0x17f4448427d962e 0x47c38f428390aa) (w 0x17f442a406f80de 0xe7c1cc8a8a8513 0x9a413e88888527 0x28dc1cd8399131e)) (q (w 0x24dc149889b1406 0x2d84464870e8527 0xcec451839f0732 0x9ac6078bb48553) (w 0x4241b086130f82 0x63414980f50962 0x13a42d4846109f6 0x17bc2dc85bd0bb2))) (q (q (w 0x22ac45183970bd6 0x183c1b542938522 0x95416980f5031a 0x1304104890f062e) (w 0x25c452d82930ae6 0x1aac356898b13c6 0x226c14883950d4e 0xaec455833b0552)) (q (w 0x97c44f88a310de 0x88411e425f9036 0x97e12f82828527 0xa4413e84cb0161) (w 0xaa62188b6a8163 0xe435280ff0925 0xe5c14180af0552 0xed2154c25f062a)))))) (q (q (q (q (q (w 0x2bc11d86a51a62 0x71c389825f062a 0xf7405242a98552 0x8ec26586a50182) (w 0xc5438981c7015e 0x3420e3c2a904be 0x1222154c4310182 0x1a941538107820e)) (q (w 0xe5c05782a90072 0xa0c2c7825f062a 0x15d445541c7838e 0x24dc23087230b7a) (w 0x82402085671482 0x2a7c0d489a10566 0x21542fc889f04ce 0xe7c1cc88910bfa))) (q (q (w 0x30c451889b062a 0x2d8445542ff84be 0x9a436f89cb0623 0xe640e382ff0f82) (w 0x71e451889b073e 0x248c3668abb0621 0xe7c1cd8399112a 0x71c44488a31136)) (q (w 0x1b444918894838f 0x7c41028c8e84d3 0xa44133842118e2 0x364412f828303e3) (w 0x13bc45541c7838e 0xe6c1cc84691416 0x222212fc88d073a 0x11840374283802e)))) (q (q (q (w 0x22440d406f8a3a 0x1a943e08387040e 0x55c0a7815501ee 0x71c41c839b0732) (w 0x20c41c4089823e 0xefc669414f838e 0x22ac1cf83991136 0xa440504207911a)) (q (w 0x22416e820705ff 0x71c41c811f029e 0x12146d940899146 0x9141488325030a) (w 0x53e23680490656 0x1a9410283850309 0x8a40a7823b08ce 0x11b4024832b048a))) (q (q (w 0x2260e388390112 0x226c5b082690e19 0xe7c1cd83990112 0x2252044c8a31156) (w 0xa0c451808904be 0x224414481c71072 0xe5408781c08113 0x11a087c96913ca)) (q (w 0x62c0df414f883a 0x1392103c099038f 0x9cc0d0843d02ae 0x67457f425f89d2) (w 0xa5c14342699402 0x5ec386830f0dc2 0xcc4104821d0ace 0xb41e18269023e))))) (q (q (q (q (w 0x14fc148804b0b2a 0x98413a804905ba 0x12e00b80830142 0x5ec187842d0c25) (w 0x2040ab8331043a 0x5c0bc825f0096 0x9cc13a83650092 0x5ea025c0a104c2)) (q (w 0x9d40258acf068e 0x12e050827304c2 0x9ac130815f03cd 0x6a4554823082bf) (w 0x33fa12fc0db0463 0x18ec0fb40cf819e 0x9a61338aa918ea 0x9ac0af82ef065d))) (q (q (w 0x59c1ca415f99da 0x166c247804682cf 0xf5c0f342838b5a 0x47c27480c709ca) (w 0xa6c152831b0bda 0x202447d88a5109a 0xbbc025813a8513 0x18bc144404b8326)) (q (w 0x14cc151868512e2 0x37d420a825505ea 0x1162144c2b5056e 0x2acc14483cf03fe) (w 0xa261d988a50962 0x138c14bc40503cd 0xec402a8b510472 0x139c1e780c68473)))) (q (q (q (w 0xa247064311880a 0x220c188814d0faa 0x167c2cd884d1bea 0x36c1a9823b0326) (w 0x8e43c9847f04ce 0x19620c9c26b114a 0xa263ea825505ea 0xa2401880a51921)) (q (w 0x55c0a980371bea 0xecc13380db023e 0x79c1eb823908fe 0xde452826b0326) (w 0xa2432c808d01a1 0x1e4c12a87d5024a 0x64c0f380370472 0x36c6fa884d114a))) (q (q (w 0x296135847f04ce 0x2dda144c0bf01a1 0x23405582a301a6 0x15c0ed431191da) (w 0x2a1c116808b0486 0x29414483110086 0x36c13082551bea 0x8e423f83b304ce)) (q (w 0xf5c01b84e509d2 0x64c452826b03ce 0x22c07040438762 0x12c0d58d1101d6) (w 0x103c021815f0092 0xf5c01b892d09ca 0x11fc11c819303ce 0x984133826b0762))))))) (q (q (q (q (q (q (w 0x5dc1024037914a 0x2041b282450c26 0x5c0af813b08da 0x2d6a021c261145e) (w 0x74c23d876d01e2 0x12e47688bd01d6 0x12c3ea82f50d05 0x1a6426182f48097)) (q (w 0x954169872106ce 0xb840ba8b4880af 0x15c02584130b42 0xccc42682550c26) (w 0x2041a68883122e 0x10c13380db1bea 0x28bc13580c703ce 0x2134199815e8097))) (q (q (w 0x250c3538c330722 0x36c3ea82f51792 0x1ec444188a504ce 0x2ac6b1876c80af) (w 0x42c0f38153039a 0xdd41c3836500ae 0x99c06d826b04aa 0x22e44188bd114a)) (q (w 0x1042c4804b0889 0x1e943bd81d3009e 0x11ec62a84e912be 0x5ec2ec88ed04ce) (w 0xa6c130861302ee 0x68c0f381530086 0x9ac46f89170116 0x229401b82830102)))) (q (q (q (w 0x2a1c12b8d308087 0x68c0f38043039e 0x184c183804704d6 0x20446f89170116) (w 0x10e45280370506 0x27141c684f718a9 0xdf41bf895108ca 0x11ec02b8d811b8e)) (q (w 0x176445e82550f62 0x8d418380470852 0x984309817702f6 0x1f5413380db05ea) (w 0x245c04588ed0086 0xa0c040888311be 0x257a025c8a5006e 0x27a43a1404f83aa))) (q (q (w 0x13c62a85ed0a26 0x245c12a81671566 0xa6a027c88311da 0x12c027833307e6) (w 0x176402187d505ea 0x20448b808b0c26 0xa0c46f826701b6 0x184a021c8a5006e)) (q (w 0x2d44271404b8056 0x80c274895f05c2 0x9ac2ec830718aa 0x13e4768917114a) (w 0x4045a88b6b03cd 0x15e45284e912be 0x8fc15a80ed0e51 0x14541ca882f0636))))) (q (q (q (q (w 0x1bf437a89690d3e 0x13c02b8c550a6e 0xa6c025851d11da 0x21341358353122e) (w 0x36c0588df51212 0xa0c441801704ce 0x2aca025c58f114a 0x10143cc81e7035e)) (q (w 0xdd41b0832d0912 0x2c46fa88830096 0x229401b8043002e 0x36c13582550b1e) (w 0x7ec10a403784ce 0x343402f825c8087 0x1a7c5ae89d7063a 0x2d52025c08913ca))) (q (q (w 0x147c5af404f94a6 0x63202bc0890a42 0xc14884c113c2 0xc6418d82d30412) (w 0x305a045c62f12e2 0x29651780470172 0x28bc2718749052d 0xef459489b88157)) (q (w 0x8ec27385791c06 0x2ac2748413080a 0x12c420e807d00ee 0xa4424780a50b5a) (w 0xf8405d40ab8052 0x12c403b80ab03ce 0x2941d885ad00fa 0xa41488a2f091e)))) (q (q (q (w 0x15ac15684e680ef 0x6f2052c74907c2 0x2ae04481c118f2 0x13ea05cc5130a6d) (w 0x36dc40040bb82ee 0x9a2070c1dd03c6 0x275c5ae808d02f2 0x340a3873a81d7)) (q (w 0x56c1a2891681e3 0x61421f837502f2 0xbbc08f89b91106 0x5243c981550faa) (w 0xc0248de68203 0xdc14080f0828f 0x52c2368ad5043a 0x51c08080770092))) (q (q (w 0x18141b541019372 0xa44143823304ce 0x22940f2823b080a 0x8c411941478202) (w 0xdcc036807502e6 0x51e080814704d6 0x33d4347809b000d 0x3b417b82b505b2)) (q (w 0x278c495831b054a 0xa6c61989f10d4e 0x8d406d88bd122e 0x66c102811d0512) (w 0xdd41c38383070a 0xdc1b9836b1106 0x40442688fb1012 0x2c004820906a6)))))) (q (q (q (q (q (w 0x10427284e9003a 0x10540448147007a 0x760ff8980800f 0x1bc41c9827f0721) (w 0x197c4a1865b0d4e 0x7417a8bc91b8e 0xb8c3b688ed08f6 0xdd41c387b11b02)) (q (w 0x2024089837101b6 0x1f5446f88a511f6 0x26e0448883078a 0x150c1f7837d1865) (w 0x19f433d86950cd2 0xa8c15b82b504b2 0x2aec34386a70542 0x2f2433086631286))) (q (q (w 0xbd400e809081db 0x36c4848df501da 0x1d43d881a902e6 0x220c04d854d00da) (w 0xdc02c83c50faa 0x10141c486d911be 0x213445288fb1012 0x2461a9858f0202)) (q (w 0x3b43b6801d05e9 0x6a406d8df500ce 0x220c2a6806d0f62 0x237c196809b0536) (w 0x1641e2826b0faa 0x213445288fb1012 0x24241a9858f0202 0x2442c7848880b3)))) (q (q (q (w 0xdca036c007082a 0x36c6fa82f50d42 0x53407f87d50226 0x1b6403680c7023e) (w 0x244264829100b2 0x1660038101082a 0x8f2036c03706e5 0x31a40cd409187c2)) (q (w 0x26e02c800b0012 0x1e4c48b877311d9 0x2ac40108d6881db 0x5940e988ed0eda) (w 0x36c3d8837501da 0x26c08e819106d6 0x164004810111f6 0x224441806d117a))) (q (q (w 0x47c1444021806e 0x1e4c70689f70faa 0x36c55880791bea 0xaa41ee81af0ec6) (w 0x1c02c832d0122 0x220c080884d114a 0x2d243ee88ec800f 0x6bc5e8838908c2)) (q (w 0x269c353834f0eda 0xce418b869d13c6 0x37d43b180790f26 0xaa41ee80db0162) (w 0xb4c441884d114a 0x1384054895a80b3 0xc5a036c45f08b2 0x1c3c34f809b8536))))) (q (q (q (q (w 0x37d403683bd0ace 0x2bc29f82ad01b6 0x5cc70589090ec6 0xba402c81e90846) (w 0x2134452800705a6 0x1e6c580370202 0x352026ca830099 0x3d414885ad091e)) (q (w 0x1184029405983e2 0x11343b682b30f26 0xbd403382a101ae 0x1a9c02688bd0faa) (w 0x1a6c4f18687137a 0xa6c209806b105e 0x2a4c7058013122e 0x37d4441884d18e2))) (q (q (w 0x4e080805901b6 0x1343ea82f515f5 0xc744f186a71106 0x1646fa884d023e) (w 0x4c1568beb0536 0x16414582d301b6 0x8417488a503d2 0x159406c40138202)) (q (w 0xd411881ef00e2 0x22940f480590026 0xdc003802105d2 0x23b2009c1011b16) (w 0x2ac40e9895f1bda 0x245c080884d152a 0x111c417869d134e 0x36c6fa8d8b006e)))) (q (q (q (w 0x245c0808009023a 0x1c01082d31106 0x187a026c0131b16 0x20bc17a869d142a) (w 0x84169810101b6 0x29a029c9170faa 0x245c382ad16e6 0x164029888280b3)) (q (w 0xdc00380210026 0x26a029c04d1b16 0x1ec45e486610c5e 0x37d417a8053070e) (w 0x213446f804d0faa 0x16406d82d30202 0xdc00380210026 0xf404840079b16))) (q (q (w 0x4c003802180ee 0xf6c2b540079b16 0xde0a680768027 0x1e39f800710d1) (w 0x15a01ec20d0455 0x1bc42f6853705ee 0x19844a183eb12e2 0x2d7459289d5163e)) (q (w 0x23ec14d804d8266 0x15a029c917109a 0x17bc29b82f707ea 0x250c4b886f10bda) (w 0x6f44ea8b210cc2 0x166044862880af 0x2862033c08909b9 0x22430a406b8112)))))))) (q (q (q (q (q (w 0x246044861880db 0x142204dc08905f9 0x22453b40a78112 0x35604481888153) (w 0x63a06cc0890781 0x22434840ed8112 0x3be04480ee81ff 0x1c42089c08908e1)) (q (w 0x224255411d8112 0x52604482da828f 0xeaa0a5c0890a0d 0x224011414d8112) (w 0x57e044828c8047 0x10ea000c0890001 0x22412841678112 0x5ac0d385368113))) (q (q (w 0x19844a186530de2 0xce409288e716ca 0x3260cf80c8830b 0xb920bfc1b902fd) (w 0x1124160418984d6 0x64e13c8268831f 0x176c16b806d00d5 0x3dc195406b8632)) (q (w 0x51a07bc04904ea 0x14ec1fb801f0a42 0x269c0b6816b0a6e 0x2c8402f869d0caa) (w 0x51e092880f0632 0x14ec00f818b0111 0x5b40de89670a6e 0x49432a8a15134e)))) (q (q (q (w 0x4543258746803f 0xbdc0b580e9095a 0xfd403580fe8113 0x14ec0c580250a42) (w 0x1bf40de89670a6e 0x22432886571286 0x29ec2f7831b05ee 0x51c00f87410d3a)) (q (w 0x13aa00fc4fd024a 0x99c5fc40258522 0x22628d81e680d7 0x2e5c13884f504d9) (w 0xe8c1d081eb0112 0x3a6139808983ce 0x15c412d82470409 0x118c1d08bf91b46))) (q (q (w 0x79c1d081eb00d6 0xc4a035c0e90112 0x2ea413840898882 0xf0c27889c281d3) (w 0x51e18981e6822b 0x5ae21585750db1 0x1c8c4568b230db1 0x243c438416d9316)) (q (w 0x16a43fe816d0db2 0x83412a81470b42 0xe8c07482730fc2 0x1ac35f81eb03ce) (w 0x5ac456416d81b6 0x168439183af075a 0x23415181471316 0x83412a80e50242))))) (q (q (q (q (w 0xe8c07482730fc2 0x36c03586bf03d6 0x1ae0f3816d1116 0x1ac0f380891355) (w 0xbe41fc871680d7 0x1bc41c983950dda 0x1b40b340898d4e 0x112c226802707da)) (q (w 0x9e10381870a22 0xa1a036c091026d 0x36a072c30f060a 0x24436040e984c6) (w 0x41620281048123 0x7f2090ca691bf9 0x4de15782b10492 0x184c39083310695))) (q (q (w 0x59e0ff845a828f 0x13820b5c38909c1 0x2d406d416d8062 0x31e09e80c6833f) (w 0x139a09ec1ff0101 0x15ba09fc4e5027e 0x25e20d1c2430496 0x96c06d406780ce)) (q (w 0x6ae0118afe834f 0x1bd20edc45101b5 0xf1c39c41e58116 0x3ac06d41e78e86) (w 0x7ee47580da83df 0x2eca0fec26901b5 0x7c406d420781d6 0x8564be88d483e3)))) (q (q (q (w 0x3ae075894508a5 0x641d1806b0b4d 0x10e16380428033 0xe4c1c882c501c5) (w 0x8b650389d68457 0x1662a180590e09 0x47c09980771a69 0x35606a86208463)) (q (w 0x8ce274827d1c71 0x22623480890b79 0x52a11ac2910d69 0x8d406d8dd10c5a) (w 0x1f8c42f846910ce 0x17f40dc885710c2 0x8fe11a80da8473 0x8fa11cc2391c05))) (q (w 0x22c442e886706be 0x1bb211cc2391126 0x1b340de8979004e 0x8c404586610dea) (w 0x20d4147885f08d2 0x17f443087e310da 0x9e70189b90472 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53337727782238280354887999101046743069),(1,1917106),(2,129202213937216),(3,1761392),(6,98967590600839),(8,128655881101459),(9,1040455773300908239),(11,1695927),(12,1058470170333364358),(13,126456119214177),(14,8670924591576965587083),(15,164713282907300581937537245383196120678425),(16,129208120172679),(17,18943588268311194510422012578471624727),(18,8671010161618616500370),(19,8523323605837739991071),(20,1917143),(21,16443367530),(22,1753174),(23,100617461899414),(24,14161666199),(25,932347938948333688),(26,118210050777247),(27,127008022716563),(28,71031550081329411241623686),(29,71032878373021100350234688),(30,93696215596118192817561625),(33,8671005642625088069777),(34,102816082419832),(35,116561924391106),(36,12550856883),(37,8782565635006407006921443971874822),(38,164715609117155299606560010449384571658266),(39,34155733486830477442940945),(41,3691680832047063111296943720226842),(42,977399330331181209),(43,164715609117155299606559870837244756705302),(44,34458297014635613919461382),(45,15704932439),(46,12215115830),(48,747805852612901954708832616486),(49,86748065148960638346387478),(51,4103816254209124950405615668183955343363661896),(52,1058472916629209118),(53,94018043199622),(54,212942008510136900825406062598),(55,66801084579530784232431642),(57,102815746965651),(59,15503909014),(60,968386083359498375),(61,66527500755034),(62,129207784546474),(63,833266547921461338),(64,14832820430),(65,12550856782),(66,1523819),(67,1945617168411000880),(68,560846487607681651636061299331575784505378),(69,15533198908101577072662),(72,1472695771055865862),(73,8486344543255389225080),(77,15089702383366206349318),(80,1917111),(82,1040449723436286087),(83,930967483754975380807849967688),(84,14942074387581001416719),(85,122414291183444772698447894),(87,8486434621845811880075),(88,8671010164368804855982),(89,927841585306673206),(91,8671005642625087955083),(92,1585320401255989275),(93,129208120131765),(98,968387731083485319),(99,1035946125620879507),(100,102256661995547),(101,64987289868598143590998151),(102,121509458231453),(103,569514684466311547505743290383),(104,968387729405624455),(105,13825605713),(106,2028377149487147582856308617043978),(107,2398324455051618361358),(108,4021867640762111950892),(109,1425454),(110,12282405043),(111,15168135315),(112,1612415116274950179),(113,100065222270992),(114,14094377141),(115,8053825565),(116,127007485648942),(117,581888342202947987820316647455),(118,222846737750257574251306500102),(119,68623707732133950399835851584589914146),(120,6899906536868590977159),(121,1058448728715903022),(122,129758144553130),(123,103366643876023),(124,61146921975065661993044060364001869858),(125,4169432588352093814832),(126,931000430673260010152024014902),(127,34456525915544701768908806),(128,14429905008),(129,98968060395688),(130,134154848264339),(131,932342989803642986),(133,968376734893424787),(134,70730646769483255948640303),(135,130872677081342682534764566),(136,12618117929805699014681),(137,14942371661443848871953),(138,31133418915283601272807438),(139,118211795460249),(140,1058459725644046478),(141,711652310518538270),(142,1072086299564922611997169934350),(144,91282385811019997544923183),(145,113813212414094),(147,1884256),(154,1441214007528063023),(155,833264898855452814),(156,837756952133451792),(157,102816619380886),(158,8154429271061766357137),(159,968387732626915470),(163,4787193423856853581080809061007510),(164,2454453846526653377813211638865942),(165,2292159902540341516345447108853791),(166,297135835857889432578000748568),(167,8670924591577570017474),(173,2398346976348290105366),(174,8670987641421523443881),(175,1072086300081508007805330931743),(176,8154433776310325674119),(177,6899893026069574566044),(179,7822351843439410290830),(180,12987210468605815431256),(181,118761685950662),(182,972895730905170071),(183,69521204589650608743833750),(184,6040526935),(185,129208120066218),(187,2007221),(189,98967590625448),(190,87420772114478),(191,102265050619931),(193,1916979),(194,240186966387719739778397323289),(196,129208119943307),(198,16376414386),(199,12323073621712031006734),(201,581891969423525057926897156174),(202,103366643867818),(206,927828391167139870),(207,113809185431598),(208,109413957820551),(209,127006882013353),(210,7158183480145334190214),(211,102815948431406),(212,1058448728514674830),(213,18943588268311194510422012579210027042),(214,819738701105192983),(215,7933054828628583522439),(217,1035915335201243164),(218,1999043),(219,34155733468823776118898735),(221,846779546028277914),(225,1585393527033741392),(226,36574286196931570010882095),(227,1288079523287515147),(228,6973549339143292837902),(229,36574175471421784959868953),(235,8486344547653704138899),(236,96767157788718),(237,127008760717358),(240,837753097937174585),(242,13024441714077078052886),(243,13909110774745033596950),(244,873796743799586950),(245,124804368777350),(246,11142297321521979711530),(247,86446866914381592246206495),(248,129208119943214),(249,14905419600110310195234),(250,873791246241448070),(251,810744151738220686),(252,842272098110136459),(253,96721223748137526451699758),(254,1058448727105191982),(255,954878033860771985),(256,1053908841043558455),(257,8670987644721400709314),(258,98967590600871),(259,708172733762614016875667120150),(264,411078048925822023393198867443441444667426),(265,927843788423544859),(266,102261024088091),(267,1058448729051619497),(268,96722736412686113875361838),(273,16376414418),(275,1040427732599824519),(277,11806735941478715498556),(278,3209985700643714883598),(279,34154552733074675485499430),(280,1040433772195209239),(281,1040445325859037242),(282,1058472919045693615),(283,299615645461855750389538013198),(284,69823066979073346763235359),(285,124259243876499),(286,129208120033446),(294,1585333595798208599),(295,127008761127078),(300,10994736881380184383498),(303,71032878246906565814698030),(311,100066161795102),(314,102816686727303),(318,127008090284239),(320,129205167120557),(325,12550840499),(327,102266795671609),(328,15772475619),(329,1058472919314014343),(330,102816686727334),(333,12214730809),(334,113647513257681569198833694),(339,873801144060690566),(341,16443531443),(342,15235440819),(348,1035941174193946680),(351,1035941171509780551),(357,100616522227758),(358,11879694480),(359,3023159),(362,28110882973792946429837326),(366,124259176767671),(367,8486470661088258408595),(371,945830146903646297),(372,12550824083),(373,837769598330101906),(374,69520835371000020790157359),(376,269902968788146322503121567778),(378,927828392173494287),(381,12215058489),(383,15504007351),(384,36574175471427284128686105),(385,92919940833326),(387,2007253),(389,5571209477225171050546),(390,788217356300263559),(393,1917123),(400,103669853657478479611355161),(402,124807254859944),(403,34155733428288628411514894),(406,14430150834),(415,113256207884352),(422,12416630936),(431,4169319980767008645151),(436,127008760848519),(448,18777373921609268776082294134741942300),(452,14430150867),(455,62569069307998211073687698),(468,828762948495392865),(476,963870386419859479),(482,1058448728715944075),(484,12027664488512367419398),(485,4665464295147507733390974425366575),(489,111229661834623443360555056),(492,4766846632606188583719929528860806),(497,10201276503),(499,36574175493948582075613232),(500,711652308370792478),(504,7932924208287813410846),(509,13577348635934797389872),(512,8486344548204064129174),(513,69520835506150345238380631),(514,14430134419),(515,70730646882074903283318943),(518,1657451112078770224),(522,115),(523,837769589873172507),(528,15168135349),(530,113263389532298),(537,1058448728111824942),(538,69823804974932690222702726),(539,8670843515787550220422),(540,10994750418568285085706),(542,14362542169),(545,1058467422225785007),(551,1945599024791339022),(555,34155991763778153507987503),(561,15705006261),(566,102816619479190),(570,1040455771018674311),(571,118211795427478),(574,63173938059685388611739663),(580,115462613909610),(582,936862532618076299),(583,15168364757),(584,118211795427475),(586,129208187412678),(588,4685796232327918672648607372558470),(590,15168348338),(591,34155733486838173420216342),(592,123323051700608133906350132),(595,87421510336535),(596,8486322012607902048303),(601,34155733486820580630077454),(603,100617059360865),(604,7600878292668978028559),(605,8006323821136346038286),(608,129208187412646),(612,15168323762),(614,972895730905194643),(616,15168086194),(630,129208119910581),(633,124259176693906),(637,134156191064274),(639,129206173704365),(650,127243907094936548807204902),(651,436899197472727065),(653,13087752374),(658,102816619511962),(662,8671010163818981802118),(663,102266795728953),(670,91277921235013572783104045),(672,1058470169058599051),(673,194621209395299),(675,68613440138143526198296711),(700,1523808),(703,15704965174),(706,6825804271210400849968),(708,128108541436054),(725,1855545175393804336),(750,1058459725644292241),(755,124523824041332732282282032),(763,102262097829915),(767,11142342353119804121105),(781,833266547921461360),(791,3449143),(792,1441214007528095791),(794,3547439),(797,102816485294234),(799,819754099772031030),(807,12987471685631076999248),(819,123616354638624696635285538),(835,3481903),(843,2892087),(847,3547447),(849,7711175922554062979094),(856,4169432579004432842800),(861,842260551895662712),(871,2951834876848101343246),(877,118211594469399),(878,85768417288256),(886,1585329197751664719),(889,1771099123350428106766),(896,1058460275534192779),(905,15705358563),(915,3579082724901046706193),(921,1819518578539003956),(945,129206509478058),(961,18438295717155610424459286),(972,2398346971951317467174),(987,1445717610041311280),(988,1035945575864393792),(1005,8560329705972183711912),(1010,837749804301860922),(1014,1053956125748215946),(1034,7600878300365559554063),(1041,5313130711024602046502),(1043,4169432588351825379376),(1061,128655344189494),(1069,963872582959571002),(1075,1917114),(1095,1292595221972615247),(1102,1022417731398590602),(1117,15705161806),(1122,11437733493362508881970),(1159,11142342363015744405542),(1168,1441251946517766192),(1173,11437526296992653131814),(1174,118211527385238),(1179,3383655),(1181,1053956125546889354),(1183,529884280459909142792360173615),(1184,36574175471427285001297968),(1185,3383583),(1192,1771099123350428139534),(1193,126451421356128),(1194,126454038577241),(1195,69518842983037269615321177),(1199,10201464921),(1203,1288059732078305294),(1204,3547457),(1207,2398328957551734112270),(1208,3449209),(1212,1585329197751697487),(1215,1771099121151404851214),(1216,1058460275534078091),(1219,2398346971950243561486),(1221,3383599),(1222,130872972157190267312922638),(1226,13577312604388730871887),(1227,207264452149336),(1228,36574175471427284195803161),(1230,3579064711049407315982),(1233,34155733468823774910734358),(1235,3514721),(1237,102264380407942),(1238,1523832),(1239,1040428282691272873),(1241,12483543070),(1242,4464580488031405129753),(1244,1523824),(1246,3481935),(1247,15436562534),(1248,1035907085978312785),(1260,3579082729848245289008),(1265,3383607),(1266,3547423),(1273,6973639411135840378894),(1274,26296534905579585715617823),(1275,2398324453952576495638),(1279,113647623771502378138214455),(1280,3247018808625449877526),(1281,3383639),(1286,8486322008206566809616),(1288,117659958714422),(1290,3514655),(1291,12214599737),(1295,103366643826827),(1298,7932924192900087103622),(1301,788217356300238987),(1302,842269348257251467),(1304,1062978718233223343),(1305,932341340804694166),(1307,3383631),(1308,34155733468823776722804767),(1309,968388282987126926),(1311,1035945575462789254),(1312,936862535235526815),(1316,8486340029205837258813),(1318,15503745190),(1320,2398328957551734079502),(1322,36574175471427284128694297),(1325,3481969),(1329,4464580488581832212536),(1331,1035877396009836583),(1332,1035927975893524519),(1333,968387732895285383),(1349,13208332681418425950255),(1351,129207784136843),(1355,11806461178466844139537),(1356,111225640025575111036100625),(1357,13872496541113814548536),(1359,1058448728581857422),(1363,1058442130840871051),(1365,2398346976349900914710),(1367,96218677321870),(1369,9664077871),(1372,972895730905194646),(1373,3449191),(1375,118211594215559),(1383,100616656593031),(1384,7637740263871517638790),(1396,2398328961401300058134),(1397,6715263390866586460175),(1401,102265252945936),(1406,36574175471422335386845231),(1408,15938405764483546472462),(1413,62871780463815627778539664),(1415,36574175471427284195876889),(1416,129207784562893),(1417,8670987641422597144714),(1421,7158160946752088260742),(1422,1585333595798167632),(1423,3209985700644520189978),(1424,2066283061724846440470),(1434,31133418919791602235465750),(1435,106397794988027802357981198),(1439,71032767661031459896041606),(1442,26296534923594534450774047),(1447,4169256925423617753102),(1454,1288077325875011610),(1464,2914801762269296582678),(1465,118211594018951),(1468,176478126538832),(1470,15201080974476223193168),(1475,8670987641421523443850),(1479,972895730301067417),(1481,299610809352784943350660063249),(1482,36573585126071831024336951),(1489,127008761258150),(1494,12483739702),(1495,4169432579004432842769),(1498,121509860958346),(1499,14832705692),(1500,2373324208112046637570627813646370),(1501,103366643761299),(1502,968374537145409671),(1509,819738700904136727),(1512,968388282986668167),(1517,571996609764109550677930729494),(1522,8634008580482332352650),(1526,1288072927291629590),(1527,12684951648),(1531,968361341193633882),(1532,8523413684433464967302),(1533,8523413682232025497734),(1540,11031603344631304355874),(1543,69823140860631284177846410),(1546,127008760782983),(1550,963870386017198219),(1552,1035927976296177703),(1553,2398328957001978265617),(1556,1040445877024710791),(1559,837768498281513018),(1561,1441218405574606903),(1562,12617969311018801094687),(1566,927828388952268815),(1570,113261912113209),(1579,842260551895662656),(1584,6862837375893064073265),(1590,121510397894802),(1592,129207784399021),(1593,129207784300717),(1597,716157561896435770),(1599,83569394008153),(1600,102265051127866),(1605,86744892178375571109584952),(1608,65289927304997658451706002),(1610,792729753027223687),(1611,788223404620783751),(1612,34155069282441685553725471),(1614,129758144512139),(1618,15704768542),(1621,58639691477383589835980938),(1625,1771099121151404851217),(1627,113647513365766309310562358),(1633,124806650757288),(1638,13872496542763753201720),(1639,8670843516337842946223),(1644,129205167022126),(1653,7158129427602614665262),(1663,8486430115490425069607),(1667,8486186877128538316823),(1669,1035927977906790439),(1670,11437373169657520111647),(1671,1441187618846277677),(1673,4169432579004432842799),(1676,1917024),(1678,34154552728568326877552662),(1688,118761685377159),(1690,14362820694),(1691,34155364430346315352104985),(1698,571996609764109550677863374870),(1703,15704752156),(1711,1916992),(1712,113256207958097),(1733,1917040),(1739,12483428368),(1741,1523776),(1744,963870381855465495),(1747,86871888846983),(1754,113643491624268673533354039),(1761,7158178969948368552070),(1763,3579078221848289452046),(1765,1917048),(1766,15705358438),(1768,7600896314764337471503),(1771,12483493912),(1777,15704719384),(1778,12987435631543679942720),(1782,1585352838258368600),(1783,837753100084912186),(1786,1035927977369919527),(1788,1585380328733417564),(1789,927820694115704847),(1791,436896996905967641),(1793,13825949774),(1797,1058470170803527819),(1798,2398324453952576544793),(1804,1040455771018895529),(1809,927820696128970767),(1810,702640713217318928),(1815,7158178974346951868550),(1816,1040455771018821678),(1818,1040432681274703918),(1819,14362214489),(1820,117660227149882),(1822,13208765039629923311714),(1823,1058442681200550027),(1825,569498362639491122309402132527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576215 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x198461983590379 0xcec118808b0d56 0x9c42e88e31082 0x9f2013c9b90472) (w 0x293411a40138026 0x5c0134235844a 0x15c37a80b88473 0x217c11982310116)) (q (w 0x21844368835051e 0x17f420a8239004e 0x1aac1ac8c3280af 0x5c4645808b037a) (w 0x8c446a80131a6a 0xcec46f885d0522 0x15c420886711c6 0x4e6cd80270472))) (q (q (w 0x81412a85af01e9 0x13b4104821f121e 0x15e0888780804f 0x1abc00089a71639) (w 0x1c8c044400188d2 0x1aaa044c6a71a1e 0x15444ca40b98116 0x4bc0e0421f8a9e)) (q (w 0x77448788088463 0x131418482ea8467 0x13e162804e8473 0xfec2de828505e1) (w 0x15d41a08343071a 0x1e343bb878f047f 0x1dfa121c3450f26 0x2c3c0eacd9703aa)))) (q (q (q (w 0x5c42c84690e4e 0x26aa122c9bf135a 0x2f4400e8503099a 0x219c04080cd027a) (w 0x13c0ea401d822e 0x91441a828f003e 0x17dc3f188610192 0x5fc42e85130a32)) (q (w 0x32642f8013135a 0x2dcc2d7838b028d 0x375c09b807f0692 0x2ef4587832f01ba) (w 0x6c6b084b702ae 0x2041af80db042a 0x219c0dc80170426 0x4c4df89ad02fe))) (q (q (w 0x139203fc5fd11be 0x1c1427485431c7a 0x24dc4b8809b0bde 0x1a9c355811f025e) (w 0x105c2978c331556 0x105446f857500fe 0x4c4df89ad010a 0x17f43fb835906ba)) (q (w 0x36842978aaa80ff 0x35840d5409b882e 0x84c1e1821502e2 0x1fc69a809b002e) (w 0x17f41ae83590fee 0x4c0dc89bf0192 0x55c00d407f882a 0x326378824c8137))))) (q (q (q (q (w 0x6e46e882d50295 0x216423487e310c2 0x1ac40568c60819b 0x12dc1998347026e) (w 0x51406680db0752 0x6c2348b0f0efe 0x21942ba801710b2 0x21744368869024e)) (q (w 0x30bc0bb8612827b 0x1f940658c950b5a 0x19a065c0431c7e 0x13dc27c8a5b134e) (w 0x30cc53186ad0d5e 0x32a033c4690aea 0x132040c081018e 0x204026cd351c72))) (q (q (w 0xb146cb806706ea 0x1dfc35880db0566 0x21841808469019a 0x20d4042886710ba) (w 0x21b44348575027a 0x206093885910ca 0x1dfc6f78185003d 0x7e43687e310c2)) (q (w 0x2cfa063c479175d 0xe24248816100de 0x742988bb7091e 0x11a00ec05510ce) (w 0x8e2037c1ff1476 0xe24183832d0922 0x2d402a801d00de 0x1aaa00ec8670bba)))) (q (q (q (w 0x83409a806f8a2a 0x31c6cb801d01b6 0x7c026801d8aea 0x2174436886110ae) (w 0x21a40408127106a 0x1fc432813d051e 0x34c200fc013082a 0x4da026c08d0976)) (q (w 0xcc2040c3a9096e 0x13425b808101ba 0x49c00d809b08d2 0x380c080835f01b6) (w 0x8c500404d802e 0xf0c09381711ac2 0x5c701804d1a6a 0x8e2fe87f7137e))) (q (q (w 0x12941bb8bb91371 0x1ec2f78c330bd6 0x19844a189710d4e 0x1fdc4d681bf12de) (w 0x2c82026c5fd11ae 0xddc1bc82c301aa 0x358403386b106aa 0x15d42fe88d70fee)) (q (w 0x380c04c89b9024e 0x14bc02689ad010a 0x4c4df8023175a 0x13620a807f003e) (w 0x6b463f81e70bdd 0x2eb42fe8893003a 0x764d685750a5e 0x49a040c78302b5)))))) (q (q (q (q (q (w 0x368401189bf003a 0x14bc02689b90102 0x7c2fe8023175a 0x7603f84150026) (w 0x53a00fc0ad01b5 0x2ae40234023879e 0x746cd404d80aa 0xcdc1618394803b)) (q (w 0x20604f823080ff 0x162042c2210409 0x2441e4405983c6 0x246099812f0256) (w 0xc7418d82f301fd 0x17e02f820d013a 0xf3c02a816d0099 0x2c44247804d808e))) (q (q (w 0x6f402f81c08133 0x17ba04dc9e50d3e 0x5400c409f867a 0x1a7c01e4015801e) (w 0x5a46f640198dc6 0x13a413e8954815b 0xaf410682a0816b 0x1ec43a887ad012a)) (q (w 0xf0c0d540cb8f4e 0x1dfc04f886c819b 0x3560f58bfa813f 0x36a060c0c101b5) (w 0x99406d40bd817a 0x40611280da81ff 0x36a061c0c301b5 0xb2406d412f8436)))) (q (q (q (w 0x51614c82cc827b 0x36a0a3caa701b5 0xa64585414f955e 0x56e14c87da82af) (w 0x36a0b0ca3101b5 0x31406d416d8a8e 0x5c65f280da818b 0x36a0bbc29917f1)) (q (w 0x2e1c06d417f935e 0x6a60d480da830b 0x36a0d5ca3301b5 0x290406d41ad9956) (w 0x78e14c847c83ab 0x75a0f3c54101b5 0x28ac06d41d78532 0x84e71f80da83ff))) (q (q (w 0x36a10aca2d01b5 0x110c06d41bb8376 0x89614c82de8437 0x36a0fbc1f701b5) (w 0x325c06d41f983f2 0x8e663980da8463 0x36a122cccf01b5 0xc3406d4247953e)) (q (w 0x5760ae80da8493 0x36a125c38f01b5 0xa642004251992a 0x64e0c980da84af) (w 0x126210bc21701b5 0x101c06d425b8532 0x5be14c816e84bb 0x36a01cc03901b5))))) (q (q (q (q (w 0xa6420140af815e 0x24e04980da84c3 0x36a022c04501b5 0x10d406d40338066) (w 0x9966e180da84c7 0x36a0d2c1a501b5 0x89c06d40b7816e 0x99e56880da844f)) (q (w 0x2c201ac03501b5 0x43c06d40b18532 0x4de09b80da821f 0x36a075c0eb01b5) (w 0x8d406d40438086 0x561d3801481b7 0x27a00ec01d1365 0x74c6408def132e))) (q (q (w 0x31c3ad885f03a2 0xc54147885310be 0x74432886d0aea 0x4140d5409f90d2) (w 0x3145fb802b04ce 0x7443d540c58b1e 0x298c063837b1b2e 0x13bc2fe833b0aea)) (q (w 0x31401689bf11be 0x2dc6cd809f0bfa 0x316093801d062a 0x26fc082c5750a29) (w 0x4d4355831514d2 0x27c2fe89b90676 0x27e4d680c51b36 0x15d46eb80c715e5)))) (q (q (q (w 0xcec70189bf14aa 0x27e00e809f1b36 0x3160698baf0ecd 0x26b44dc809f024d) (w 0x8d627780cc813f 0x132133c3bd0db5 0x99c545426988ee 0x8344f189370636)) (q (w 0x15e3dc805684cf 0x351203cc3dd00f1 0x946f7877f09be 0x1dc01b811f0286) (w 0xa440098069062a 0x9b6436809f082a 0x257c18d82cf0b71 0x82415985a90ae6))) (q (q (w 0x79c64e849517b6 0x35417d84df028e 0xdc08f8143004a 0x76c18a851b00ee) (w 0x4c20a80690522 0x74c60e4025813e 0xf6454782d103fe 0x2ec268810903d2)) (q (w 0x8e4131812f040a 0x26b205dc29103b6 0x4c03480bb004a 0x105418a809f0a36) (w 0x1c0408481f4804b 0x56c27d818d1852 0x21642b985d908c2 0x6dc6da85ed0a76))))))) (q (q (q (q (q (q (w 0xb471c8971134e 0x4d413686ab0d5e 0x214c147886910be 0xc5428d801300d2) (w 0x27c20a8291004a 0x1dc01b825a8177 0x1e62084c2910042 0xaec117835506b6)) (q (w 0x25c44ff84c0828f 0x4d40a386ab0412 0x366c19d89b90af2 0x1a40128109005a) (w 0xc5404f84150026 0x5ca009c9ad0176 0x6dc42c40259626 0x16a407c409f90d2))) (q (q (w 0x3e60ef82328177 0x28fa009c01310cd 0x2eb2084c93b0fda 0x5e00b81478026) (w 0x56e476893f11d1 0x6d40f581e90319 0x6d6230870082e7 0x2fe05f815301a1)) (q (w 0x4da068c98d089d 0x2f40d6833101ba 0x2c00782cb02a2 0x2e00d80098012) (w 0x219a007c147003a 0x3e007814701b6 0x13a4199816f065d 0x375c22b8d13159e)))) (q (q (q (w 0x26b42348b0f0aea 0x366c00b8e03137e 0x740a381550036 0x284406640db801e) (w 0x1f7c41e80b31092 0x105400b8013106a 0x221a06ec0db1a6a 0x21cc19f887f046a)) (q (w 0x4de00b88530fce 0x15d40e980d308ad 0x230417688b909de 0x21942ba845682a7) (w 0x388a0b7c86d10b6 0x6b6277843d03a6 0x33422b85751021 0x5441e180d1035a))) (q (q (w 0x90a066c4690576 0x296c3188a49039e 0x1bf437b81b712d2 0x24340e184ef0bf6) (w 0x54c234816f019a 0x3c20a801b026e 0x37406d8d35002e 0x55403b40cd803a)) (q (w 0x346066801d028e 0x18c41048357121d 0x212c4c589690982 0x115c2f386fd0ae6) (w 0x2cc50888510dda 0x5c0098835107a 0x366c15d80d1019a 0x5c70140db801e))))) (q (q (q (q (w 0x263404a813881bb 0x27c0f08b1d0dfa 0x34d400b886d10b6 0x374234801d0576) (w 0x3c0688d9b01b6 0x179c4088088813f 0x9c296408988d2 0x219c00b829108ea)) (q (w 0x157404f80891316 0x366c06d80dd0576 0x5e00780cd01a2 0xbe41bc83570421) (w 0x25a431a863101f2 0x115c0f086fd0a9e 0x5041f181b70dda 0x36c06e8469002e))) (q (q (w 0x3342ae801d0026 0x366c15d80d11a6a 0x3e2bc89b9001e 0x3ac467401386a6) (w 0x213400387d50536 0xa2c0074017801e 0x9e135800e803b 0x3a044ccd9001d)) (q (w 0x664007409f854e 0x3461b3800e819b 0x3a06dc363001d 0x65c00740dd8322) (w 0x3e61b5800e81d7 0x3a09bc36f001d 0xe1c007413986da 0x5461b9800e828f)))) (q (q (q (w 0x3a0a9c01304b1 0x69c00740498092 0x3fe07f800e82df 0x3a0c8c2e9001d) (w 0xe14007419786c2 0x69e50f800e8333 0x3a0d6c437001d 0x58400741c388da)) (q (w 0x5b60b6800e82c3 0x3a039c073001d 0x4c63d41e19776 0x7d662b800e83cf) (w 0x3a0c2c185001d 0x65400741a98352 0x7fe14a800e832b 0x3a030c01300c1))) (q (q (w 0x4c07642118842 0x75e0eb800e81db 0x3a10ac215001d 0x7ec00742358d76) (w 0x6ee0dd800e83f7 0x3a10dc21b001d 0x149400742399c16 0x58e0b1800e8487)) (q (w 0x3a12cc3c5001d 0x7e400740f381e6 0x916122800e83f3 0x3a12dc433001d) (w 0x20c00742198432 0x98e192800e8107 0x3a135cc71001d 0x4ec0074247848e)))))) (q (q (q (q (q (w 0x9b600983208277 0x3a0d0c1a1001d 0x118c007415d82ba 0x8ee11d800e84e3) (w 0x3a12bc257001d 0x85c00741938326 0x6260c4800e842f 0x3a01cc039001d)) (q (w 0xb7400740af815e 0x46008800e84e7 0x3a06fc0df001d 0x18ec00740938126) (w 0x116022800e84f3 0x3a13ec281001d 0x9d400740338066 0x996132800e84eb))) (q (q (w 0x10e213fc0130701 0x69400742818026 0x42e085800e834b 0x3a01ac035001d) (w 0x38bc00741f183e2 0x97e12f800e8507 0x12a0fec1fd001d 0x7bc007404b8026)) (q (w 0x3c6078800e83df 0x3a07bc0f7001d 0x4c02f400f840e 0x4e009809a80bf) (w 0x94204dc14f03ed 0x10449d41f7827a 0x36d40878742840f 0xb42ba83030266)))) (q (q (q (w 0x3734132817b0676 0x15fc6af8ca50052 0x5bc00882711b16 0x34640448dcb0112) (w 0xc0c102410f8112 0x5440f4824b0332 0x43c0398279026e 0x4cc59a4205815e)) (q (w 0x3734234802d09de 0x32946e588bb0052 0x2241028d8b0afe 0x8aa128c0891a32) (w 0x1417380d316f2 0x58403881e9003e 0x7f40ae82ad0c12 0x2d14016400586ea))) (q (q (w 0x357c65280290676 0x5c441401f8afe 0x81400f8005002f 0xb4c1ba80730126) (w 0x9e40a3816302a2 0x1612881370332 0x4f468c82130071 0x254c43c80c50462)) (q (w 0x58c00288ed142e 0x9e409b81470332 0x22d2002c20504a2 0x344001401f843e) (w 0x92c060820680e3 0x24e07c81e1013e 0x16bc15581b10c25 0x3e400e810304d6))))) (q (q (q (q (w 0x97c12d8da7028e 0x5760bc81bf011a 0x3e40a381070335 0x11842f3840c820f) (w 0x30402082b308ba 0x64404f824b19d6 0x198c4a18a5b020e 0x26a020c033015e)) (q (w 0x67c0218107003a 0x1efc2ba80c70ea6 0x1040ae87d104de 0x5c2c78033015e) (w 0xa020c005021e 0x14020809301b6 0x612020c10f015e 0xab407c4093951e))) (q (q (w 0x97c12d8abf04c6 0x7bc046802d0352 0x379204dc089037e 0xdd40a38c330dba) (w 0x1d410d84248183 0xf4c2d481610c26 0x91407c82b30556 0x296c35386f10182)) (q (w 0x5e404d86631286 0x3e203ac0930112 0x10c131863f003a 0x22404684b904b6) (w 0x6fc287888e8087 0x210441e80430d9e 0x24c0bc80750166 0xdd415982448087)))) (q (q (q (w 0x1efc2ba80670d62 0x1f143e8819d04de 0x163c02187bb0f9a 0x147c0a64043802e) (w 0x14e429d813307f2 0x1bc4169831d0ac6 0x3e42d5862f1576 0xacc33089431c1a)) (q (w 0x26c234820904c6 0x238c0d4825b048e 0x243442888871182 0x10c48187d9008a) (w 0x14fc0448179002e 0x5e02080050126 0xb4c19d8b1f0059 0x357c2bf8ca50052))) (q (q (w 0x5c020cdcb0006 0x16093800502f2 0xb4c12589e31189 0x7ec07c81e10d4e) (w 0x98c04940178676 0x90c10b81950892 0x28400280890106 0x2f40fe4005800a)) (q (w 0x86201cc0b70072 0x118420640438676 0x2dc061819303aa 0x25a452d80430892) (w 0xd432786fd0dee 0x3ac67582b300ba 0x118404480330072 0x2dc061819303aa)))))))) (q (q (q (q (q (q (q (w 0x21e2021c0050892 0x53c0218bef002e 0x1402e80c30066 0x2ed430940178112) (w 0xaac66185af09fe 0x96c13180f9003a 0x5c04981eb017a 0x2dc01c80eb19d6)) (q (w 0x6aa00bc0050112 0x974084803f00e2 0xd406180af02e2 0x442019c017000a) (w 0xc2c10a403984da 0x9240d2809f06ea 0x384333404385a6 0x24dc1ca892b0942))) (q (q (w 0x154c4b4869f1406 0x1bf4378837f06fa 0xb4c1268b950402 0xf0c6af833b0006) (w 0x2df2022c4ef1b9a 0x149c23587f701de 0x74c0228e250a46 0x378c02180dd1a9e)) (q (w 0xcec1e184ef0072 0x15fc45d8dcd1b96 0xd401680031abe 0x1400b8033082a) (w 0xa0a00bc0171a32 0x7f407980bd02fa 0xcc00481e68067 0x5c002800b0142)))) (q (q (q (w 0x12c0408c44800b 0x26099869f1a1a 0x5ea005c1790081 0x5e0b7826503ee) (w 0x221a019c0fd1099 0x3cc001403580ae 0xf840d181d88083 0xcec0f24043814a)) (q (w 0x357c2bf8133163a 0x34c68c8ca51b96 0x10c0028045805a 0x6440dd80e9002e) (w 0x3fc0cb809f003a 0x5e02080050112 0x10e00b8199026d 0x92c09e80290089))) (q (q (w 0x7c4039817f025e 0x10400e80430206 0x99200bc017000a 0x2c00b40418022) (w 0x38d2005c00503e2 0x404718824f1c32 0x2e002800b05fe 0x7340b6803f0345)) (q (w 0x5ec02080bd03b6 0x2c002808902de 0x1cc0fc80d4802f 0x2c0028017044e) (w 0x5c0f88270802f 0x1c41134017800a 0x33407581f101aa 0x160058005002e))))) (q (q (q (q (w 0x243c14f81ed019d 0x1cb411f400b8576 0x23cc00088e8802f 0x82c095806501da) (w 0x29444b78cff041a 0x77c19d8135169e 0x182000c0050576 0xa0201fc2771812)) (q (w 0x18c2020c27b1812 0xaec03f890f007e 0xfc02087b6807f 0x1f9a021c2bb121e) (w 0x2c72022c1df0466 0x19fc0a9404b867e 0x1860ad88f080af 0x21e2032c4230471))) (q (q (w 0xf540bb40678036 0x562038c0050522 0x1ce14880770476 0x46c63f80a3166d) (w 0x49c1768469036e 0x1a9c3578a37134e 0x1cc03ac2b9026a 0x1ce00382fb000a)) (q (w 0x14039802100e9 0x702039c00705f6 0x1b8c4f28009102a 0x5dc10483bd09aa) (w 0x1414880690a5a 0x8b2004c02d082a 0x1f5417a884d1bea 0xae425482ed036e)))) (q (q (q (w 0x17bc460407585f6 0x280c4f2873917da 0x15cc1de84d50dc6 0x3411084c1047a) (w 0x1a4004821104d6 0xee421e80750522 0x10540028073005a 0xda423a400985f6)) (q (w 0xa440c480df01aa 0xae4199827480e7 0x46c0db406780ce 0x5e412140758f96) (w 0x28c64c896f04aa 0x1415d808300ea 0x3dc05181c880eb 0x1d419983e904ae))) (q (q (w 0x1d604180050576 0x1e4c46781151211 0x1c3ea82f511da 0x20c002806700ea) (w 0x47c0bc813a80cf 0x20c0028bed037e 0x1d604180050146 0x26004807300cd)) (q (w 0xbe452d80bb01e9 0x198c0ee825504ee 0x2fb45b886f3130e 0x1415d855d0146) (w 0x3c045866080cf 0x1a441b8873110e 0x22c426400f882a 0x294433082bb122e)))))) (q (q (q (q (q (w 0x1fe00280a317da 0x20f446080b90269 0x14007807f117a 0xd2007c41500d2) (w 0x663c0887f0032 0x35a01ac1831a39 0x357a03fc0a30306 0x1fc6f140818012)) (q (w 0x20445d857f000a 0x1fe0048ca50012 0xa84199820903fd 0x1a9c00282bb026a) (w 0x28c33189430d0e 0x206041800500ea 0x2600480a100fd 0xdc010818901a9))) (q (q (w 0x1fe00482b9006f 0x12a044c2fb0052 0x64443887903ca 0xb45e582fb110e) (w 0x6641b80050112 0x554195833300fd 0x12e00c80490012 0x227419583330571)) (q (w 0x96402582730522 0x28400c80490012 0x2344f940198032 0x140e6813902a2) (w 0x36429e88508097 0x255425183f912ae 0x11a40db83d30d62 0x1a9c4c582bb1bf2)))) (q (q (q (w 0x1abc4d386ad14b6 0x254c28a407f826a 0x210c61088e911e2 0x1fc1764089800a) (w 0x1aac2c780370112 0x240028007026a 0x92045c2fb0032 0xda40e684f301a2)) (q (w 0x62406f80d5182a 0xe448b40258522 0x1fc4268793057e 0x14254841505da) (w 0x163c00c8009004a 0xe6045802d05f6 0x4a401a407f8052 0x22e3c58843006b))) (q (q (w 0x6dc3c280351079 0xb421e8d8b0116 0x1401c82fb00fe 0xb4c69b40358032) (w 0xe602d8d8b1bc6 0x3c44c58255121d 0x4d4104821d0d4e 0x8940038a250386)) (q (w 0x6e4002815507e2 0x1cc13e804904b2 0x166c636861280b7 0x3c4131830f01ca) (w 0xcac0eb821d06a2 0x18444e801b0386 0x9f4039805b04e6 0x64004800504b2))))) (q (q (q (q (w 0xd405080350092 0x221c27e8a9a8013 0x494009874305f6 0x1e0441b887f10f2) (w 0x112404180b10f7e 0x660048005082a 0xd62f68ccd0169 0x6bc27284e90159)) (q (w 0x259c428405b87ba 0xa7401a808d0f2e 0xf3c2ec8031027e 0x2c4101818d0992) (w 0xcb42248083000a 0xa7c0468a6a806b 0x69c12a859f00d6 0x1692030c00501f2))) (q (q (w 0x16c0b98423004e 0x101403081470c12 0xcb401a84890062 0xd62c7802b000e) (w 0x99c18c8d070fa1 0xab464884e9196e 0xb4c4f180050a7e 0x514129405b8322)) (q (w 0x1440d7858902ae 0x40c01883cf125a 0x9ac1118203013e 0x7402d848f00ca) (w 0x2244d3802b006a 0x1abc4a1898b12e2 0xaec49086a70d56 0x2c4003858f0032)))) (q (q (q (w 0x20c1a682fb000a 0x117200cc0090892 0x21e200ec45b0046 0x8e3df87811bfe) (w 0x2140bb402b805a 0x9ac10183d11746 0x1414884d1093a 0x299a018c4490106)) (q (w 0xcc29b831b0a1a 0x280c4b889a709a6 0x1a9c35586af13c6 0x1ec4da4033805a) (w 0x245c4848df50a2e 0x4d43ea884d0f26 0xee401684a90066 0xf7c1494035887a))) (q (q (w 0x194135809f0206 0xc614880310422 0x1401582fb0069 0x2401884490106) (w 0x72c44340198032 0x1e0441b888310fe 0xd600c80288057 0x2134421814910a1)) (q (w 0x105400288450efa 0xee401680230072 0x20c01a8019000a 0x357a00cc0090892) (w 0x12011c0090062 0x8c014802d0072 0x20c00c805d0062 0x390a011c0090892))))))) (q (q (q (q (q (q (w 0x13f44cc810b036a 0xb405f887903ea 0x64002802b1106 0x1e04224808305f6) (w 0x24011887f110e 0x234253402b9abe 0x342c11a8b4f13ee 0x148c0d940358576)) (q (w 0x2bf429b89c111b6 0x269c01a84fd0a76 0xd600281350d5e 0x1e5c3c7820d0209) (w 0x4d409386ab006a 0x640028007017e 0x112404182fb0046 0x37b201ac0090056))) (q (q (w 0x245c0e8803d0d2e 0x248409a8ab31212 0xac17d81290066 0x8c254843d0032) (w 0x20c01a802d000a 0x1e3a019c0090892 0xcc3cb879315fa 0xbec0118005087a)) (q (w 0xac00484490106 0x20c00c805d006a 0x2672004c0090892 0x12ca00cca390a32) (w 0xcd401f4023812a 0x13bc57e402b8d4e 0xd602f8b5c8067 0x1054002894313c6)))) (q (q (q (w 0x285401a40398266 0x1434286890c5e 0xc9a01ac133082a 0x47c01ec49f0a1e) (w 0x268a01fc00500ee 0xfc016813309de 0x1a40028c3d10e6 0x21dc0188837082a)) (q (w 0xfe43c8883110e 0x354023802700f9 0x8411d848f00e2 0xcec03340218522) (w 0x1a4099800f188a 0x840168031082a 0x2cc6e3827e808f 0x20f442088151422))) (q (q (w 0x11c3ef88451086 0xfc20a8069000a 0x3a01fc0210062 0xfc426829b0266) (w 0x1a40188021005a 0x13a400c400f882a 0xef401e811f09ca 0x30f4439833f046e)) (q (w 0x9a408c875c8033 0x4c391811f1532 0x14fc2b1870f126e 0x2400c80990076) (w 0x105443f820d0aea 0x14341264019800a 0x4c37186fd186a 0x64016813309de))))) (q (q (q (q (w 0x21e4443887f10ee 0x3c0028415106e 0x342c5b888c08033 0x278c67f831a8043) (w 0x4d452886a70146 0x8615d80210676 0xef402a816b0099 0x1dc404685670232)) (q (w 0x4c659897f0e1e 0x24002890d1a16 0xcb40264013882a 0xc6450682d30232) (w 0x1a9c04689e30636 0xcec09a8c2314a2 0x8404c853f0026 0x4e00282bb0012))) (q (q (w 0x11a40af8b010295 0x23c447188c10146 0x8615d89031022 0x1445880a30001) (w 0x33fc289814a8003 0x7c15d8b4f12de 0x7e09a86ad14b6 0x7c04b80a900ad)) (q (w 0x2c1e9827b0002 0x262c0448a5b008a 0x4d435386ab0d5a 0x1415d80210676) (w 0x24404681c68003 0x158c1de85770246 0x1a2455d8a150ace 0x342c47181ed0d0a)))) (q (q (q (w 0x2e224890d1022 0x17fc04681671419 0x1a9c4c5890f053e 0x954005833b026a) (w 0x9a429f8763083a 0x4ac23b80010132 0x163c0048013023e 0x1400c82bb001e)) (q (w 0xe401a802a8003 0x2044685897f13ea 0x1415d8903121a 0x144c126400b8266) (w 0x269c5ae88e911b6 0x1a9c35789430072 0x2c19d813514a2 0x163c000802d0266))) (q (q (w 0x1400c82bb001e 0x2cc0af80868003 0x21143ef82bb107a 0x294400b89868017) (w 0x1a8a009c2bb023a 0x1e7c4c081810a46 0xc1c08b849102e6 0x5e0048079009a)) (q (w 0x16400fc28507cd 0x61c0f983bd13b2 0x6f4055845d0a26 0x18c1a1834108c2) (w 0xb45088afd08ae 0x2bac04b8119002e 0x1054009808d013a 0x1f7c00282bb0b1e)))))) (q (q (q (q (q (w 0x21442ba8843108a 0x158c107806c8027 0x2544387818b030e 0x240b28005023a) (w 0x2340f1801c802f 0x14fc3b18255002e 0x131c04c847704d2 0x21143ef8009000a)) (q (w 0x29a00bc11f1092 0x1bf43a1824d0a3e 0x7cc1de801e803b 0x25c054845d00b2) (w 0x25a408e8631011a 0x1184239846f003a 0x2bf422b83430682 0xb4508812d0262))) (q (q (w 0x15d40058013002e 0x210c420884910a2 0xaec00087df108a 0x142c784150032) (w 0x15d40374001801e 0x1f443ec8135041a 0x43df87bb04de 0x322000c005001e)) (q (w 0x14c11685130072 0xa6c4848df5005a 0x245c71b88df11da 0x10543ea8007109a) (w 0x60078001000a 0x21e443b833f166d 0x1405184490102 0x1bc433189bd0106)))) (q (q (q (w 0x6a005c0751286 0x24476861b04ea 0x15d42c28274801f 0x1f640ce82bb0036) (w 0x2c3df87cb0fa2 0x112413e8073001e 0x600280010106 0x2e44185751045)) (q (w 0x2ba2007c0011abd 0xaec01682d30266 0x362c01480030676 0x4002800f1b96) (w 0x465280010afe 0x3c00080a0801f 0xc401b80248003 0x1234607400f8002))) (q (q (w 0x22ec4d38b1d08c2 0x4d40db811f0d5e 0xcec27782bb15d2 0x15fc6e58d8b005a) (w 0x440028d190052 0x46af800305a6 0x74c004400f801e 0x83400540118002)) (q (w 0x20dc43f888710e6 0x10420c818e8017 0xf4c622824105f2 0x4d40228121053e) (w 0x18d451b8a5b0726 0x1bc437b854f12d2 0x2acc0b488270dfa 0x312009c00b01a6))))) (q (q (q (q (w 0x8a00bca1712a6 0x1ed447187710a46 0x22e200ccd0b1182 0x15d429189a712f2) (w 0x4d435880cb0d5e 0x6e2f3898b0676 0x1e7c42485231281 0x262c090801b107a)) (q (w 0x1c00b80190bce 0x2acc0008009039e 0x14007800b01a6 0x15d400d8848800f) (w 0x13bc00988271bf6 0x34c559858f0032 0x1c01682610016 0x2e0078011000a))) (q (q (w 0xf2a009c1cf0011 0x34c003802d0016 0x3c00280111566 0x3ea003c0010026) (w 0x1d742ba84790dba 0x21e443f88871106 0x12a005c0051566 0x9c0d681eb01d6)) (q (w 0x26405f82690ec6 0x10a00bc0090286 0x1bf412083350c6a 0x14e402780fb011e) (w 0x1ed43b880e70966 0x214448188111a16 0x212454b87688033 0x209c37e857512d2)))) (q (q (q (w 0x6600c84ef163a 0x11e43b880e30065 0x6655980191382 0x129417b81130e65) (w 0x71457e822f0d62 0x254c3b388e91842 0x239442188f1142e 0xb42c784150032)) (q (w 0x2acc009800b002e 0x1c00780050022 0x148c5c940198002 0x38dc3b689170f62) (w 0x6446f884d11da 0x44559800b002e 0x4c0078005000e 0x43400140078002))) (q (q (w 0x1c0088ab31abe 0x1c4a001c00f000a 0x5d45c7827304fa 0x2c6c00681a10452) (w 0xbc06680eb0692 0x5040e1813b0656 0x2400080030092 0x418980150003)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h61 h80 h95 h109 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4005,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z910 82),(R u98 Z1827 98),(R u128 (R u126 Z3214 126) 128)⟩,⟨⟨(R Z272 u2 2),(R Z4074 u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1089 18),(R (R Z2063 u112 112) u120 120),Z3525⟩,⟨⟨(R u65 Z446 65),Z4148,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1308 18),Z2253,Z3769⟩,⟨Z622,(R Z1525 u62 62),Z2670,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,Z953,Z1888,Z3323⟩,⟨⟨Z319,Z4094,Z319,Z319⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3601⟩,⟨Z513,Z1370,Z2331,Z3823⟩,⟨Z678,(R u98 (R u65 Z1689 65) 98),(R (R Z2747 u119 119) u125 125),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u98 Z1943 98),Z3395⟩,⟨⟨Z345,(R Z4112 u124 124),Z345,Z345⟩,Z1199,(R u98 Z2161 98),Z3644⟩,⟨Z544,Z1407,Z2511,Z3863⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1754,(R u61 Z2917 61),Z3967⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,Z2011,Z3463⟩,⟨⟨Z402,(R Z4130 u109 109),Z402,Z402⟩,Z1268,(R (R Z2217 u111 111) u123 123),Z3722⟩,⟨Z563,Z1478,(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,(R u126 Z2997 126),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4009 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,(R u98 Z1837 98),(R u128 (R u126 Z3218 126) 128)⟩,⟨⟨(R Z296 u66 66),Z4079,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1103 82),Z2076,Z3542⟩,⟨⟨(R u65 Z452 65),(R Z4154 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),(R (R Z2274 u112 112) u124 124),Z3787⟩,⟨Z632,(R u126 Z1545 126),(R (R Z2694 u120 120) u124 124),(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,Z963,Z1905,Z3327⟩,⟨⟨Z330,Z4098,Z330,Z330⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3615⟩,⟨Z522,(R (R Z1389 u95 95) u123 123),Z2344,Z3830⟩,⟨(R Z693 u16 16),(R u34 Z1723 34),Z2753,Z3950⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4044,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1007 82),Z1958,Z3417⟩,⟨⟨Z349,Z4117,Z349,Z349⟩,Z1214,Z2172,Z3670⟩,⟨Z548,Z1428,Z2538,Z3872⟩,⟨(R u80 Z755 80),Z1768,Z2947,(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4061 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1065,Z2019,Z3488⟩,⟨⟨(R u1 Z414 1),(R Z4135 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1280,Z2223,Z3735⟩,⟨Z579,(R Z1494 u95 95),Z2636,Z3912⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,(R (R Z3092 u59 59) u64 64),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4013 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z938,Z1850,(R u126 Z3223 126)⟩,⟨⟨Z308,(R Z4083 u109 109),Z308,Z308⟩,(R u82 Z1113 82),Z2094,Z3560⟩,⟨⟨Z471,Z4159,Z471,Z471⟩,(R u82 Z1331 82),Z2285,Z3794⟩,⟨Z647,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u61 Z2705 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,Z967,(R u34 Z1917 34),Z3335⟩,⟨⟨Z334,(R Z4104 u109 109),Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3619⟩,⟨Z530,(R (R Z1393 u95 95) u123 123),(R (R Z2377 u109 109) u112 112),Z3847⟩,⟨(R u80 Z701 80),(R u98 Z1735 98),(R u126 Z2799 126),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z177,(R Z4048 u124 124),Z177,Z177⟩,(R u82 Z1012 82),(R (R Z1984 u47 47) u55 55),Z3432⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,(R (R Z1234 u96 96) u120 120),(R Z2192 u47 47),Z3686⟩,⟨Z555,(R (R Z1446 u96 96) u124 124),(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨(R u80 Z805 80),Z1778,(R (R Z2960 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4066 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1075,Z2027,Z3495⟩,⟨⟨(R u1 Z423 1),(R (R Z4139 u112 112) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,Z2230,Z3758⟩,⟨(R u80 Z604 80),(R Z1498 u125 125),(R (R Z2646 u119 119) u123 123),(R Z3916 u124 124)⟩,⟨(R u18 Z894 18),(R u34 Z1803 34),(R Z3097 u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4019 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z949,Z1867,Z3319⟩,⟨⟨Z315,Z4090,Z315,Z315⟩,Z1129,(R Z2115 u109 109),Z3575⟩,⟨⟨(R Z509 u66 66),(R Z4165 u124 124),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1364 u31 31) u59 59),(R u61 Z2296 61),Z3810⟩,⟨Z658,(R u34 (R u1 Z1663 1) 34),Z2732,Z3940⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),(R u98 Z1936 98),Z3352⟩,⟨⟨Z341,Z4108,Z341,Z341⟩,Z1190,(R u98 Z2154 98),Z3635⟩,⟨Z539,Z1400,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3858⟩,⟨Z724,(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64),Z3963⟩⟩,⟨⟨⟨Z194,Z4053,Z194,Z194⟩,Z1048,(R (R Z2005 u111 111) u119 119),Z3445⟩,⟨⟨(R u80 Z381 80),(R Z4126 u109 109),(R u80 Z381 80),(R u80 Z381 80)⟩,Z1260,Z2198,Z3708⟩,⟨Z559,(R u61 Z1457 61),(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),Z1782,Z2965,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z4070 u96 96) u112 112),Z247,Z247⟩,(R u18 Z1082 18),Z2031,Z3505⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1299 18),Z2240,Z3762⟩,⟨Z618,Z1502,Z2654,Z3921⟩,⟨(R u82 Z903 82),(R u34 Z1813 34),(R u63 (R u61 Z3138 61) 63),(R Z3998 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z912 82),(R u98 Z1828 98),(R u128 (R u126 Z3215 126) 128)⟩,⟨⟨Z275,(R (R Z4075 u96 96) u120 120),Z275,Z275⟩,(R u18 Z1093 18),Z2064,Z3536⟩,⟨⟨(R u65 Z447 65),(R Z4149 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1311,Z2258,Z3773⟩,⟨Z628,(R u126 Z1533 126),Z2671,Z3927⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4024 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z960,Z1894,Z3324⟩,⟨⟨Z320,(R Z4095 u120 120),Z320,Z320⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3602⟩,⟨Z517,Z1375,Z2333,Z3826⟩,⟨Z681,(R u98 (R u65 Z1692 65) 98),(R (R Z2748 u119 119) u125 125),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z139,(R Z4041 u112 112),Z139,Z139⟩,(R u82 Z997 82),(R u98 Z1948 98),Z3397⟩,⟨⟨Z346,(R Z4114 u109 109),Z346,Z346⟩,Z1200,(R u98 Z2163 98),Z3647⟩,⟨Z545,Z1412,Z2513,Z3864⟩,⟨(R (R Z750 u31 31) u47 47),Z1763,(R u61 Z2918 61),Z3968⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1059,Z2014,Z3464⟩,⟨⟨Z406,(R (R Z4131 u109 109) u124 124),Z406,Z406⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3724⟩,⟨Z564,Z1479,(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),Z1794,(R u126 Z2998 126),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R u98 Z1838 98),(R u128 (R u126 Z3219 126) 128)⟩,⟨⟨(R Z298 u66 66),Z4080,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1107 82),Z2077,Z3543⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,(R u82 Z1323 82),(R (R Z2275 u112 112) u124 124),Z3789⟩,⟨Z633,(R u126 Z1546 126),(R (R Z2695 u120 120) u124 124),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z964,(R u34 Z1910 34),Z3328⟩,⟨⟨Z331,(R Z4099 u124 124),Z331,Z331⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3616⟩,⟨Z524,(R (R Z1390 u95 95) u123 123),(R Z2354 u62 62),Z3831⟩,⟨(R Z694 u16 16),(R u34 (R Z1729 u2 2) 34),(R Z2778 u62 62),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z172,Z4045,Z172,Z172⟩,(R u82 Z1009 82),(R (R Z1979 u47 47) u55 55),Z3418⟩,⟨⟨Z350,Z4118,Z350,Z350⟩,(R (R Z1230 u96 96) u120 120),Z2174,Z3680⟩,⟨Z550,(R (R Z1442 u96 96) u124 124),Z2539,Z3875⟩,⟨Z761,Z1769,Z2948,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,Z2020,Z3489⟩,⟨⟨(R u1 Z417 1),(R Z4136 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,Z2224,Z3741⟩,⟨(R Z588 u16 16),(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),(R (R Z3093 u59 59) u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4014 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z940,Z1852,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z309,(R Z4084 u109 109),Z309,Z309⟩,(R u82 Z1115 82),Z2100,Z3561⟩,⟨⟨Z472,(R Z4160 u124 124),Z472,Z472⟩,(R u82 Z1332 82),(R u61 Z2286 61),Z3795⟩,⟨Z650,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 Z2708 61),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,Z969,(R u34 Z1918 34),Z3337⟩,⟨⟨Z335,(R Z4105 u112 112),Z335,Z335⟩,Z1182,(R u98 Z2148 98),Z3620⟩,⟨Z531,Z1394,Z2446,Z3848⟩,⟨(R u80 Z709 80),(R u98 Z1736 98),(R Z2802 u120 120),Z3958⟩⟩,⟨⟨⟨Z184,(R Z4050 u96 96),Z184,Z184⟩,Z1021,Z1985,Z3434⟩,⟨⟨(R Z377 u16 16),(R Z4122 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1235,(R (R Z2193 u47 47) u59 59),Z3688⟩,⟨Z556,Z1447,(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨(R u80 Z808 80),Z1779,(R (R Z2961 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4067 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1076,Z2028,Z3496⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),Z2231,Z3759⟩,⟨(R u80 Z609 80),(R (R Z1499 u95 95) u125 125),Z2647,Z3918⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),(R u63 (R u61 Z3135 61) 63),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4020,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z950,Z1877,Z3320⟩,⟨⟨Z316,Z4091,Z316,Z316⟩,Z1135,Z2117,Z3577⟩,⟨(R Z510 u66 66),(R (R Z1366 u31 31) u59 59),(R Z2298 u47 47),Z3813⟩,⟨(R Z666 u109 109),(R u34 (R u1 Z1666 1) 34),Z2733,Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4037,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z973 18),(R u98 Z1937 98),Z3357⟩,⟨⟨Z342,Z4109,Z342,Z342⟩,Z1191,(R u98 Z2157 98),Z3639⟩,⟨Z541,Z1401,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3860⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 (R Z1745 u66 66) 98),(R (R Z2883 u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4054,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1051,(R (R Z2008 u111 111) u119 119),Z3452⟩,⟨⟨(R u80 Z388 80),(R Z4127 u109 109),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1262,Z2200,Z3716⟩,⟨Z560,(R u61 Z1465 61),(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1789,Z2968,Z3981⟩⟩,⟨⟨⟨Z249,(R Z4071 u96 96),Z249,Z249⟩,(R u18 Z1083 18),Z2034,Z3517⟩,⟨⟨(R u65 Z440 65),(R Z4145 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1302 18),Z2241,Z3763⟩,⟨Z619,Z1503,Z2655,Z3922⟩,⟨(R u82 Z906 82),(R u34 Z1814 34),(R u63 (R u61 Z3139 61) 63),(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4007,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z914 82),(R u98 Z1829 98),(R u128 (R u126 Z3216 126) 128)⟩,⟨⟨Z289,(R Z4076 u96 96),Z289,Z289⟩,(R u18 Z1094 18),Z2065,Z3539⟩,⟨⟨(R u65 Z449 65),(R Z4150 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R (R Z2270 u112 112) u124 124),Z3774⟩,⟨Z630,(R u126 Z1535 126),Z2673,Z3928⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4025 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z961,(R Z1900 u109 109),Z3325⟩,⟨⟨Z328,(R Z4096 u120 120),Z328,Z328⟩,Z1156,(R u34 Z2131 34),Z3613⟩,⟨Z518,Z1381,Z2338,Z3828⟩,⟨Z689,(R u98 (R u65 Z1694 65) 98),(R (R Z2750 u119 119) u125 125),Z3948⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,(R u82 Z998 82),(R u98 Z1949 98),Z3399⟩,⟨⟨Z347,(R Z4115 u112 112),Z347,Z347⟩,Z1202,Z2166,Z3649⟩,⟨Z546,Z1413,Z2525,Z3866⟩,⟨(R u80 Z751 80),Z1764,(R u61 Z2919 61),Z3969⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4059,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,Z2016,Z3465⟩,⟨⟨(R u1 Z408 1),(R Z4133 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1274,(R (R Z2221 u111 111) u123 123),Z3726⟩,⟨Z565,Z1481,(R (R Z2619 u55 55) u59 59),(R Z3908 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1795,(R Z3015 u124 124),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,(R u98 Z1839 98),(R u126 Z3220 126)⟩,⟨⟨Z300,Z4081,Z300,Z300⟩,(R u82 Z1108 82),Z2089,Z3553⟩,⟨⟨Z459,(R Z4156 u124 124),Z459,Z459⟩,(R u82 Z1325 82),(R u61 Z2282 61),Z3791⟩,⟨Z634,Z1617,(R (R Z2699 u120 120) u124 124),Z3932⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,Z965,(R u34 Z1912 34),Z3331⟩,⟨⟨Z332,(R Z4100 u124 124),Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3617⟩,⟨Z525,(R Z1391 u123 123),(R u126 Z2374 126),Z3832⟩,⟨(R Z695 u16 16),(R u98 Z1730 98),(R u126 Z2787 126),Z3955⟩⟩,⟨⟨⟨Z173,(R Z4046 u120 120),Z173,Z173⟩,(R u82 Z1010 82),(R (R Z1982 u47 47) u55 55),Z3424⟩,⟨⟨Z351,Z4119,Z351,Z351⟩,(R (R Z1232 u96 96) u120 120),Z2185,Z3683⟩,⟨Z551,(R (R Z1443 u96 96) u124 124),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨(R (R Z776 u95 95) u111 111),Z1770,Z2958,Z3973⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4063 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1070,Z2021,Z3491⟩,⟨⟨(R u1 Z420 1),(R (R Z4137 u112 112) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1285,Z2226,Z3745⟩,⟨(R Z590 u16 16),(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),(R Z3914 u120 120)⟩,⟨(R u18 Z890 18),(R u34 Z1801 34),(R (R Z3094 u59 59) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4017,(R u65 Z30 65),(R u65 Z30 65)⟩,Z941,Z1854,Z3317⟩,⟨⟨Z310,(R Z4085 u112 112),Z310,Z310⟩,(R u82 Z1120 82),Z2106,Z3566⟩,⟨⟨(R Z484 u2 2),(R Z4162 u120 120),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1341,(R u61 Z2293 61),Z3799⟩,⟨Z652,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 Z2709 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R u34 Z1922 34),Z3339⟩,⟨⟨Z336,Z4106,Z336,Z336⟩,Z1184,(R u98 Z2151 98),Z3632⟩,⟨Z533,Z1395,(R (R Z2456 u47 47) u64 64),Z3849⟩,⟨(R u80 Z713 80),(R u98 Z1737 98),Z2878,(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z185,Z4051,Z185,Z185⟩,Z1023,Z1988,Z3437⟩,⟨⟨(R Z378 u16 16),(R (R Z4124 u109 109) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1245,(R (R Z2195 u47 47) u59 59),Z3689⟩,⟨Z557,(R u61 Z1454 61),(R u98 (R u82 Z2577 82) 98),Z3899⟩,⟨(R u80 Z814 80),Z1780,(R Z2963 u125 125),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4068 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1077 18),Z2029,Z3498⟩,⟨⟨(R u1 Z426 1),Z4142,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),Z2233,Z3760⟩,⟨(R u80 Z610 80),Z1500,Z2652,Z3919⟩,⟨(R u82 Z901 82),(R u34 Z1811 34),(R u63 (R u61 Z3136 61) 63),Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,Z4021,Z88,Z88⟩,Z951,Z1881,Z3321⟩,⟨⟨Z317,Z4092,Z317,Z317⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3578⟩,⟨(R Z511 u66 66),(R (R Z1367 u31 31) u59 59),Z2329,Z3816⟩,⟨(R Z669 u109 109),(R u34 (R u1 Z1668 1) 34),Z2736,Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R u98 Z1938 98),Z3359⟩,⟨⟨Z343,(R Z4110 u120 120),Z343,Z343⟩,Z1192,(R u98 Z2158 98),Z3641⟩,⟨Z542,Z1404,(R (R Z2461 u16 16) u64 64),Z3861⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1746,(R (R Z2884 u55 55) u64 64),Z3965⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4055 u109 109),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1053,(R (R Z2009 u111 111) u119 119),Z3460⟩,⟨⟨(R u80 Z394 80),(R Z4128 u109 109),(R u80 Z394 80),(R u80 Z394 80)⟩,Z1265,Z2205,Z3719⟩,⟨Z561,(R u61 Z1466 61),Z2594,(R Z3903 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,(R Z2987 u62 62),Z3982⟩⟩,⟨⟨⟨Z261,(R Z4072 u96 96),Z261,Z261⟩,(R u18 Z1087 18),Z2041,Z3521⟩,⟨⟨(R u65 Z441 65),(R Z4146 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),Z2242,Z3764⟩,⟨Z620,Z1512,Z2664,Z3923⟩,⟨(R u82 Z907 82),(R u34 Z1815 34),(R u63 (R u61 Z3140 61) 63),(R Z4000 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4008,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),(R u128 (R u126 Z3217 126) 128)⟩,⟨⟨(R Z295 u66 66),(R (R Z4077 u96 96) u124 124),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1095 18),Z2068,Z3540⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R (R Z2272 u112 112) u124 124),Z3784⟩,⟨Z631,(R u126 Z1536 126),Z2683,Z3929⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4026,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,(R Z1903 u109 109),Z3326⟩,⟨⟨Z329,Z4097,Z329,Z329⟩,Z1161,(R u34 Z2132 34),Z3614⟩,⟨Z519,(R Z1388 u95 95),Z2342,Z3829⟩,⟨Z690,(R u98 (R u65 Z1695 65) 98),(R (R Z2752 u119 119) u125 125),Z3949⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4043,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1000 82),Z1955,Z3403⟩,⟨⟨Z348,Z4116,Z348,Z348⟩,Z1211,Z2170,Z3661⟩,⟨Z547,Z1423,Z2537,Z3868⟩,⟨(R u80 Z752 80),Z1765,Z2946,Z3970⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,Z2017,Z3467⟩,⟨⟨(R u1 Z411 1),(R Z4134 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1277,(R (R Z2222 u111 111) u123 123),Z3733⟩,⟨Z573,Z1490,(R (R Z2620 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1796,Z3091,(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,(R u98 Z1840 98),(R u126 Z3221 126)⟩,⟨⟨Z303,Z4082,Z303,Z303⟩,(R u82 Z1109 82),Z2093,Z3559⟩,⟨⟨Z460,(R Z4158 u120 120),Z460,Z460⟩,(R u82 Z1329 82),(R u61 Z2284 61),Z3792⟩,⟨Z643,(R (R Z1628 u31 31) u64 64),Z2700,Z3934⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4030 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z966,(R u34 Z1916 34),Z3333⟩,⟨⟨Z333,Z4103,Z333,Z333⟩,(R (R Z1180 u95 95) u119 119),Z2140,Z3618⟩,⟨Z529,(R (R Z1392 u95 95) u123 123),(R u126 Z2375 126),Z3842⟩,⟨(R u80 Z698 80),(R u98 Z1732 98),(R u126 Z2788 126),Z3956⟩⟩,⟨⟨⟨Z175,Z4047,Z175,Z175⟩,(R u82 Z1011 82),(R (R Z1983 u47 47) u55 55),Z3427⟩,⟨⟨Z352,(R Z4120 u120 120),Z352,Z352⟩,(R (R Z1233 u96 96) u120 120),(R (R Z2191 u47 47) u59 59),Z3684⟩,⟨Z554,(R (R Z1445 u96 96) u124 124),(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨(R u80 Z804 80),Z1777,(R (R Z2959 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4065 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1072,Z2025,Z3493⟩,⟨⟨(R u1 Z421 1),(R Z4138 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1286,Z2229,Z3756⟩,⟨(R u80 Z598 80),(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3915⟩,⟨(R u18 Z891 18),(R u34 Z1802 34),(R (R Z3096 u59 59) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,Z1855,Z3318⟩,⟨⟨Z314,(R Z4086 u112 112),Z314,Z314⟩,Z1126,(R Z2112 u109 109),Z3572⟩,⟨⟨Z498,(R (R Z4163 u120 120) u124 124),Z498,Z498⟩,(R (R Z1363 u31 31) u59 59),(R u61 Z2295 61),Z3800⟩,⟨Z656,Z1659,(R u61 Z2720 61),(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4035 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),(R u98 Z1932 98),Z3341⟩,⟨⟨Z340,Z4107,Z340,Z340⟩,Z1187,(R u98 Z2152 98),Z3633⟩,⟨Z536,Z1399,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3854⟩,⟨Z722,(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),Z3962⟩⟩,⟨⟨⟨Z186,Z4052,Z186,Z186⟩,Z1025,Z1997,Z3439⟩,⟨⟨(R Z379 u16 16),(R Z4125 u109 109),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1251,(R (R Z2196 u47 47) u59 59),Z3706⟩,⟨Z558,(R u61 Z1456 61),(R u98 (R u82 Z2583 82) 98),Z3900⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),Z1781,(R (R Z2964 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4069 u96 96) u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1081 18),Z2030,Z3500⟩,⟨⟨Z429,Z4143,Z429,Z429⟩,(R u18 Z1297 18),Z2235,Z3761⟩,⟨Z615,Z1501,Z2653,Z3920⟩,⟨(R u82 Z902 82),(R u34 Z1812 34),(R u63 (R u61 Z3137 61) 63),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4022,(R u1 Z89 1),(R u1 Z89 1)⟩,Z952,Z1882,Z3322⟩,⟨⟨Z318,Z4093,Z318,Z318⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3579⟩,⟨Z512,Z1369,Z2330,Z3817⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2745,Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u98 Z1942 98),Z3378⟩,⟨⟨Z344,Z4111,Z344,Z344⟩,Z1197,(R u98 Z2160 98),Z3642⟩,⟨Z543,Z1406,Z2488,Z3862⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1752,Z2912,(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4056 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,(R (R Z2010 u111 111) u119 119),Z3462⟩,⟨⟨(R u80 Z399 80),(R (R Z4129 u109 109) u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1267,Z2211,Z3721⟩,⟨Z562,(R u61 Z1467 61),Z2604,Z3905⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,(R Z2990 u62 62),Z3983⟩⟩,⟨⟨⟨Z262,(R Z4073 u96 96),Z262,Z262⟩,(R u18 Z1088 18),Z2044,Z3524⟩,⟨⟨(R u65 Z443 65),Z4147,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2247,Z3765⟩,⟨Z621,Z1514,Z2665,Z3924⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),(R (R u61 Z3149 61) u62 62),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
