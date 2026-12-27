import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 11342766217) (lf 114363102445710) (lf 68727329366077)) (node (lf 87420906365067) (lf 97318524526737) (lf 1843413) (lf 3506487)) (node (lf 10268893331) (lf 66524279021593) (lf 16242262243) (lf 3408241)) (node (lf 10551960966121102983190) (lf 15503843527) (lf 1080994218401956012) (lf 131951999451166))) (node (node (lf 11208351879) (lf 129204361732267) (lf 132505178595533) (lf 8658067553)) (node (lf 7600842271574581174410) (lf 63225610002451) (lf 1794139) (lf 3260741)) (node (lf 10268876937) (lf 1414163272303001626) (lf 66528037642343) (lf 3187075)) (node (lf 53328528777241) (lf 1646729) (lf 132506722107568) (lf 126456320278586))) (node (node (lf 2885902347) (lf 90673421238059478307651596) (lf 8265082710607389065360) (lf 3547567)) (node (lf 7674638256168252850312) (lf 3825639475) (lf 53332555816989) (lf 3473755)) (node (lf 85232590957988797898440714) (lf 68723570860077) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 1417385) (lf 129206509461643) (lf 2007157) (lf 128656685744206))) (node (node (lf 95118293082253) (lf 1360112928808026126) (lf 133605361344659) (lf 3211559)) (node (lf 14161240211) (lf 31339772796951) (lf 70925010313297) (lf 3457383)) (node (lf 6862900449933387776138) (lf 1499295) (lf 68726792478797) (lf 86871887822876)) (node (lf 127005875364007) (lf 15906513101) (lf 139104664330421) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 15637815465) (lf 62127843434573) (lf 14020102025498824769596)) (node (lf 96216999387271) (lf 132503030849681) (lf 2040033) (lf 3359035)) (node (lf 10671546515) (lf 136901614297269) (lf 1612345848116297798) (lf 3391859)) (node (lf 10805829787) (lf 1035941177416278150) (lf 62129722695729) (lf 1490998))) (node (node (lf 13356032135) (lf 102816082649227) (lf 114912858284177) (lf 3162371)) (node (lf 44533509398543) (lf 11289920815357093109778) (lf 12765570287955625000986) (lf 3342667)) (node (lf 32437673631771) (lf 12685107371) (lf 66527500754985) (lf 3416479)) (node (lf 88521357631633) (lf 58829979639883) (lf 63228563054643) (lf 1687630))) (node (node (lf 10403029131) (lf 12685025453) (lf 63228026200147) (lf 3244315)) (node (lf 1812127763) (lf 7852204085) (lf 68725987057741) (lf 3342685)) (node (lf 102814874558611) (lf 139100906021045) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 1368103) (lf 1053955576194228362) (lf 68727329415221) (lf 128657491050586))) (node (node (lf 25839664226311) (lf 97318524477583) (lf 7852499029) (lf 3359023)) (node (lf 99516339626131) (lf 1396146674501828630) (lf 106390194929471084095471648) (lf 3342697)) (node (lf 8043618172539877081226) (lf 1679561) (lf 13429788191944845393964) (lf 123155772080156)) (node (lf 1035927981531660455) (lf 1695823) (lf 1135043461982617780) (lf 1035927981531660455)))) (node (node (node (lf 2617368583) (lf 32438747504683) (lf 62128917192783) (lf 16980541628)) (node (lf 113810124955787) (lf 1080961229026328744) (lf 2039961) (lf 3506491)) (node (lf 12282159239) (lf 833265998702641304) (lf 128108608643271) (lf 3277173)) (node (lf 1318945) (lf 5436416009) (lf 13577380161131920359472) (lf 126456051843126))) (node (node (lf 92919001391241) (lf 1053937981860438154) (lf 132506252353741) (lf 3260675)) (node (lf 97316510998665) (lf 133603213631667) (lf 14698561738) (lf 3490127)) (node (lf 50031738724379) (lf 12550824107) (lf 136905372803303) (lf 3408255)) (node (lf 123705863954577) (lf 120410416455883) (lf 1666395090623021106) (lf 1917034))) (node (node (lf 11476787339) (lf 15906218125) (lf 1522279351851835410) (lf 3490079)) (node (lf 5570256915) (lf 12148170901) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 120409073885339) (lf 139100905971869) (lf 130307900137643) (lf 102264782405656)) (node (lf 30239724199943) (lf 5436448843) (lf 13724936103172250435636) (lf 126458870415456))) (node (node (lf 25840603750411) (lf 11745419407) (lf 2007253) (lf 3522863)) (node (lf 954862087250813074) (lf 12282388631) (lf 1859683) (lf 3457387)) (node (lf 846764701413228692) (lf 56630151028807) (lf 132507057873069) (lf 100066161770526)) (node (lf 1384489) (lf 12322848423588720623630) (lf 1693423836756607032) (lf 1384489)))) (node (node (node (lf 4765048839) (lf 58827831894059) (lf 62127843418129) (lf 1056863)) (node (lf 113811198697607) (lf 63225878454323) (lf 16711950537) (lf 3547567)) (node (lf 10330428900450345598984) (lf 33539064487963) (lf 1044962122311188646) (lf 3375481)) (node (lf 18144022437905) (lf 13490512009) (lf 132506789224625) (lf 138550679928886))) (node (node (lf 1138699) (lf 7315234859) (lf 123709085524113) (lf 3416479)) (node (lf 6493974569610265067656) (lf 1089973376620331187) (lf 120410617757850) (lf 3342675)) (node (lf 50029859659787) (lf 1548349) (lf 136904835915945) (lf 3539327)) (node (lf 123705863905425) (lf 120410282221707) (lf 134156727894194) (lf 2064508))) (node (node (lf 13624500363) (lf 25841409253391) (lf 133605361361107) (lf 3227941)) (node (lf 14161191059) (lf 12685058197) (lf 6376087631) (lf 3309923)) (node (lf 120407194820747) (lf 1532087) (lf 129758144315562) (lf 126454038577176)) (node (lf 10847144912192706764806) (lf 7315628109) (lf 139104664576213) (lf 138553498501216))) (node (node (lf 43432789794823) (lf 62125695688749) (lf 1728663) (lf 3309875)) (node (lf 30238650343447) (lf 31339772813337) (lf 194621209395299) (lf 3244397)) (node (lf 1302559) (lf 13893181639) (lf 139104396091597) (lf 119857371365406)) (node (lf 3825606697) (lf 113813078204559) (lf 16712016057) (lf 3825606697))))) (node (node (node (node (lf 141838208024582) (lf 15637749927) (lf 113813011087502) (lf 68726792364093)) (node (lf 96216999387275) (lf 132503030849709) (lf 2040021) (lf 3522871)) (node (lf 10671562903) (lf 11511025036863824265240) (lf 1892455) (lf 3457393)) (node (lf 10551960966121102983182) (lf 13893165191) (lf 1135037413930401964) (lf 138549069316126))) (node (node (lf 13355835527) (lf 102815948431499) (lf 114912858316945) (lf 8658034801)) (node (lf 7600842271574581174406) (lf 63225878437907) (lf 51133398278171) (lf 3293509)) (node (lf 10805780617) (lf 1414163272302936090) (lf 62129454243913) (lf 3219847)) (node (lf 53328528777233) (lf 15638012041) (lf 1085497268139327664) (lf 128655343566906))) (node (node (lf 5033385995) (lf 11879686315) (lf 8855446076609906966672) (lf 3383707)) (node (lf 7674638256168252833928) (lf 4094074931) (lf 68725718605853) (lf 3490139)) (node (lf 87421711769747) (lf 68723570860061) (lf 1117024664621220008) (lf 119856431841296)) (node (lf 1482921) (lf 129207314768011) (lf 68727597867123) (lf 131955220676686))) (node (node (lf 112710479126669) (lf 11879702699) (lf 1089990970819895442) (lf 3326247)) (node (lf 14161436819) (lf 31339772698647) (lf 53332555735073) (lf 3506535)) (node (lf 8043618172539944263826) (lf 1433759) (lf 68726792478765) (lf 102265050841116)) (node (lf 127005338427527) (lf 14027432077) (lf 1135043461982863540) (lf 138555109113976)))) (node (node (node (lf 9799024774) (lf 15637881001) (lf 53331750412361) (lf 14020102025498287898684)) (node (lf 113809185431687) (lf 132503030833297) (lf 1843353) (lf 3391803)) (node (lf 12282159251) (lf 101717107875993) (lf 1612345848116297766) (lf 3424627)) (node (lf 10805829775) (lf 5436416071) (lf 13577380161132188991568) (lf 113261912113206))) (node (node (lf 7305658333200028598407) (lf 129204361715851) (lf 132506252353743) (lf 3187075)) (node (lf 97316511015053) (lf 133602945179827) (lf 12765570287955624935450) (lf 3359055)) (node (lf 50029859676187) (lf 12685107355) (lf 66528037642281) (lf 3473789)) (node (lf 123705863954589) (lf 50033081278475) (lf 1666395641519816786) (lf 1785946))) (node (node (lf 11476770955) (lf 11879686285) (lf 63227623530515) (lf 3359007)) (node (lf 3422740499) (lf 7852236853) (lf 68725987057693) (lf 3318163)) (node (lf 120407060603027) (lf 103916399599773) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 30239724216359) (lf 1053962173263995018) (lf 68727597867093) (lf 131956025983066))) (node (node (lf 25840603766799) (lf 11879702671) (lf 6241820693) (lf 3440943)) (node (lf 117108525670547) (lf 1396146674501730326) (lf 12987084341976450596896) (lf 3359083)) (node (lf 51131384569883) (lf 1745101) (lf 13429788193594314162220) (lf 128653330300956)) (node (lf 1035923583082487942) (lf 44535523106831) (lf 2039929) (lf 1035923583082487942)))) (node (node (node (lf 4764852231) (lf 58827026571307) (lf 53331750412305) (lf 16980476092)) (node (lf 113811198697611) (lf 1466419) (lf 16711950549) (lf 3522875)) (node (lf 1253401) (lf 1116994424628740264) (lf 128108608413863) (lf 3309941)) (node (lf 18144022470681) (lf 14027399367) (lf 132507057856721) (lf 128655075131446))) (node (node (lf 110511187435657) (lf 1417261) (lf 123709085556881) (lf 3293443)) (node (lf 114908697043081) (lf 133602945163411) (lf 120410617757850) (lf 3539279)) (node (lf 32437673615379) (lf 12550824091) (lf 132506789404873) (lf 3441023)) (node (lf 88521223381137) (lf 129206509478091) (lf 134706483716307) (lf 1966192))) (node (node (lf 13624270987) (lf 1433647) (lf 14698586323) (lf 3522847)) (node (lf 5570453523) (lf 16443154611) (lf 6510338139) (lf 3514795)) (node (lf 102815008776339) (lf 139100905906333) (lf 129207851638955) (lf 1245208)) (node (lf 56628540203047) (lf 6241755211) (lf 139104933028083) (lf 128657893703776))) (node (node (lf 43432789794827) (lf 792729753094504590) (lf 1745045) (lf 3244337)) (node (lf 1237015) (lf 12282290327) (lf 63229100089443) (lf 3506539)) (node (lf 846764701413228684) (lf 56630151012359) (lf 139104127639757) (lf 102265185058846)) (node (lf 3288670247) (lf 12322848423588720590862) (lf 1693423836756508728) (lf 3288670247)))) (node (node (node (lf 11208302727) (lf 58827026554891) (lf 62128917192777) (lf 25636634718)) (node (lf 113811198828687) (lf 63225475784723) (lf 15101141145) (lf 3178821)) (node (lf 84122774184073) (lf 33539064422427) (lf 127558852591782) (lf 3424633)) (node (lf 53328528793625) (lf 1712329) (lf 132506990739664) (lf 1523770))) (node (node (lf 1812062219) (lf 4094042157) (lf 132505178546321) (lf 3449251)) (node (lf 7674566190327676371080) (lf 1089971177462849682) (lf 53332555817045) (lf 3359067)) (node (lf 50031738740763) (lf 33539064504349) (lf 136905372803273) (lf 86871082516496)) (node (lf 1008894837821472912) (lf 129206375243915) (lf 134156727763122) (lf 119860592590926))) (node (node (lf 7453250302387237781643) (lf 1360113478899417126) (lf 16309248211) (lf 3260709)) (node (lf 10403111059) (lf 16443220149) (lf 6376087583) (lf 3342691)) (node (lf 120409073901723) (lf 1532079) (lf 129207784521898) (lf 131951596797976)) (node (lf 127005338443943) (lf 14027432139) (lf 139104664576181) (lf 128658296356966))) (node (node (lf 43433863536647) (lf 62125695688745) (lf 1630359) (lf 3359031)) (node (lf 30238650327059) (lf 66524279136309) (lf 133606435250403) (lf 3342701)) (node (lf 18144022454295) (lf 127007486189767) (lf 139104396091565) (lf 123155906297886)) (node (lf 7046832169) (lf 114363102478534) (lf 136905574121656) (lf 7046832169))))) (node (node (node (node (lf 1138823) (lf 12416589993) (lf 1712209) (lf 14020102025498824900700)) (node (lf 113809185431691) (lf 97318524493969) (lf 1745049) (lf 3211577)) (node (lf 10268893319) (lf 11511308765289616048152) (lf 57731273482279) (lf 3482023)) (node (lf 10551960966121102950414) (lf 127007486173319) (lf 1135039063399170220) (lf 1425454))) (node (node (lf 11208417415) (lf 129205167038635) (lf 123709085573321) (lf 8658034785)) (node (lf 7600842271574514024582) (lf 11289668611578937106450) (lf 51133398212635) (lf 3342661)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 62129454243881) (lf 3375485)) (node (lf 53328528744465) (lf 1663051) (lf 1990771) (lf 131953878499386))) (node (node (lf 5033517067) (lf 12684992683) (lf 8855446076609906933904) (lf 3211535)) (node (lf 1204243) (lf 7852171315) (lf 68725987057749) (lf 3178845)) (node (lf 87421711769739) (lf 11658900734476825231388) (lf 1925227) (lf 123154966773776)) (node (lf 1482925) (lf 1053962173398221003) (lf 66528306159669) (lf 138552290541646))) (node (node (lf 918828892453707914) (lf 97318524510351) (lf 6241820755) (lf 3309867)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 12987084341976450695248) (lf 3178857)) (node (lf 8043618172539944263818) (lf 102266796621982) (lf 68727060930637) (lf 1277980)) (node (lf 127005875298439) (lf 15906480269) (lf 1117027414004367540) (lf 127005875298439)))) (node (node (node (lf 1105927) (lf 15637749897) (lf 62127843434569) (lf 16980541676)) (node (lf 113810124972175) (lf 132503030800529) (lf 2040009) (lf 3440955)) (node (lf 10671546503) (lf 136901614297257) (lf 1612345848116068390) (lf 3539315)) (node (lf 10671579279) (lf 7047028807) (lf 13577380161132188991536) (lf 119858981978166))) (node (node (lf 84122371432583) (lf 129205167022219) (lf 123709085573265) (lf 3195139)) (node (lf 114908697059469) (lf 133603213615283) (lf 12765570287405265141786) (lf 3408207)) (node (lf 32437539397651) (lf 103916399648939) (lf 13282160193960348811304) (lf 3359103)) (node (lf 88521357598865) (lf 58829174300683) (lf 1666395641519816754) (lf 1835104))) (node (node (lf 13624254603) (lf 15906250925) (lf 63228026183699) (lf 3408159)) (node (lf 5570224147) (lf 12416622771) (lf 68725718556701) (lf 3375457)) (node (lf 102814874558603) (lf 139100906021037) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 56628003282983) (lf 1053962173398212746) (lf 68727597867061) (lf 136354072559706))) (node (node (lf 43432789811215) (lf 11745452199) (lf 1745107) (lf 3457327)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 15101206689) (lf 3391851)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 139104396091627) (lf 136349911810076)) (node (lf 1035927981128999046) (lf 43435743043599) (lf 1693423836756607080) (lf 1035927981128999046)))) (node (node (node (lf 2617434119) (lf 58827831877675) (lf 62127843434513) (lf 139104597409980)) (node (lf 96217938911367) (lf 32439284441139) (lf 15101239449) (lf 3178813)) (node (lf 31338296188951) (lf 1531963) (lf 127558852821190) (lf 3342709)) (node (lf 18144022470673) (lf 1646791) (lf 132507057856689) (lf 131953610063926))) (node (node (lf 900812294652502150) (lf 3288703019) (lf 132505178579089) (lf 3326211)) (node (lf 114910844559501) (lf 133603213598867) (lf 14698561690) (lf 3277139)) (node (lf 50029859659795) (lf 12550758555) (lf 132506789404841) (lf 3473791)) (node (lf 123705863938201) (lf 113813212455051) (lf 133605898215603) (lf 1982578))) (node (node (lf 11476885643) (lf 26941189349391) (lf 16309199059) (lf 3178789)) (node (lf 10403094675) (lf 12685090997) (lf 6510338127) (lf 3539297)) (node (lf 120407194820755) (lf 851282596235411612) (lf 129758144512202) (lf 119856968712216)) (node (lf 56628003266567) (lf 7315497035) (lf 136905641320661) (lf 131956428636256))) (node (node (lf 43433863536651) (lf 1450033) (lf 16443416725) (lf 3162419)) (node (lf 17044108140563) (lf 828762948696850582) (lf 194620672491619) (lf 3539307)) (node (lf 846763051944411276) (lf 1468216364308684806) (lf 139104127639725) (lf 1294366)) (node (lf 3825541159) (lf 12322848423038629232654) (lf 16712114409) (lf 3825541159)))) (node (node (node (lf 13355786375) (lf 58827831861259) (lf 62128917192721) (lf 8658067577)) (node (lf 6420178585566483398790) (lf 32439284424723) (lf 16711753881) (lf 3195205)) (node (lf 10268893333) (lf 32439015923739) (lf 127008761233574) (lf 3449251)) (node (lf 53328528793617) (lf 15638077641) (lf 132506990739632) (lf 119859250413626))) (node (node (lf 2885804043) (lf 7315267629) (lf 132506252353681) (lf 3482023)) (node (lf 7674638247921714299016) (lf 1089973376486105234) (lf 53332555817037) (lf 3391835)) (node (lf 50031738707987) (lf 68723570860085) (lf 136905372803241) (lf 102264245534736)) (node (lf 434217) (lf 129207314800843) (lf 1099011914909499570) (lf 123159127523406))) (node (node (lf 86321394720907) (lf 1360113478899417102) (lf 14698569875) (lf 3309861)) (node (lf 12013723795) (lf 16443154581) (lf 6375989279) (lf 3408231)) (node (lf 120409073868947) (lf 1532063) (lf 1941613) (lf 136349643374616)) (node (lf 127005875314855) (lf 15906480331) (lf 139104933028053) (lf 138553901154406))) (node (node (lf 43433863667727) (lf 62125695688721) (lf 14161600663) (lf 3408183)) (node (lf 30238650327047) (lf 66524279136297) (lf 15705358563) (lf 3285391)) (node (lf 18144022421519) (lf 15503794375) (lf 132507057627309) (lf 126454441230366)) (node (lf 7046897705) (lf 936862535504150670) (lf 2072701) (lf 7046897705))))) (node (node (node (node (lf 1204359) (lf 11879653513) (lf 53331750412365) (lf 14020102025498824900668)) (node (lf 87420906365063) (lf 132503030849705) (lf 1843401) (lf 3277113)) (node (lf 12282175639) (lf 101717107974297) (lf 57731273252903) (lf 3539313)) (node (lf 10551960965571011592206) (lf 15503777927) (lf 1974385) (lf 102266795671606))) (node (node (lf 13355901063) (lf 129204227498123) (lf 132505178595529) (lf 8657969249)) (node (lf 44531361898509) (lf 11289920813158069854226) (lf 12765570287955625001034) (lf 3342663)) (node (lf 1269787) (lf 12685107379) (lf 66527500755017) (lf 3391869)) (node (lf 88521357631641) (lf 50033081294923) (lf 64329148424243) (lf 138550948364346))) (node (node (lf 9597722763) (lf 15906218155) (lf 1728595) (lf 3522841)) (node (lf 1812111379) (lf 4094107701) (lf 53332555767837) (lf 3244381)) (node (lf 120407194837147) (lf 103916399665309) (lf 59930564976683) (lf 126453501706256)) (node (lf 12081004712) (lf 981897982156300426) (lf 68727329415253) (lf 123159932829786))) (node (node (lf 1171471) (lf 11879702695) (lf 7852433491) (lf 3457325)) (node (lf 86321931657363) (lf 1396146674501828646) (lf 12987084341976450695200) (lf 3211625)) (node (lf 8043618171440365453450) (lf 178126521466952) (lf 68727060930605) (lf 119857237147676)) (node (lf 819750800968704134) (lf 1062963875027697804) (lf 1135041812513849524) (lf 819750800968704134)))) (node (node (node (lf 1543626759) (lf 1400875) (lf 44535523123217) (lf 139104597409980)) (node (lf 113811198713999) (lf 797232803100295312) (lf 1646745) (lf 3473723)) (node (lf 12282224791) (lf 136901614182553) (lf 1612345298024710182) (lf 3228021)) (node (lf 720663361889681550) (lf 7047094345) (lf 13577380161132188794928) (lf 123157516910646))) (node (node (lf 92918464454791) (lf 837765199746654346) (lf 132505178595473) (lf 3227907)) (node (lf 97317584773263) (lf 133602810945683) (lf 120410684874907) (lf 3457359)) (node (lf 32437539397643) (lf 103916399648923) (lf 13282196226605859799080) (lf 3383707)) (node (lf 123705863954585) (lf 12175328519691929477130) (lf 1666395641519685682) (lf 1884262))) (node (node (lf 10403045515) (lf 15906349229) (lf 1522266157712302098) (lf 3473695)) (node (lf 3422773267) (lf 12685058227) (lf 105180088500219139439820828) (lf 3440993)) (node (lf 120407060603019) (lf 139100906021021) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 56628540153895) (lf 1679437) (lf 13724936101522781667380) (lf 138553095848026))) (node (node (lf 43433863553039) (lf 11745452175) (lf 16443416787) (lf 3506479)) (node (lf 117108525703317) (lf 12282388647) (lf 15101198496) (lf 3441003)) (node (lf 720662262378037388) (lf 1630279) (lf 132507057873101) (lf 138548935098396)) (node (lf 1035927981531652230) (lf 12322848423588720623686) (lf 13872528070710125199416) (lf 1035927981531652230)))) (node (node (node (lf 4764917767) (lf 32438747488267) (lf 62128917192781) (lf 139104597409980)) (node (lf 113810124955783) (lf 63225610018867) (lf 16711852185) (lf 3350935)) (node (lf 10330428900450345598996) (lf 33539064487979) (lf 127558852821158) (lf 3252619)) (node (lf 53328528793629) (lf 15638012103) (lf 132507057660081) (lf 136351656640566))) (node (node (lf 900812294652559497) (lf 4094009387) (lf 132506252353737) (lf 3350935)) (node (lf 114910844690577) (lf 837769598330101906) (lf 14698496154) (lf 3293523)) (node (lf 32437673615371) (lf 846779546229620890) (lf 136904835915977) (lf 3506559)) (node (lf 123705863938193) (lf 129207314784459) (lf 134156727894226) (lf 2031736))) (node (node (lf 13624369291) (lf 26941189316623) (lf 14295916691) (lf 3195173)) (node (lf 12013707411) (lf 16443187381) (lf 6510338079) (lf 3162467)) (node (lf 102815008776331) (lf 1135011022429913260) (lf 129758144512170) (lf 123155503644696)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 136905641320629) (lf 136354475212896))) (node (node (lf 25840603750407) (lf 26941189365777) (lf 1728711) (lf 3277107)) (node (lf 17044108140551) (lf 1515577) (lf 194621209362531) (lf 3178861)) (node (lf 846764701413179532) (lf 1468229558448218118) (lf 130307900154029) (lf 113260301500446)) (node (lf 7046766631) (lf 114912858300559) (lf 16712114361) (lf 7046766631)))) (node (node (node (lf 10134610055) (lf 10994736881380184383498) (lf 123709085573325) (lf 8658067569)) (node (lf 7600842263877932630150) (lf 63225878470707) (lf 1117015867118911640) (lf 3227973)) (node (lf 10268893321) (lf 1414163272303001642) (lf 1908841) (lf 3539321)) (node (lf 18143888220177) (lf 1908937) (lf 132506990543024) (lf 123157785346106))) (node (node (lf 5033287691) (lf 7315365933) (lf 8855446076609906966728) (lf 3514795)) (node (lf 7674638256168252850316) (lf 1482805) (lf 68725987057755) (lf 3440987)) (node (lf 50031738707979) (lf 33539064438813) (lf 1080992019110232232) (lf 1179664)) (node (lf 160532187676712) (lf 120410416439435) (lf 133605831098546) (lf 126457662455886))) (node (node (lf 112709673787531) (lf 1360113478899384334) (lf 16309182611) (lf 3326245)) (node (lf 12013756563) (lf 1499191) (lf 1843297) (lf 3424615)) (node (lf 120409073868939) (lf 1499311) (lf 68727060930667) (lf 138548666662936)) (node (lf 127004935774343) (lf 13758980237) (lf 139104933028021) (lf 138554169589866))) (node (node (lf 81605370651179753903570950) (lf 11215841098488869093392) (lf 14094483606) (lf 3424567)) (node (lf 100615582834835) (lf 66524279136281) (lf 16242229475) (lf 3375473)) (node (lf 17044242358287) (lf 13490512007) (lf 1135039063399415980) (lf 128653464518686)) (node (lf 11879653543) (lf 114363102478478) (lf 68727329366109) (lf 11879653543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9639f827d0f09 0xffa3f3c39b06d9 0xe4c1ff47e9880a 0xdbc28443938806) (w 0x1fb6035825c8fd7 0x19aa325c72f0c95 0x4ec0c0466b8e3a 0x276028809c8fdf)) (q (w 0x23c3f8c42307fd 0x1fd638e871a8fe7 0xdb23fbc4fb0a29 0x1cbc33447f9891e) (w 0x1c6c38e86ce8cd3 0x14842f646cf89d6 0x1fee32586cc8e37 0x18fc39bc7370c35))) (q (q (w 0x1ffe0c287fd8ca2 0x2006321872d0c35 0x1cbc38c48038e32 0x1b34397872c900b) (w 0x202627588078c36 0x1972405c72f0d11 0xd9c0df86a30d96 0x203e40185f0901b)) (q (w 0x143c370c63d0dc1 0x204e401871a9023 0x12c2402c8050cf5 0x80c2a14815877a) (w 0x1f9e1ed87e6902f 0x1cbc37f48198802 0x148430d85910e5a 0x108c214836c8e5b)))) (q (q (q (w 0x194e32086529037 0x186c39c813b0306 0x207e1078556903b 0x15a434f87170df1) (w 0x74c12d456986ce 0x208e2d985549043 0x1ce2334c6690dfd 0x193a412c61b0c82)) (q (w 0x1002413c66d0e0a 0x694275482986de 0x4ec0c1482b883a 0x206640c8402905b) (w 0x2a417c21904b9 0x1c8433a4831856a 0x19d60df82a70caa 0x181a419c2d70bd1))) (q (q (w 0x20d630e85cd067a 0x20de13d852b0b19 0x61241cc8270305 0xada41dc19b01f2) (w 0x15b42cd483d859a 0x210623687e6907f 0x210e25b84b509de 0xd9c36387170d3d)) (q (w 0x174c2dd46c7899e 0x1ee41a7879a908b 0x1b4636986d0908f 0x1ac2424c7050d5d) (w 0x19be33786b18da6 0x13a231dc63b0cfd 0x53c005484b8ff6 0x1aea427c14b109b))))) (q (q (q (q (w 0x1a4235dc6cd0e5e 0x1ca434546918c7e 0x1a4634886c290a3 0x2a429c6210f71) (w 0xfea42ac143028a 0x1ccc30d48578702 0x216620f84ee8e67 0x126e24d849506da)) (q (w 0x1ea2412c8250d05 0xec425b485b877e 0x217e24287f890bb 0x58a430c63d0cd9) (w 0xdb20b1c1650012 0x218e3d48165883e 0x554432c1590015 0x1a0631f868090cf))) (q (q (w 0x1c1e2c886410e0d 0x1a06328868105d9 0x186c33687050e69 0x19c2434c25f0cdb) (w 0x21b612f886b8c82 0x1942437c7290e4d 0x1c8c32b463f8c7e 0xd9a328c1bf0d0a)) (q (w 0x18dc32f48718d36 0xefc25b4637837e 0x21ce23e84028cbf 0x21d63d480910015) (w 0x16e243bc0df0015 0x13ec2ab48798ba6 0x1aae39786aa90f7 0x1eda43ec7290d79)))) (q (q (q (w 0xde4200487f8c3a 0x220e31187b69103 0x193a442c43109dd 0x15e42cf48879092) (w 0x1eb431287b69113 0x19ae335867e9117 0x143233fc3bf0961 0x13cc3bf488d8a42)) (q (w 0x7fc10185a0911f 0x16741ce85409123 0xe7c2d048938b3e 0x18f438148958736) (w 0x1f6426187c6912f 0x93c2ac47698ed2 0x1cbc37547c7848a 0x10023ecc7190e5f))) (q (q (w 0x111c25c4899870a 0x227638e870a9137 0x14405c468d8d1a 0x15742ce489f8096) (w 0x16741f085829143 0xe0c01548a38b42 0x229e38c85f2914b 0x22a608681090015)) (q (w 0xb9a455c4050801 0xa7c10c82610cd6 0x22b639086288cd7 0x22be0df80030caa) (w 0x1c22458c2130436 0x86413047098e52 0x18ac31480029167 0x18ae43787008c53)))))) (q (q (q (q (q (w 0xdb2380c5c30b5d 0x36c00548b5884e 0x190434948b7803e 0x1a4e2e186088c83) (w 0x143a45cc2ff0be1 0x202c39248bb83a6 0x15402b855a9017 0x22fe1de8402917b)) (q (w 0x230602880530ab5 0x1642453c521114d 0x155a461c41d04fa 0x170430648c58ada) (w 0x23262b6860c918f 0x19aa465c4710bc9 0x157446348cd83a6 0x170430848c78b56))) (q (q (w 0x234638286f0919f 0xb6c30648d38d1e 0xa7c19048d58c26 0x236610c854c91af) (w 0x8642a688d30645 0x1bb639486ec91a7 0x184a46dc4f30a9d 0x1c7437748dd8aba)) (q (w 0x1c2e2d585490e16 0x166a46fc641063d 0x19a412e48e18a66 0x238e0e982e68cd3) (w 0x182a472c5c10be1 0x38443248e78abe 0x1eda474c4b1096e 0x184c3dc48eb85fe)))) (q (q (q (w 0xd0c477c55d11db 0x23c6191854d0672 0xde4479c48106d9 0x2c22e88f588fe) (w 0x136c3d583bf0762 0xefc3d548f78eea 0x42c3ba800b09b6 0xd8447b48f9821e)) (q (w 0xe541c448f791f2 0x1dd247dc47f11f3 0x23fe26e88fd86c2 0x23de47b89018f52) (w 0xdb247ec4d711f9 0x121c47a890388da 0x23f447b87ac920b 0x23fc20087a891ef))) (q (q (w 0xa423f846d0fce 0x23de47b8021004a 0x240401480210806 0x240622d84b891fb) (w 0x1b7a483c55f0b1d 0xe0420146df8e3a 0x1ea421288628e3b 0x242e02783fe9213)) (q (w 0x114c0058909096e 0x12c4486c7a908ba 0x135c26d87ad0f56 0x23f447f83610eea) (w 0xd0c3b248f791ee 0x23fe240890891fb 0xa423f490f87d2 0x219c25c4911804a))))) (q (q (q (q (w 0x244e3d587751222 0x243c3d684d309ae 0x245604d83fe921f 0x1dd426d84b10f55) (w 0x215c47b81ef122a 0xa41fe4917921e 0x243c48b89198042 0x137426c8912921f)) (q (w 0x21d2487c90f0f52 0x1dd243ac7a9012e 0x7bc3d5891509b6 0x242442b8919121a) (w 0x120448788f70f52 0x244e243836c921b 0x170c19c86110f71 0x1a2c2f883210b82))) (q (q (w 0x19f432186390e32 0x1e6c14f82e70cf6 0xbfc25b812702b6 0x122c24487530f6e) (w 0x23dc3c481c90c32 0x116c3da84dd0eea 0x243c48684d90f56 0x1ea401484028c73)) (q (w 0x1dd426a845d10ea 0x1eb426987ab09ae 0x1dd4474890f0c72 0x1eb426984d70f56) (w 0xec447946398c72 0x136c3d687ab0cf7 0x7bc1b1877509ae 0x18e447b838106f2)))) (q (q (q (w 0xee41b6467d8052 0x12d422e84530016 0x219c1b181ef06fa 0x13643ba87ab0052) (w 0x23dc33e87a909ba 0x117425a467d8c72 0x1ea2487c155121b 0x135c26e87ad0cf6)) (q (w 0x117423f81090eea 0x145233dc67d0c72 0x115c1b683b30a02 0x79c23f820308be) (w 0x1ea43ba809b1152 0x19ec3d584d909b6 0x14c005867d11ee 0x121c3d6409b8c72))) (q (q (w 0x1eb248bc4d3122b 0x424243877509ae 0x245c3d5845d08fe 0x14c005867d0136) (w 0x9c40f7409b8c72 0x100204dc8f70136 0x1ea43d681ef91fe 0x19ec3d584d909a6)) (q (w 0x9c6005809b0cfa 0x245233dc39b0801 0x19ec3d4891589aa 0x9c604d867d04e2) (w 0x10943d584d30f59 0x24543d48401077e 0x9c404d867d0c72 0x135442d87aa8cf7))))))) (q (q (q (q (q (q (w 0xfa40f7485b89a6 0x1eb404d867d03df 0x26e31c827110b6 0x13643d583b911e5) (w 0x9c442d87ad0cf6 0x26c3d442718c72 0x2104488409b84e2 0x19f4200809b0c72)) (q (w 0x19aa138c09b0042 0x1e6c3c287b100de 0xd8c17f83b70e7e 0xdb43db81b106ba) (w 0x12240c787b50ea6 0x12bc22d848b090e 0x1e240e4891108a6 0x94010863911ee))) (q (q (w 0x1eb426e87750136 0x1ea426c87ab09aa 0x1bac478409b84e2 0x8242a042718d12) (w 0x1ecc31cc59b0b3e 0x1bc42a6855d0abe 0xd0c191868f0c7a 0x19ae238836c8c7b)) (q (w 0x19ee3d6818909dd 0xec43d5816309a6 0x1ea426c87aa8cfb 0x244a344c3b3076e) (w 0x13543d6868f8902 0x24143d646eb8f52 0x1bac1de87ab09a6 0x19ec3ba46eb8d12)))) (q (q (q (w 0xf6c3d484dd09aa 0x1dd233dc3db0cfa 0x11fc1c184d710ce 0xf2c25788f50f5a) (w 0x1bac02b867b0792 0x19f61c1847e8cf7 0x13ba478c4af109e 0x1eb43ba88f38356)) (q (w 0xf2c26984db07b6 0x13743d448f78f56 0x23dc0a388f10eea 0x1dd2478c6eb00ae) (w 0x1ea41e684dd02b6 0x19f400548f780ae 0x15c257815d1223 0x136c1ae877482bb))) (q (q (w 0x19ec47b815d0f56 0x1eba0aec6eb11e2 0x1ec428088cd0a3a 0x1edc1b682ff0d12) (w 0x1ed4244848708ee 0x1e2422d845300de 0x1d4c25a879b0f0a 0xd741b183610e7e)) (q (w 0x1eac0c781b1035e 0x135426c87750f5a 0x19ee0ae809b09ba 0xdb400583a11149) (w 0xec41df845308ba 0x1ea40ae809b096a 0x12641b646898cf6 0x183438c88e48933))))) (q (q (q (q (w 0x9c417f87b90c86 0xe0410c87b70c7a 0x4c420087b10912 0x1d4c1ed83dd0766) (w 0x1e6c3c287890eca 0xd840d581af120a 0x121c0c7835d06c6 0x134c26d87ad0eea)) (q (w 0x19ec3d486890f56 0x5761d2861902ba 0x136c3ba818b10b1 0x9c63d5890502ba) (w 0x9c430cc3b10d1d 0x1dd422e887484e3 0x11fc26984d70f56 0xfa41fc82710f5a))) (q (q (w 0x62c277427182ba 0x57423f846d0fce 0x13543d684dd0eea 0x2a1fcc2710f52) (w 0xfe40118867121a 0x13743ba815d00a6 0x9c43d484d90f56 0x23342ad87b082bb)) (q (w 0xbfc11787af09fe 0x1e240e0851b00de 0xd8401b820d0f0a 0x56c015879b06c6) (w 0x1dd40c7815910ce 0x242421984dd0e7e 0x1ed40ae809b09da 0x12da01bc75306d2)))) (q (q (q (w 0x13743ba815d0312 0xdc1fe84ef0f52 0x1e6a01bc7b702ba 0xfec3d4409b8432) (w 0x13bc0c5877509ba 0x5742458489006e 0x56e22d84530d1e 0x1dd40ae818d096d)) (q (w 0xdc0ad890909ba 0x1a3c244848b08b6 0x15643d8403788a6 0xde01b847e82b7) (w 0x1ea43ba88750805 0x11fc26a84d708ba 0xde0ae80370f5a 0x21d422b890907f5))) (q (q (w 0x57426987ad0806 0x136c3ba84d90f52 0xde23f80370f56 0x12c2138c0e10961) (w 0xdc3d5847702ba 0x18f61b0878887f3 0x574277818b07fd 0x136c3ba84d90f52)) (q (w 0xfe2321c8ff07f2 0x23a21fcc64309b2 0x57426b87750706 0x13543d484d30f56) (w 0xde1fc80370f5a 0x22a442d809110e5 0x13543d484d70eea 0x56425c80370f5a)))))) (q (q (q (q (q (w 0x135c3ba88a910b6 0x1ec20aec0370f5a 0xff21fcc7af09e6 0x120434788630762) (w 0x36c0058027090e 0x137425a87a9116e 0x57401b88a90eea 0x12d402b84b0804f)) (q (w 0x231c2a44027804e 0x9c23c803682bb 0x1a3c1da83fc804f 0x134c3d687a908f6) (w 0x42426c88751152 0x9c3d584db0eea 0xd8c3c24037806e 0x1eb447f80368973))) (q (q (w 0x9c3d584d909a6 0xde468854c804f 0x163a0b2c42502c9 0x218412e44258cd2) (w 0x19a638386708c87 0xd9c00188ad0d35 0xa5414e88ae8ce3 0x1a2616d85e88cf7)) (q (w 0x13ba21bc43706d9 0xce4309469b8736 0x1c1e238860c8dd7 0x12da42cc41d09d5) (w 0x116425a485b876e 0x21ce1de83fa90c7 0x2a452c39508fd 0x1932456c10b0222)))) (q (q (q (w 0x170c40748b78e52 0x233640384e6918f 0x129c472c87d0e61 0x134c31084bf0c36) (w 0xe9c1d5867091e3 0x12c402b83c8874f 0xc742d843ab896a 0x17042f643c98a9e)) (q (w 0x157c2a448f78a3e 0x741cc803491ff 0x243629885a08733 0x1fbc35ec8b70d79) (w 0x186a45bc13b0956 0x244e38287358e6a 0x10da24cc4930931 0x1c1436044378862))) (q (q (w 0xea42a784a70de2 0x60c3fd84ea8d83 0x17ca378c06d0826 0x11fa367c5210d9e) (w 0x12fc25547fb8702 0x242e02b890a922b 0x139a398c7310c35 0x155248bc4a90d76)) (q (w 0x246e1d989198ae6 0x2476291841b0b15 0x1aba412c82505d1 0x602357c3f51226) (w 0x1b43ff491f8ffa 0x77429a85169243 0x249620584ea9247 0x1fba493c1ff03d5))))) (q (q (q (q (w 0x1ca439849298ffa 0x1814393c7270e53 0x24b625f88cc9257 0x492352c6a506cd) (w 0x244c381492f805a 0x8ba489c58b0e07 0x1ce2498c2b70012 0x24ce30d83250c82)) (q (w 0xfea341c6990d05 0x8c1fd4935880a 0x201c272493787fe 0x24ee1a183209273) (w 0xbb249ec19109dd 0x4ec499493f8d06 0x250e16485ce9283 0x145a4a2c5210a11))) (q (q (w 0x16e24a3c53903ba 0xd9a4a4c5d70556 0x104449c469f8d3e 0x252e1c2851c9273) (w 0x205e28a88170a39 0xc8c345c7290d15 0x25362e9860c8e53 0x12c24a7c13b0649)) (q (w 0x4ec2554951876e 0x11fc083849e92a7 0x1a8e351836692ab 0x16dc2df82d30bd1) (w 0x15a611e856892af 0x142428781f70a5d 0x256e210863892b3 0xc82361c6d30d85)))) (q (q (q (w 0x1641e3468b8d16 0x1832369c5570aaa 0x201c274495d8bb2 0x186c47284a8900f) (w 0xcb4122822e91cb 0x257e298859a865b 0x1c6a4b0c06d0305 0x135c41d471b8c46)) (q (w 0x22e631288b89077 0x24523f7c4db0fdd 0x189c415491589a6 0x20de31188369057) (w 0x1bc242cc62710b1 0x134c49646f189ba 0x245e2698916925b 0xa367c6250d9d))) (q (q (w 0x18d400146338c66 0x18b631680028c6b 0xa317c62f0005 0x19540df40038c62) (w 0x195632b81be8c63 0x6fa32bc659037d 0x19740df46598cb6 0x9063338240837f)) (q (w 0xd9a32dc69d06cd 0x1ce430d43678d42 0x90638282408c37 0x1b5a323c6990c8d) (w 0x1c8c316465d8e42 0x195639186548c5b 0x1c3a32dc7230cb5 0x1c5c31746678e2e)))))))) (q (q (q (q (q (q (q (w 0x195e38b86568c5f 0xa34cc7170d3d 0x1bf432c40038dfa 0xd9e37e83668cb3) (w 0x18ca34ec6cb0d6d 0x1b2c35146338d96 0x198e34b86628d3f 0x22da31ac6970c69)) (q (w 0x674378469789b6 0x1a8e310892c8d43 0x38c35bc3870015 0x7042a085a08d97) (w 0x24ea36bc583049a 0x15e431c46f18262 0x149c294880c8dfb 0x1c0e381858e8e0b))) (q (q (w 0x12da387c6330cf1 0x4a419047178772 0x16e423785be8e43 0xfd444381828e47) (w 0xfec02983ca8e73 0x9342c143cb8802 0x16022c1c59b0b42 0x20363068611049e)) (q (w 0x10cc443c1b709dd 0x24b622385ba916f 0x184a381c55f0e05 0x924147493b87ba) (w 0x166c2cf86130a6a 0x111c25a49638af2 0x11fa4b3c12712cb 0x1c9c3044969870e)))) (q (q (q (w 0x1bc42d384a892d7 0xd3c30845a78c12 0x156c123858492db 0x1b4a4b8c55512df) (w 0x1f6447f49738ada 0x1f662e184f30e36 0x2a4bac36f117d 0x25de257890b126e)) (q (w 0x162a3fec7fd12c1 0x177440649798abe 0x25f609384b692f7 0x25c24bfc5dd0c19) (w 0x4c42d34981877a 0x130c25445a78986 0xb6c30949838256 0x261e16d85e4930b))) (q (q (w 0x3c235fc89d0d7d 0x26260bb817301aa 0x184a4c5c02308fd 0x14b24c3c60d130e) (w 0x18d4353498d83fa 0x264627885b0931f 0x71a37dc6370df5 0x261a4c9c28d0516)) (q (w 0x157c30249958e0e 0xdf429985148c0b 0x266603c8634932f 0x16724cdc4f10b59) (w 0x1b621cec59f073a 0x267627b84510d3a 0x15524cfc4fb12ad 0x250c2f949a189f6))))) (q (q (q (q (w 0x268e22a85b69287 0x250c2f649a58bb2 0x269e2ed85b89287 0x26362f6898d0be1) (w 0x15524d4c351038d 0x21324d5c56f076e 0x213625884b708ba 0x2ea4d6c10508fd)) (q (w 0x117400549af87be 0x16441ec85689363 0x1ba22b4c5210b16 0xbcc28d49b38c6e) (w 0x26d61be8533114a 0x12da302c5c30c09 0x1542ad49b78786 0xe5c28b49b9896e))) (q (q (w 0xcac30949bb8a3a 0x15b441188c8937b 0x212e42581809047 0x26fe1cd839f107d) (w 0x270608281010015 0x168a4e1c43709dd 0x8942c249c58aba 0x162a4e3c55b0aaa)) (q (w 0x12044e145658aca 0x271628f89c49393 0x79a4e5c34d038d 0x15e430640298052) (w 0x111c1d2815c939b 0x14520aec4b5096e 0x166a014c5170052 0x15524e7c56f086a)))) (q (q (q (w 0x14ec1b649d18ade 0x1234241836c93a7 0x15dc02a822e93ab 0x14522bbc5550ab6) (w 0x125c1b649d78a6e 0x8140e34497893a 0x15cc1b6449d8492 0x276e0a584b493b3)) (q (w 0x27762ef83090bf5 0x184248cc3b71231 0x26f24efc5df0692 0x16aa4f0c85b0ae6) (w 0x14524f1c733113a 0x147c28649e58a3e 0x27a61a9861293cf 0x155a4f5c243051d))) (q (q (w 0x10dc41f49ed89e2 0xd441a981c693df 0x27ce20285a093e3 0x18424fac4610b7d) (w 0x3e40c049f7849e 0x27ee1ee84b093f3 0x183a4bcc41112f1 0x15e44a649fd8af6)) (q (w 0xd0c2d349ff86da 0x28062b7836c8b4f 0x2052501c3810a29 0xecc1b64a0588da) (w 0x2826123822e940f 0x282e1b784f30a11 0x22c506c0850015 0x284616a8354941f)))))) (q (q (q (q (q (w 0x16ac2d882c50ba1 0x284e2378814858b 0xdb250ac97b06d9 0xa5c2d6497f92fe) (w 0x15cc4c34a178b92 0x1441ff4a1986da 0x28761e0855b1437 0x25da4e8c3b313a1)) (q (w 0xef440a84b701c2 0x14a40e7850a92ef 0x287e1d283fe839f 0xffa510c02103cd) (w 0xecc3f84a238782 0x28961ee859a8fe3 0x289e210853110ae 0x22d2514c3b307f5))) (q (q (w 0x14ec2c148b58842 0xdb2515c36d084e 0x1c1e2b689bf0e0e 0xf2a516c2490c1d) (w 0xf7436b4a2f86f2 0x28c616782b68daf 0x18e2512ca250b05 0x17042dd46d78dae)) (q (w 0x200e40185f29467 0x1c4a152c6770549 0x147c2c146778d3e 0xffc1b783b10a12) (w 0xdbc455469f8802 0x28d61c284028e27 0x252a51bc21d0a9d 0xe1428d4a3983ca)))) (q (q (q (w 0x11b42314a3b83ca 0x38406d87fa947b 0x14541cf8816947f 0xdac2bc89869483) (w 0x275e1bd89d69487 0xdb2522c1ff03cd 0xc342fd4a4787c2 0xdac2c0430d8a72)) (q (w 0x292e0a1818e9493 0x229a526c5210b21 0x1a4419148a79002 0xe544df83ca8d23) (w 0x1ac437943cb86d2 0x166c2fa860c949f 0x11b41d54a518af2 0x107c24c4a5386da))) (q (q (w 0x179e23885e694ab 0x295e1cf82090a85 0x205a52cc1310951 0x13ec2ad481789f6) (w 0x29761a1860a94b7 0x19f41c1846d1031 0x21421783fe94bf 0x4cc09b863494c3)) (q (w 0x4d409c863294c7 0x222621a888894cb 0x2912533c3b30fe5 0x2792134c02104d2) (w 0x11c44d149e589e2 0x1842522c4fb1347 0x9c425b4a69859e 0x16f615785bc84e3))))) (q (q (q (q (w 0x1aee27386bb094d 0xe6233bc6771285 0xe6605d80bf040e 0x250e0b980d502ed) (w 0x25be4d084fb12dd 0x16e2535c39f06d9 0x167a156c2ad0bae 0x242c0054a6d8492)) (q (w 0x4ac26d818294df 0xe0c045840094e3 0x9240f6827294e7 0x224a0f6c3550382) (w 0x972449c1c10506 0x19a412f4a7590d6 0x29de1ed84408cd3 0xada53cc0dd0015))) (q (q (w 0x29ee2df85b705a6 0x181a420c8410801 0x116c2df4a7d8ac6 0x16dc16985be94ff) (w 0xadc2df4a8188b6 0x79a540c45b1502 0x145628a851d0406 0x2262541c46d0cf9)) (q (w 0x28242aa4899812e 0xe7c28d4a098ab6 0x2a1e1c0851c950b 0x16ba544c3810a29) (w 0x15742ac468d8d1a 0x147c2854a8b874a 0x2a3e38485ae951b 0xb9a548c86b04b5)))) (q (q (q (w 0x21043fd4a93853e 0x2062420c3810e3a 0x23e254ac46d08ee 0x147247cc47f0046) (w 0x28ba54bc0210046 0x12da517c3690736 0x23742a64a99828e 0x2a6e2028a1e91bb)) (q (w 0x1002431c86306d9 0x109e2138583072e 0xc7a2c1c5310a2d 0x152a54ec295067a) (w 0x280254fc21909e6 0x19840ec4895912a 0xc9c3084a018c5a 0x17ea550c5d30b72))) (q (q (w 0x2a84535c83d14d6 0x174c2dc85b701c6 0x2a8e2b9860c9543 0x174c55189a31541) (w 0x8142d085849543 0xe7c2fd83110382 0x156c24b836d0fce 0x29ac19882ad0aae)) (q (w 0x16e42db80e31542 0xf742ad42ad9346 0x11dc28a43118aae 0x147224bc0050456) (w 0x8bc00581e30d96 0x38c19882b7038a 0xda42b7853f092e 0xc4419882b70386))))))) (q (q (q (q (q (q (w 0x147429f449781c6 0x11dc131826d0b3e 0x15541dd83db045e 0x70c0e285fb092e) (w 0xc4419882b7107a 0x16dc07182ad06d2 0x1f439d42638b72 0x1ac3a042ad80de)) (q (w 0x982156c2ad0eee 0x1f43ff43318cda 0x14fe35187aa892f 0x1eb43ba819d0e7d) (w 0x1b2e47187848cdb 0x155a39dc4cb09cd 0x10441f8483d8ae2 0x237e46f861a91c7))) (q (q (w 0x29ae3d4807d0ee9 0x20ca552c6330cc9 0x1eaa419c5b90e46 0x55c0054aa78752) (w 0x13ec28e415382a6 0x2aa627d851682af 0x178a4fbc9f70c19 0x10743e145e38c26)) (q (w 0x13043b747c38826 0xe7c2a04aab897e 0x2ab62b6859c8a83 0x2abe31b86db09ed) (w 0x23ea558c3a907dd 0x132c3e74ab388be 0x183a555caab0ece 0x13cc3c84ab58ba6)))) (q (q (q (w 0x2ae601880c0956f 0x1da2496c5c11259 0x10e41b647699556 0x91c0e344398866) (w 0x110c1b484449557 0x111620884e88887 0xb3616b82cd0b71 0x71a16bc5210b19)) (q (w 0x26144644abb851a 0x14c42ce49858ada 0x177c1a4860e957b 0x2b0644e85b0957f) (w 0x1832561c56d0c1d 0xea42554ac58bbe 0x2b2621d836c958f 0x244e30f855f1225))) (q (q (w 0x150a565c3510c21 0x2b362fc820b073e 0x1de2567c2190a95 0xe543fb4779897e) (w 0x14e428b4ad1873e 0x8842a1802895a7 0x117c00542218382 0x16e4155826295ab)) (q (w 0x15bc299836c95af 0x7841ac822e95b3 0x2b6e02b816883c3 0x1eb256ec3bd07fd) (w 0x204439a485390a6 0x1bfc2c5481189e6 0xdac2c0861695bf 0x10ac21e82ac8b03))))) (q (q (q (q (w 0x17ec238889495c3 0xda421348959146 0x228e29e88a2884f 0x184a4fcc19313f1) (w 0x1340324ae38ae6 0xf6c1f0855880cb 0x1e2e03e878a95cb 0x19aa573c5e106d9)) (q (w 0xe6c309861107c2 0x254e26d895295d3 0x1a4a483c61f120d 0x187c47346938c3a) (w 0x260e26d898291cf 0x20b24b0c4dd12c1 0xe6c1e5482d89b6 0x111631384448797))) (q (q (w 0x228a4bcc62712f1 0x188c40948a38382 0x231e30e88c69027 0x24e2360c4d90d81) (w 0x78417a49398c4e 0x28400280a283c3 0x28e313891c8143 0x1112471c4d511c5)) (q (w 0x188c302444589aa 0x247626a89388c0b 0x16e22b4c6230ad1 0x262a2f4c7230bd2) (w 0x1c0b04939803e 0x13cc2854161800a 0x2bae1de84b69317 0x1d92576c3db078d)))) (q (q (q (w 0x26ec2a141a18342 0x1a1418149bb8a2e 0x10443e846858caa 0x155402c822e8fa3) (w 0x10543de4aef8aae 0xd0c3494af18e8a 0x155c188858495e7 0xe941d4815a8b0b)) (q (w 0x2bde1d484ac95eb 0xd257cc3a90a9d 0x178c4fe43a38746 0x170c3cb49fd8af6) (w 0x2bf629085ee95f7 0x18d251ac0991469 0x54425b4aff81ee 0x239c31589069603))) (q (q (w 0x178e2f1860e8c57 0x1792581c415120d 0x292630885e31492 0x1c9e30e87270d25) (w 0x1c94254892d0c11 0x182639b88010d86 0x2402496c29f05d1 0x21b2480c05500b2)) (q (w 0x1a34192486d83a6 0x12dc2588127088e 0x1a36036881c864b 0x20b440ec1290ecd) (w 0x14c40144b058306 0x2c262e985fa960f 0x202240ec13b1039 0x209c4164b0b8c4a)))))) (q (q (q (q (q (w 0x19bc1f84b0d84ba 0x1ac586466f84ba 0x2a46548861a961b 0x12d2587c42f0b41) (w 0x137439c4b1188b6 0x2c4e30f87348e73 0x1ef24fcc12913f1 0x1af44c147bd80fa)) (q (w 0x2c563f287b29307 0x20bc3c981d30fb5 0x157c56747db84be 0x2ec1038290962f) (w 0x1a442554b19817e 0x94412680be8d23 0x4ec03581829637 0x2c3610c8b0c963b))) (q (q (w 0x16122b2c4170ac9 0x131435242338466 0x1b6427b45858992 0x252e0f1894a963f) (w 0x18da0ebc01503ad 0xbec31b4b218422 0x1740b64b2385fa 0x287e0338a1e964b)) (q (w 0x9c2593c8d10a95 0xef449b4b29877a 0x2141df83fe9657 0x2cbe09b8628965b) (w 0x2b4a598c5310bf5 0x2c9c5894ad383b6 0x147c4504b338abe 0x2cd61d985589143)))) (q (q (q (w 0xedc2ac4b378ade 0x151c2554b398ade 0x124c21b45478c16 0x2cf607e86289677) (w 0x212a139c20f04e5 0x188426b813b097e 0x212e29a8aac89af 0x174252cc4c114b1)) (q (w 0x124c4e145d188ce 0x2ab62e088c88927 0x10e259fc47302ed 0x18425a0c4ef092a) (w 0xa7c3454b438ba6 0x2d1e19f8630968b 0x257a57ec62315f9 0x13c45674b49880a))) (q (q (w 0x2d361b789e69697 0x142c287838d0a5d 0xbf40e582e6969f 0x9840bf82ec96a3) (w 0x2cbe0998b2e96a7 0xd040e881cb0c62 0x24cc18f8a9d16a6 0x186c320868310d6)) (q (w 0x2d5617e88ae96a7 0x237a59ec0fb1679 0x197427a48df8432 0x17442d84b578c62) (w 0x13ec55045d18b5a 0x13d42e285ac9543 0x97a5acc6d9037e 0x1c43194b5b84ea))))) (q (q (q (q (w 0x38c15b4b5d80ee 0x2d862b6859e96bf 0x2d8e0d8843d09dd 0x16825b2c43d110d) (w 0x209c12e4b678856 0x90c126855896d3 0x16842be89d296d7 0x10d4564457d8b3e)) (q (w 0xc7a2bec57d13a7 0x102c1f74ac98432 0x1aa435283af06e2 0x1aa619c8616875f) (w 0x13ec4d3c2ab134d 0x1bee37d856a96db 0x2d3a5b7c5df0c21 0x1f44164b718dd2))) (q (q (w 0x2dd6216888696e7 0x2d0246cc3a911b1 0x22542ce4b418372 0x2dde29f87b8912b) (w 0x1f32154c70f0551 0x502387c7e3097e 0xaa20a0c62f0c92 0x12c0ba42a9819e)) (q (w 0x93c1248abc8c5f 0x1e1453587fe8c93 0x10443a547cd8eea 0x25aa3a0c7c30e82) (w 0xa342d0474b897e 0x1dc23e1c42f0a7a 0x23ac3a9478b8f16 0x23ae03e81848fc7)))) (q (q (q (w 0x21a24b5c5731669 0x1044404486983a6 0x27ce28f89f2966b 0x2de63d4806f0e7d) (w 0x2dee3a784bf0e85 0x1bda3bcc7790f05 0xa4c3454b7d8c52 0x2e060ff859c96ff)) (q (w 0x201c43e83d10955 0x5ca1e8c4bd0e62 0x1c0b44b8380c2 0x18c0b74b85800a) (w 0x2e0e1a98b82970f 0x2e261f3894315b5 0x4925c5c0ef02dd 0x7fc0604b8d81da))) (q (q (w 0x5340a4800a971f 0x2e265c481729723 0xc3e18785390bf5 0x14e613a8067017d) (w 0x18ca5c9c4bb0d49 0x29dc4af4b95827e 0x2e5609e8b94972f 0xc12423c8470ec9)) (q (w 0x8644a043058ca2 0xac614982b10f36 0x253a328c1970ec9 0x13043b249418432) (w 0x2e662bc895e929f 0x824121c243038d 0x2e760e9898a9737 0x1e8c3bf8b1d0e91))))))))) (q (q (q (q (q (q (q (q (w 0x2e7e0f389ba8e93 0x2e41ed8033087d 0x15742124ba1817e 0x1d243e44425841e) (w 0x66e0cd87528e93 0x164412f852b1401 0x1bc3a1452b84fa 0xef450447438f76)) (q (w 0x2e8e23486768f77 0x255a5d2c56d15dd 0xdac24f4ba79346 0x2eae0a784b29753) (w 0x156a5d6c3811481 0xe5424f4baf845a 0xe0440c4bb188fe 0x2ed61b789549767))) (q (q (w 0x247440085ff15bd 0x2b7e20885211026 0x1c6420b841b1745 0x200458588cd1026) (w 0x4ac3ce4ba38a42 0x542954bb78ec6 0x230e29088c28a57 0x19641b385670145)) (q (w 0x172c2e683030d0e 0x159438c871b1006 0xc0e40086ff0a42 0x97c09b81330a55) (w 0x9f420e87ff0306 0x1cdc31f819d00d6 0x186c37f886b1186 0x13cc0ae419d9002)))) (q (q (q (w 0x14ae10c88da82bb 0x82428b4565874a 0x20e412e456783ba 0x17362e188128b97) (w 0xe8a343c1591621 0x94c58a43a3841a 0x20e626c8ab08e37 0x249246dc4d314b1)) (q (w 0x188c16b492589aa 0x230e31188c285af 0x1d2a4fec1c513f9 0x137424b474b8c42) (w 0x1abe26c86ae892f 0x1a7a26ec4dd0ff9 0x1894492469f95ba 0x249626c8ac68ffb))) (q (q (w 0x2c7252cc5d91019 0x187c3814ab189b6 0x15f6145857c8e07 0x1a32269c4d30e95) (w 0x13541d744d989b2 0xac626d82b0875f 0x24e226ac41307e1 0x4c43b544db947a)) (q (w 0x125624a89c28d1b 0x2c5c41b8835155d 0xc152474b8abe 0x1f765d187dc854b) (w 0xffa557c6a706e9 0x1a3a132c55904ca 0x12c2563c45b12a2 0xd0c3904b1588b6))))) (q (q (q (q (w 0x10ce219868e8e43 0x29c2579c4c315e5 0x1e743b1873d00d6 0x198400081d88e7b) (w 0xb0c0f986550cea 0x250419182610476 0x21444308219105e 0x609d864d0c9e)) (q (w 0x20ba0ecc73d0ee5 0x11c45d8465580de 0x117c159810b0b76 0x19d60cd87748cc3) (w 0x1ed2100c20103d5 0x1cfa2e6c7b90b9a 0x17343d9473d834a 0x14fc3ee45cd8f5e))) (q (q (w 0x134e2e184d28fbb 0x29c625880570015 0x1f7422d8661096a 0x17342d284df0f66) (w 0x27b22e6c3610cea 0x96c28587b1041e 0x73413d855d0abe 0x225c43086e1106e)) (q (w 0x1ee42908b130606 0x1e1416f81130f5e 0x7363d9835f0b9a 0x1ea2181c4bf11cd) (w 0x2e443b245cd966a 0x54e0a98775032e 0x1ea230ac55d0c29 0x106c5c947dd8cbe)))) (q (q (q (w 0x106e27584e70c6a 0x2e0c58c483781ea 0x1d940d9805d13db 0x13ac27384050982) (w 0x19c03b88370ea6 0x1b3431f873f105a 0x200439b819d07a2 0x1dd43d5813b1252)) (q (w 0x67601c87850f36 0x67241bc0851445 0x7341ac836105be 0x67459a87dc833b) (w 0x108c5c5836c833b 0x2144f684298852 0x12ec2b447dd80ba 0x238c1b883a909ca))) (q (q (w 0x29ac3d4841107e6 0x1dd40cb87650fba 0x230c39f83610cea 0x1cdc36686ff0d62) (w 0x17f43d787ab1002 0x1d4a2b4c1910f0a 0x9d4396473d8e7a 0x1ea40298ba10822)) (q (w 0x1d9402e87dd096e 0x19d43368775032e 0x64426f87af06c2 0x6760e6819d0ad2) (w 0x20b403b80710835 0x1cdc1e886cd0c7e 0x1ec21e8c13b1002 0x12dc1d283bd0a56)))))) (q (q (q (q (q (w 0x173439886ed1746 0xd843ba83d10f56 0x3143cd87850bfa 0x26a40b8441b8016) (w 0x5b2295c0311706 0xc2c0e3806106a6 0x39c2958125060e 0x1dd407f81970eca)) (q (w 0x6441b086750cda 0x137c3d7800b0836 0x65e0ce8359039a 0x67607381b30249) (w 0x20dc1fe8a0b0f61 0x2e8c59a84050f52 0x1ccc36f85211616 0x200437f88c30e7e))) (q (q (w 0x13c3d787850bfa 0x50c3b243fd80ae 0x3141e884c10eea 0x9c42b287b087a3) (w 0x1ea41e887ab102a 0x17f44668ba3166a 0x2c39886ed01c2 0x1ebc3cd878507fa)) (q (w 0x2fc5168b1887a3 0x1cb416b84050aba 0x1a121fec8010dfe 0x17041fe827b04f2) (w 0xb7c40188130592 0x230c39f81130a42 0x1ebc3c288010dfe 0x13c1b086750322)))) (q (q (q (w 0xbd21fec3d10092 0x19d40b1819d0402 0x106e06d80df06c2 0x52c2b2c6510ee9) (w 0x106c39f456982aa 0x200c37f82f71186 0xff400585691002 0x1e143d7852107a2)) (q (w 0x249c10080bc87a3 0xd641e8819687fb 0x65e1af87b3039a 0x1eaa0e6c4550b75) (w 0x2c942b243d1929e 0xb3c168819106c2 0x2e0c0e3441b857a 0x1eac57b87a88ad3))) (q (q (w 0xb440ba45cd8f62 0xb4615989f482eb 0x286a0cbc1970f6d 0x20443d8465180b2) (w 0x1ee23eec7af0f6a 0x24a43ba494f8d46 0x3cc08789ed8f36 0x153c50f87a8821f)) (q (w 0x8642798b73105a 0x27d63cd87b10eea 0x1bb439b863f06c2 0x1e1458584050e62) (w 0x282e1ac87af0f6a 0x43c50dca3d11f5 0x245858405143a 0x43e1ac8a0b09fe))))) (q (q (q (q (w 0x43a4f6c0f313d9 0xac43ba410f86be 0x129446e4a0b8f62 0x86446f89330672) (w 0x1bf41b648dd8526 0xbd446e87488dfb 0x249c0e38205051a 0xe7c2cd85a10af6)) (q (w 0x1e6c4a789a70dfa 0x233458589ed080a 0x1cdc31f84fd032e 0x1d263c287310dda) (w 0x1d2246eca2f0df9 0x43c27e83611346 0x20fa087c35f06b2 0x1fd420288c911ee))) (q (q (w 0x253c3a4c7331616 0x1ed2087c10f032e 0x10141b087af13ea 0x18fc40086cd09d6) (w 0x1e1439886ed0e6e 0x115c00547f586b2 0x2c22f895691ef 0x1bf456a88a4924f)) (q (w 0xd844d189ed124e 0x43c0cb84eb080a 0x200436687f509fa 0x9144fe492786b2) (w 0x253c4abcba5118a 0x65c493835909fe 0x123c2b7895a929f 0x42c33088fb10be)))) (q (q (q (w 0x249c4a7800b08be 0x43e087819709be 0x43a330c3a51269 0xd7c3c2410f86be) (w 0x24d62b88892924f 0x2e92087c10f0f55 0x181a4a7c8c5048a 0x1ec24adc5ed138a)) (q (w 0x2274376815d82ba 0x1ed439987310e92 0xf0c4d847498f5e 0x111c4f184f30f62) (w 0x1ee42e184b5096e 0x271608787af0f6a 0x29a20f5c89103d5 0x1d2408742d385a6))) (q (q (w 0x1ed23a4c197138a 0x1d220aec7af02ba 0xfea3a4c10f1622 0x132c3b243fb916a) (w 0x53c4e2c8cd0f72 0x2c0a589c493db 0x27163a48b7713da 0x1fd61af87f50f55)) (q (w 0x13fc3fa835f12ad 0x1fd61ac8197138a 0x27b617b81eb05e9 0x1ebc3cd8a9f0f69) (w 0x1cc437687850f62 0xeac22989870aba 0x27d6521835f14de 0xbd42388a110c21))))))) (q (q (q (q (q (q (w 0x217c0f5857b1762 0x36c070814b132a 0x101452189f501be 0xd6426f87491012) (w 0x65c4e287f506be 0x184c0a5835493eb 0x22f4449800b130a 0x1fd44fa856d12ae)) (q (w 0x65c27f89c506b2 0x3842df47f58e92 0x116c538489381be 0x203c20289ec938b) (w 0xfdc1e349ed9012 0x1fd44e2874887ef 0x17044f6410f821e 0x37c06d80e10b76))) (q (q (w 0x1fd43a48197021e 0x264c336410f86be 0x106c17a474989be 0xff43a48359060e) (w 0x1742178085017e 0x19b40c8800b1436 0x19d4083856509be 0x134c3dc43fd86c2)) (q (w 0x5c419c87b50f56 0x15a220dc5650322 0x14ac0ce83070616 0x39c20d80e7020e) (w 0x19d4336856507fa 0x6440cb84df06c2 0x10bc48543fd821e 0x137c336800b1436)))) (q (q (q (w 0x2c3a20dc675020e 0xc1c18585410e92 0x23ec21781eb05ea 0x41c20d80df01c2) (w 0xff41b086750cda 0x7ae087819709be 0xe942238a6111f5 0xc2e25f89150952)) (q (w 0x864394833902e5 0xff63ba813b0f62 0x208a20dc42f106d 0x23ec22384ad074a) (w 0xc2c3dc83fd0836 0x1e6c3d587750276 0xff602e873110fa 0xff220dc42f11b9))) (q (q (w 0x6440cb800b020e 0x159426f866d0cea 0x3921fec10f06c2 0xacc07f80e708be) (w 0x19d42b2835907fa 0x7ac08783610f0a 0x16fc22385cc87fb 0x1eac27e8a0b0836)) (q (w 0x106c2b685588837 0x1eac18587b9090a 0x2b6c02a8107032e 0x19b433a81270016) (w 0x54c398887d09be 0x28cc2f84153821e 0x804092430b85ee 0x354070830b05ea))))) (q (q (q (q (w 0x1c640a980df01b6 0xd8433a87851002 0x43c0c881eb07fa 0x19d438b885e81ab) (w 0x43c06a83610016 0x13fc4ab815c82a7 0x2cc058895a82bb 0x6740b8816f0672)) (q (w 0x1ee42e188c705ee 0x1c9444e86ed02ba 0x200439987310e32 0x137c33681910f6a) (w 0x159433a80e701fe 0x3540a9835906c2 0x3545888197021e 0x3541b08565109e))) (q (q (w 0x13cc57c40b1821e 0x1d940d1873e8167 0x2c61af80b081ab 0x1eda07fc42f1659) (w 0x118c33e410f8162 0x136a0a9c0071506 0x2b3417a415d800e 0x67654385b50a36)) (q (w 0x23d20d1c5d90399 0x73620f816508aa 0x7ae159845f0b7d 0x122424084870df9) (w 0xf0c25842018856 0x26521e1c3ab0617 0xff6244868f07c2 0x1a3a20dca750e19)))) (q (q (q (w 0x15bc34744a98766 0x121c25488570c72 0x107c52c816489a7 0xd6c3c244db8856) (w 0x12045638a188a57 0xdac22c83aa8a83 0x246048818e8ad3 0x228a386c159136d)) (q (w 0x2c1c298851703fe 0x1fd64b287008e93 0x200241bc3e10aa9 0x1f8c3c44801804e) (w 0x1f1449287ce909f 0x64c3ba47df8fbe 0x1a420c9c7650ea6 0xea401381310686))) (q (q (w 0x228e01388cc8d23 0x4c40138b7f0c11 0x9c0e983308c13 0x18261a186088663) (w 0x2792466c0810015 0x20e42a4897906de 0x1cac355872f112e 0x239c2af84110e4a)) (q (w 0x8bc2ac46ab8752 0x1cbe2af88d88e57 0x1eca44bc3a911fd 0x20943c448839106) (w 0x1eb2473c027109e 0x15b41ce48f58aca 0x245631387b291ff 0x1eca39ec73d0f59)))))) (q (q (q (q (q (w 0x1ee24adc7a90822 0x260c0ec487f90fe 0x1e743d387630ee6 0x1e761ad879a83b3) (w 0x29ac3d783310f11 0x17403082308f4f 0x1eb424886748463 0xe1c0f1851c92f3)) (q (w 0x1cce01387328a3b 0x19a24c1cad106d9 0x1cfc38d841500de 0x9c47246698f66) (w 0x26de2b6861291cb 0x27161a68349038d 0x1bc6579880b0de1 0x6120c0c0270301))) (q (q (w 0x9c2754185804e 0x139e01384e689d7 0x61a0c1c0270305 0x9c4154187804e) (w 0x12ae01384aa9017 0x13a2253c027094d 0x9c27244e9804e 0x12b601384ac89cb)) (q (w 0xfca1f8c02707e1 0x9c1f743f3804e 0xfd601383f487df 0x21623ffc0270ffd) (w 0x9c463482b804e 0x1b3e01386ce90b3 0x203a412c0271049 0x9c30d480f804e)))) (q (q (q (w 0x1cc601387308c37 0x1cd239bc0270e6d 0x9c4994735804e 0x247e013891e918f) (w 0x20222d3c0270b4d 0x9c4894809804e 0x204601388109227 0x201a499c02713c5)) (q (w 0x9c4094807804e 0x19be013866e9027 0x2c12495c0271255 0x9c39349e3804e) (w 0x1a2e013868a8e4f 0x2c2a4f2c02713f1 0x9c59949ed804e 0x151e013854693eb))) (q (q (w 0x1c0a46fc02711bd 0x9c5a94703804e 0x282e0138a9093f3 0x1f32434c02710d1) (w 0x9c39447cd804e 0x248601389208e53 0x2e8a508c0271689 0x9c2e54a1b804e)) (q (w 0x229e01388a68b97 0x135250fc02715bd 0x9c39d44d5804e 0x200e01388028e77) (w 0x1f72058c0270161 0x9c2e647dd804e 0x65e01381968b9b 0x1cb2511c0271669))))) (q (q (q (q (w 0x9c494472d804e 0x23ae01388ea9253 0x43a35dc0270d75 0x15ec2f34027804e) (w 0x167a087cabd1662 0x2b222b8c57116d6 0x1ec43b2879b0686 0x164c36945e78f72)) (q (w 0xec442b45938862 0x215c21189d4945b 0x28ce02e816e945f 0x29861d482190cdd) (w 0xfca534c4311731 0x12f42744a6f80fa 0x4a40c14a71880e 0x2a465b4818494eb))) (q (q (w 0x192e32586cd09d5 0x34623280d10ce1 0x11ae23580c70ce1 0x29b254fc45d0ff5) (w 0x9344864ad58af6 0x31c0c04adb92be 0x1b32063c0f5022e 0x18942728adf9002)) (q (w 0x2d605a817695e7 0x61c57bc6530c35 0x2c2e4378730960b 0x18c0b781210185) (w 0x1740a2816e9627 0x2c960e18542963b 0xfda596c219118d 0xe5443943f787b6)))) (q (q (q (w 0x9f43f64b338736 0x2cd620a873e8fdb 0x1afe2d886bf0959 0x1ee234fc42b0d3d) (w 0xa243d94b458b86 0x10ec21a897e96a7 0x4ec09588468877 0x2da603683f0908f)) (q (w 0x15aa35ec6bd0959 0x122443f4b6b96fa 0x97c3c2485390a6 0x1acc329818290ff) (w 0x1ec4586877496e7 0x1eb2586c66d0e7e 0x27344294915922a 0x22d42cd85f5122a))) (q (q (w 0x122448a848313aa 0x245442989d50af2 0x272c3074b7d8912 0x258a4e5c853157e) (w 0x2ecc2bc859f04d6 0x120424386fd06da 0x2df444588830856 0x14f44e5426b90a6)) (q (w 0x2afe56a81c69397 0x2df6429861311aa 0x1ed2422c8450f69 0x2b2434649a39346) (w 0x2bc5d9468d8f92 0x1a3c1b585790b3e 0x13bc42984891106 0x80444147c984d6)))))))) (q (q (q (q (q (q (q (w 0x80624487c910a6 0x2df43e4c57913a9 0x9ac48a87c310a6 0x2452100c2011116) (w 0x804135842f085a 0x1d12135c7a90403 0x11942708699081e 0x174418e8925095a)) (q (w 0xa0c33381c7057e 0x15ac3c286f90512 0x20e457c82150432 0x1ac436186ed0e12) (w 0x17f428486e30dba 0x161c44585eb10a6 0x13cc13583a9122a 0x113415186be881f))) (q (q (w 0x87410a8b6a889b 0x199e354832289c3 0x138457c86f50c82 0x1aa61d485fd089a) (w 0x1b0444e84690b55 0x21c457c84490dde 0x4fc09e862909c2 0x103c1b883730d52)) (q (w 0x24542c388530bfa 0x1c2a207c4f304d6 0x227425182c508d2 0x199a162c5490dde) (w 0x1132270c13f043a 0xb14253444d827a 0x1c543528449095a 0xdc4270844d0c6a)))) (q (q (q (w 0x1b0c28585090032 0x1bbc37986410dbe 0x14f420785490dea 0x167c2cd851f0bea) (w 0x13cc4ea83cf0af2 0x17ac48a88530bfa 0x6613583a91116 0x1ed42e989cd13a9)) (q (w 0x214c3d58019058b 0x294a00cc9151116 0x1ec400c848d14a2 0x2454445820110a6) (w 0x294438340198f5e 0x245444588530032 0x166c2fa89ca8033 0x1e6c3e489151116))) (q (q (w 0x245444588530032 0x643e4895e8033 0x6648a888b10a6 0x1e6a1e7c20116f1) (w 0xc9c309440f86b2 0xcb42ac8b0c889b 0x94c429861306c2 0x12d43d5820114ee)) (q (w 0xae400480df01c6 0x9d4226879b057a 0x214c2cb8ac5129a 0x641cd888b122a) (w 0x83c10c815a81c7 0x7fc17a80f31522 0x17dc3ba866d038e 0x184c30683610492))))) (q (q (q (q (w 0x214c2cb8ac504ea 0x641cd8a77122a 0x103c44580e30402 0x1ebc43686b281c7) (w 0x14041d4851707e2 0xca43d585590f62 0x71c4de81ff096e 0x101413586130492)) (q (w 0x165c562894d04ea 0x222c48a859910a6 0x80400c839b14ee 0x16b20adc0e30f12) (w 0x1564278820f0836 0x1eac53087b1174a 0x17041aa83651532 0xa7c309860d0492))) (q (q (w 0x38c3c4815b0f36 0x1014135820114ee 0x2b1413a82530736 0x24542cb894d0f6a) (w 0x264c00c88531116 0x222c4298597158a 0x274a071c019122a 0x2454445815b8906)) (q (w 0x17d42ce426b8032 0x9ac22083e10c1a 0x222c100885301c6 0x38e00c839b122a) (w 0x38e071826b079d 0xa1c1e7cac5038d 0x245444588530506 0x16742fa89cc8837)))) (q (q (q (w 0x9ac22083e10836 0x641cd80e30f0a 0x804429888b122a 0x64218868e8033) (w 0x806240801881c7 0x80442985030df9 0xe7c00c80e30912 0x1ebc29a8abe8403)) (q (w 0x184c46a80e30402 0x38e071859b10a6 0x214c07185790d1d 0x1fbc3cd40e38032) (w 0x10e4277420186b6 0x220a20dc1b104d7 0x6600c80e30912 0x1e6a071c9270f11))) (q (q (w 0xd8c04f4441853e 0x2a9c1f8409f831e 0x129e5b983f0889b 0x1ce2270c1b50ec9) (w 0x12c425a83a5024e 0x14f609381828a13 0x1eb22cbc57b13d1 0xea43d845998cea)) (q (w 0x4ec35e882c8bef 0x19d603581828ccf 0x1f6c3d088690f0d 0x1ace00c87fe8d53) (w 0x6440046bd80ce 0x1b0600c88068d7f 0x1b4e2aa83db0da5 0x15ec46282450c25)))))) (q (q (q (q (q (w 0x16b444e87328dbb 0x164440086fe8dc7 0x182626186088b23 0x1cc2377c019118d) (w 0x1bd643e86f38032 0x1cda37ec7090de5 0x64412470b8032 0x1ce658586068e2b)) (q (w 0x1cc23edc0191265 0x212439a47ff951e 0xde01b87349003 0x1c2a26ac3a909a9) (w 0x21260c088258c7e 0x1682056c0ad02dd 0x10d406148538a6a 0x39c0b7443580c6))) (q (q (w 0x220e00c88a290db 0x222e0e181c50521 0x1ce248ac8d10e69 0x126a39cc55f0c3e) (w 0x644344933835e 0x272e20884ea937b 0x12b24f4c4c10955 0x6d424a45a98b52)) (q (w 0x2a3e4db850094a3 0xda548c08d0801 0x2bdc0c140378752 0x2b161db8b00957f) (w 0x12b2564c0190c35 0x25143d74af98752 0x3c10a88ae928b 0x247c0c18323007a)))) (q (q (q (w 0x1cc442887370c7e 0x103420486a49617 0x103600c88088813 0x1cca4f4c13113d1) (w 0x170c49547338032 0x150624385409257 0x1d8a2a7c9150a9d 0x1d863b0876712a6)) (q (w 0x1d8e3e5813b0f49 0x186a0cdc19b0f59 0x642a74767927e 0x237e00c88de8f97) (w 0x282a463c29f118d 0x9142ab49158032 0x2bdc416493f8c26 0x22d450988c895ef))) (q (q (w 0x26e61de89b89427 0x24a24d7c3db135d 0x14c1fb4b0d81f2 0x2dae0a4816c87ef) (w 0x2d2208c4110d9d 0x1f41fa40b5816e 0x1b3e27986e2816f 0x126224bc019092d)) (q (w 0xf7c03246e3916e 0x2dce1dd855880cb 0x28ca3bcc7790ef5 0x64447a866d029a) (w 0x1d0457887d496fb 0x64405c866c8e83 0x201e3bc88068fab 0x2a1c38e83c10a01))))) (q (q (q (q (w 0x4ec000818296ff 0x2e0e20a83f28003 0xc2618485d71661 0x2e2e20183db0801) (w 0x12ac3b083430f9d 0x1934428887d0642 0x1ed2326c81d13c6 0x643d887af0d9e)) (q (w 0xe0c1d884028d9f 0x114c25a47618132 0x20761fe84ee8f9f 0x17662ec84590b75) (w 0x1d943ba81950e7d 0x2e462e985b690a3 0x20f20cdc1130335 0xdac52c4225844a))) (q (q (w 0x1886310873a907b 0x272a39dc1a91639 0x189405849cb8c4e 0xf0e33f83c28163) (w 0x217a33fc4c30d21 0x10ac269469186d2 0x9e00c802689a7 0x2c4a396c6230e59)) (q (w 0x189c50f4a598366 0x6760ce87fa943f 0xffa473c01911cd 0x2c2589c42d011a) (w 0x188c45340b18bd6 0x1f7600c87dc8c47 0x24aa087c1c5021d 0x189c511461d8c3a)))) (q (q (q (w 0x150624485408c4f 0x1f322c9c42b0b25 0xe040ce47cd8032 0x1e9e00c87a6833b) (w 0x1aaa158c0190561 0x55435b46ab897e 0x116c3438b1108fe 0x1a1e1c38a4082ab)) (q (w 0x12d235bc81b14e5 0x291c1ff432b8656 0xd0453e43938726 0x12b40938172914f) (w 0xf161ed83c49257 0x1e6c3ba8a6b0ccd 0x2e6c2cd4a238f56 0xc442b786d30b3e))) (q (q (w 0x1d5407c878c948f 0x58c02481768eab 0x2e0428b416382d2 0xbfc407478d8a6a) (w 0x2be609d8af894fb 0x278e4f18bb70305 0xad622f82b50b7d 0xf3258ec04f02d1)) (q (w 0xb041544b8180a6 0x125a154c2ed05d6 0x5cc47a4b9381f2 0x291c4b94b9b8322) (w 0x1edc20887b292e7 0x10463d687a90f5e 0x172e156871b0b95 0x2e865a1824f1299))))))) (q (q (q (q (q (q (w 0x2bc61f888e315e1 0x293e2a48a4f07e1 0x217a325c64b0305 0x201c3bd4ba380c6) (w 0x1cfc26c879a900f 0x136600c87ab0f52 0x1ef43bd4bb78eea 0x2b7e00c8ade8f7b)) (q (w 0x2b2a5dcc10101c9 0x58c0b84acb8bb6 0x1554555855a82c7 0x121e24386389777) (w 0x1eb25dec019118d 0x175c56b40d581aa 0x2efe140866c95af 0x176c16989030b75))) (q (q (w 0x102c2c242d3838e 0x71a481c4e709d6 0x1b1a140c281050a 0x39c5b5428587b2) (w 0x2dae45b868e8d8f 0x21a2335c69b0cd5 0x1bc234dc01904ea 0x29343db46f1853e)) (q (w 0x293600c87b30f5e 0xfc25e0c0190e69 0x6426e4bc38752 0x23820cac19509bb) (w 0x86439448e18af6 0x1ecc31187ae978b 0x37c06b816e978f 0xa1c42540df857a)))) (q (q (q (w 0x1cfc38d8b02857b 0x1c559484b8f66 0x85c03a83309567 0x7f40fa850a842f) (w 0x7f62ba893e83eb 0x15d655e83e11219 0x184a49fc4fb1125 0x176c3084b038af2)) (q (w 0x238428d8891038e 0x2c0c1b6837d0a66 0x26ac523437d95d2 0x1d4c0d087ac8a67) (w 0x238655b87928343 0x1c1a523c2191041 0x2ccc1b64ab79486 0x194c1004b03940a))) (q (q (w 0x137c0cd80190c36 0x8063a9878901f2 0x24b4008803b0281 0x20ec0c080c705d6) (w 0x1c7c32986470d06 0x1ee42e186210be2 0x642758405107e 0x31e07c84df0336)) (q (w 0x3e4341892d0f39 0x1cfc1388a0e8283 0x256c40583bd15ba 0x101428f80c70f66) (w 0x1b5438f84eb0be6 0x6410087ab0282 0x66c42787890f6e 0x11aa063c75309be))))) (q (q (q (q (w 0xbac00880710722 0x20ec0c08119022e 0x2b2432986470d06 0x6427584e707ae) (w 0x2b7c07c84df0336 0x1e243a980c70f0a 0xecc1fd40c7909e 0x200208bc85f090a)) (q (w 0x219c58841198032 0x2d820a0c45b1272 0x121a0cdc82307ee 0x23c41ee87ad0912) (w 0x1eac1d283f7078e 0x1eb40d28b768403 0x15bc42f868f0ea6 0x66c3dc82010ab2))) (q (q (w 0x21a410782750e36 0x1400c80670662 0x1e1401081570f5e 0x504043873f012a) (w 0x24e42238023012e 0x199410f41418c7a 0x4e4532813b034b 0xcc44348b05046a)) (q (w 0x1e2409d840e8403 0x186c3298201030e 0xd6c26c43918032 0x22404c873f0332) (w 0x122c3a981410eea 0x6407c820087ef 0x2f1a100c7530f56 0xe440c881151386)))) (q (q (q (w 0x1e241ac879b15ee 0x19c1fb87850402 0x1ebc00680190a8a 0x11b43d581410eea) (w 0x1edc24587531272 0x8401181570912 0x1a8409d879c8403 0x22404c873f0f52)) (q (w 0x1eac0a087750032 0xe421fbc2010f5a 0x1d941a78b7702f6 0x2e6a0bdc7ab0256) (w 0x1042207c5991746 0x18c0cd885f109e 0x50405089390156 0x8043d68b7707ee))) (q (q (w 0x11ae010802302ae 0x2bc427819b0821 0x2d0c23581730366 0x1d940bd840f16ee) (w 0x151403381270256 0x24e43d58775001a 0x2843c282010f5a 0x1ebc1ac83f70282)) (q (w 0x2be010802302ae 0x256c4308b5b0335 0x2ddc0c1864b0c9e 0x5043ba801900ce) (w 0x74c10087ad1272 0x55c3d783590f12 0xfdc3c280210046 0xd3c571412b815e)))))) (q (q (q (q (q (w 0x1ee425f88e482f7 0x23d42cc885f02f6 0x1eac00c80af0256 0x8043d68939088e) (w 0xdc41d340af8282 0x138c25d84ad07e6 0x2394065887d0d62 0x1a2c39887370722)) (q (w 0x6447a840f0672 0x1dd409d87ad0f5e 0x12fc41187b88257 0x192c48b83a512b6) (w 0x2e1409d812b1446 0x1ea405080af0f36 0x3400c854500ce 0x111c3d581410eea))) (q (q (w 0x55c10087ad1272 0xfdc3c280210046 0x199c330864a8143 0x1c1c3d940af8276) (w 0x4ae202841d1452 0x98412f8235043d 0x299436a866510d6 0x4ac32584eb0272)) (q (w 0xd643c481d316ee 0x1cfc33680af0f36 0xfdc3c280a10116 0x24e422382010f5a) (w 0x642a280670f56 0x5043ba87af001a 0x286010802302ae 0x12c2057c45b1271)))) (q (q (q (w 0x2bc050412b874a 0x186c3298a748283 0x66e02984b682f7 0x2c420bdc01902f5) (w 0x13ec460800b127e 0x205447c42018282 0x2c44027800b01b6 0x36e100845b0282)) (q (w 0x5062cc8b6b0325 0x1eca100c825030d 0x7fc58343719026 0x200a0ffc583157a) (w 0x142c27c86db1646 0x2e721c8c7350dc2 0x10942ad43a78a42 0x2bac3d543f78aaa))) (q (q (w 0x29144c1440f824e 0x3c416c81728823 0x2052212c00900ba 0x147c3f5446b88b2) (w 0x1ecc38d890689b3 0x83c13a8a0a89f3 0x191e2988a3a8c43 0xdb422c85d50b75)) (q (w 0xe1400f82f11716 0x2bc4208a3b0a6e 0x8bc0e280de85e3 0x6ec57283e305ea) (w 0x12241b68acd0922 0x7c0b0881508a6 0x21cc04580970132 0x140445f8aeb06b2))))) (q (q (q (q (w 0xe140f2800505e2 0x28ec32385371472 0x22b40ce8152803f 0x166206fc1e5000a) (w 0x7c06f416186c2 0x19343ba401f8c8e 0x5bc149876903b2 0x17e45c280f105ea)) (q (w 0x166c4a683591292 0x5843c28a3d09fa 0xec451483dd07be 0x26401081bb074a) (w 0x12442238067012e 0x297c539893713aa 0x4441c1867d1506 0x7e244801f000e))) (q (q (w 0x7e00f842113a9 0x1adc39f841d1011 0x1ecc3d681111506 0x7e00f84890032) (w 0x122400f849102c1 0x2661838b8c803f 0x1eb439f882b0f65 0x3c63e3872a81bf)) (q (w 0x1562088c1110cf9 0x64a0b0c3c10ca2 0x6ee47a819d8916 0xed402f865100b5) (w 0x2c7a02fc0851216 0x864417882116ba 0x2d7419884f6810b 0x9ec31881bf0cba)))) (q (q (q (w 0x86458b808504f2 0x514040818e810b 0xbc6046884083b3 0xc1e28a847d14f5) (w 0x2752037c06f1785 0x9452f43838aea 0xe165438a891442 0x8ba1dacb8b06d9)) (q (w 0x15bc2b8859f04ca 0x9962108b370766 0x1fba22cc45f0b79 0x424432447d81f2) (w 0x55429bc4b5021a 0x28c40ba457188b6 0x6a40ec4175856e 0xed61c083b483b3))) (q (q (w 0x16ec28880dd08fd 0x14462fa80dd8b6e 0x19ac59f80610b01 0x10e627788b70872) (w 0x184a2c0c9b90f75 0x16f61a685b78af6 0x202425d840b0d49 0x1cdc3688a711146)) (q (w 0x247c06684ac8bf3 0x191e39b86c3026a 0x12d4093812b094d 0x19360658aa4894f) (w 0x28a2327c0190e51 0x46441c441f883e 0x197600c88028ca3 0xf22330c1310ec9)))))))))) (q (q (q (q (q (q (w 0x112c2d843c9874a 0x1be431486990536 0x16242b586fb0dee 0xfc009823d03f6) (w 0x262c1308a0b071a 0x1cd4370861b10d6 0x153c1ea87310e12 0x13c4520429b89e6)) (q (w 0x112e2e1873887ab 0x1a2a2a7c4f3112d 0x2d2a2b5c61f0686 0x128c3ff461f8aba) (w 0x170c14f87271422 0x55e0ab87b48ccf 0xfbe1f784e30955 0x12f625d84bd10e1))) (q (q (w 0x1092271c4250e75 0x10960a2873b08e6 0xe62239cb430f69 0xde4548466b80c6) (w 0x27e21bcc81b06da 0xa74042467d8432 0x21ac468829f052a 0x21630d87350cfa)) (q (w 0x1ffa30dca7f0f69 0x1a8614f88c712ce 0x1d4a275c62509d5 0x10ac1ff462581f2) (w 0x16fe2df87b48d6f 0xc7a2b4c5690f69 0xa6419046f78cf6 0xea41fa43218676)))) (q (q (q (w 0x1bee55987b48df3 0x1ee43d8844b0f65 0x6403e8abe8e3f 0x164600c85908e53) (w 0x92e12582491311 0x1eca395c0191241 0xefc5d54731928a 0xa7c12c87668e6b)) (q (w 0x1ed212cc019118e 0x13ec56b473790f6 0x644678a7c8ecf 0x116e22d87b48f3b) (w 0x1ed2155c2ab0f69 0x175c3da42af855e 0x176e2ed87b48baf 0x1ed22dcc5b90f69))) (q (q (w 0x13ec3da45bb8b76 0x17962d285e489f7 0x14023ddc8310f69 0x16d43da45018b4a) (w 0x16ce2d987b48b6b 0x118a15dc5a50575 0x6427344638b4a 0x174e2e987b489cf)) (q (w 0x17ca2f8c0190be1 0x642f645f38032 0x17be00c85ee8bdb 0x1ed222ac4550f69) (w 0x117c3da446188c2 0x163e00c858e88bf 0x182a2c5c0190b15 0x642c6460b8032))))) (q (q (q (q (w 0x181e00c86068b1b 0x1392274c01909d1 0x169415c44e58032 0x17562ea87b48573) (w 0x13fa159c2b30f69 0x169446544ff8b4a 0x1fae4a687b48f8f 0x1ed23f7c95d0f69)) (q (w 0x267c3da4801907a 0x20262d289869007 0x1ed2405c9a50f69 0x6440747f78fee) (w 0x208e00c898c901f 0x169a391c7230f69 0x26843da45a78032 0x20c62d28a18904b))) (q (q (w 0x290a41cc5a51329 0x205c3da483b8b4a 0x20f652287b4902f 0x1ed2432ca810f69) (w 0x25bc3da426384c6 0x218e43187b490d3 0x204233bc0190ced 0xb343da48118032)) (q (w 0x20ce41987b4859b 0x1ed2438c8790f69 0x16944fe45e98bd2 0x21ee55a87b490f3) (w 0x29222f1c5a50bc5 0x2c243da48978b4a 0x22de53d87b49147 0x1a2a45fc9010f69)))) (q (q (q (w 0x2c443da468b8032 0x1abe00c86ae918f 0x1ed22a3c0190a8d 0x269c3da48cb96da) (w 0x23c64a487b491cb 0x1ed2480caa10f69 0xac43da490794b6 0x245e00c8a108563)) (q (w 0x1ed248fc0191435 0x6452e4921958e 0x1f762d287dc926f 0x1ed20cbc019032d) (w 0xb443da41eb83d6 0x68e0d187b485a3 0x24a24a2c5a512ad 0x16940ae49298032))) (q (q (w 0x54e2d2815282bb 0xff20e6c1cd0f69 0x6435d43fd8b4a 0x224e44987b48d77) (w 0x1ed2198c0190661 0x643344949962a 0x1ed400c86088cd3 0x43e2d2810e8c13)) (q (w 0x1ed2354c0190d51 0x27fc3da494d9722 0x257600c8b0a92af 0x1ed24b7c0191619) (w 0x6401b49839552 0x261e2d28a8e806f 0x1b3a184c3090f69 0x169451e46cf8b4a)))))) (q (q (q (q (q (w 0x20762d2881c9317 0x1ffa0aac1550f69 0x17643da47ff8032 0x26362d28b7e8bb3) (w 0x192a453c019114d 0x2e843da464b8032 0x267e56587b4932b 0x29f24d0c0191659)) (q (w 0x6457b49a58032 0x240e00c8902934f 0x1ed2403c019100d 0xb4c3da42b5856a) (w 0x85e00c821685a7 0x1ed21bec37d0f69 0x11643da49b995a2 0x27e600c8bc488b3))) (q (q (w 0x1ed249fc93f0f69 0x10443da40dd81ba 0x36e06d87b48823 0x17e2050c0a10f69) (w 0xc1c3da45f98032 0x188600c8620860f 0x1ed21fbc01907ed 0x136c3da49fd974e)) (q (w 0x15c62b887b489b7 0x2ada235c46b0f69 0x14443da45a58b4a 0x2be05787b48a23) (w 0xe42323c0190c8d 0x6414d43918032 0x199e00c86668537 0x21233ec0190cf9)))) (q (q (q (w 0x6435040858032 0x1a863b387b48033 0x5ba3b3c7e510fd 0x25043d847b58366) (w 0x1f963d587750f36 0x127c23b83a10055 0x256c526449f9762 0x250622385cc90ff)) (q (w 0x130c1a185470645 0x15431743238262 0x18442bc8ae68687 0x13cc59345478c26) (w 0x21ac564462f9782 0x282e20687ac93ff 0x1ec43d4867f0ec9 0x250c0b481728cff))) (q (q (w 0x22ae03388aa941f 0x1e8c3d08b9d0f0d 0x1e2414f86ce8f0f 0x1ec45ce87889423) (w 0x256c3284a198f5e 0xa7c4d04a1b8f52 0x288e2e0880e9443 0x181a0c3c079030d)) (q (w 0xda45d44a318aba 0x1a4c14286069477 0x48405d42858b86 0x1204383843e8d27) (w 0x116c1ed83ab06da 0xd5a51ec9490736 0xb541894a438492 0xc4e14985ba85ab))))) (q (q (q (w 0x1b020dac1b50935 0x17fc360449b897e 0x29162028af28bff 0x22d44e98a771291) (w 0x9241ce8ad5086e 0x29262bd87ef0c26 0x226a526c127122d 0x245c2d7889b824e)) (q (w 0x2b541ed879b053e 0x25fc399889d0b82 0x15ec30983390a76 0x16744fb8a490b7a) (w 0x14ee2bd86130492 0x167614f88df0f61 0xd8c3ba8129122d 0x1d943d888df0f0a))) (w 0x21e41a98339053e 0xd343cd8a490a76 0x16be524853b10f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,220453289410566),(12,8080196385067437056042),(15,136903090692231),(19,1117019163707097185),(20,8560329705972183711912),(27,486447589735653418),(47,936862535705043083),(50,111611974221965),(55,100949253950924861789822993),(66,37783101309035419481268255),(72,7637672709877644050571),(76,55315034689386229911437448),(77,102261762416683),(78,6420237140058287759494),(79,510079659085119510680716787846),(80,1058465768797167730),(81,13577312604388663763017),(86,63172277740117775260721295),(87,120406120915058),(88,1035928528602734689),(89,109412029908202684592807978),(90,7711585796857854591121),(91,12322780866295170981919),(99,74962071605560355104497695),(104,28110587807869520008265734),(106,123155772473377),(109,129207314276466),(110,9003060573691125588082),(111,1585399025263312928),(113,442414),(120,71335294236808805858263178),(127,1085487920612253835),(135,75264524642086874934255731),(136,115462613950599),(139,1085496716705710233),(140,335),(149,14698561611),(160,86871620329505),(169,981898528287678579),(170,1040451921117364338),(171,1058472919313989746),(173,136905372606609),(174,119856365101171),(176,1062978718636040331),(177,539798683504857145659517730962),(178,123709286916303),(186,56221766033153742198685836),(189,265729972281516046),(192,1288047087694594070),(193,1288047087694594062),(194,1288047087694561294),(195,10551893411576601034759),(201,86871888822305),(202,355801414938869777),(203,9150666050926625734753),(205,120406859178123),(206,123705662603297),(208,123155772538913),(209,139102516559986),(210,14905446625006609326090),(218,123708950945945),(221,10604478497),(223,222104838832168),(230,1013424829016227954),(231,13208413748962376736809),(235,10847144907794660253719),(236,716158662482206859),(240,571983915489858026226276548746),(245,124257096065138),(246,38219138714800128892264596842663231622),(247,123708951281806),(250,1612345298024603689),(254,139103993348269),(255,75264524664630714949877934),(256,17044175241230),(267,3800385095994014294027),(272,5030631863957386563715866889134251),(274,1085496717980688557),(280,8633859946850014077069),(281,9298240006267967193133),(288,128452353101016640017219596),(289,98967926169768),(293,64079710064674134237094040),(300,34758794277445106273533967),(305,9187577556224219463794),(306,8892389103253648261258),(308,100067437764751),(309,123709286514833),(312,14698496147),(313,792729752825872427),(320,98967926202513),(322,63140865400600210088290008187105935388),(333,2515303550009019421672902249234470),(338,17531416866987303042629638),(340,6287829244992428595538186706436102),(341,100617462112370),(342,927828394320977935),(343,99517816004722),(344,55314960695216860261900319),(345,100617327632498),(346,124257364500594),(348,837769598330101875),(349,819754100241612915),(350,9335137998015349252265),(354,139104932995186),(358,124257230561394),(360,1017933924591100018),(361,9334971345583723577458),(362,1116996623853338792),(363,13577348635934797389872),(376,1040445324047597713),(385,114852565058373787260248124),(386,4427475311459307946008),(387,4685796223563058870448514441199730),(388,9187564043223428407410),(389,129207314825355),(390,1121530463137489065),(391,1121530463137374361),(392,129207784546474),(393,134154512384051),(400,11585073224685896048666),(401,940939013525403961419945697309),(402,66196141630987508627423274),(405,120410617651387),(406,851278747542053002),(408,463901001343385614),(417,846770748727132299),(435,220457719136328),(440,131949516456039),(444,954876934147530897),(446,9335137995815051034738),(449,136905372786864),(450,8523413689381267292328),(456,299615947804099218073278840870),(457,1067469673812541582),(460,62871485144761566481203340),(462,132506990485680),(465,128103306305670),(467,886401642377635721902182293551),(469,1053962723422486732),(471,67797402372312750923445173886997069834),(474,1040448076048302222),(481,120410617774219),(482,1053962173599563979),(484,7505387883296789250697935456788507),(485,1139543211507310793),(487,1139547610761494696),(488,119857237205085),(490,1117024664486985827),(503,7018540696129529389610611375349786),(504,1504246261309063182),(505,1504246261309030414),(506,1504245711217672206),(507,581900130225930512271197724686),(508,128658296430691),(509,1085484072322023622),(510,139103322120307),(516,1837530776011939919),(518,6510215200),(519,129206508535835),(520,129208120082546),(525,123709286506641),(527,1058469621383405766),(530,5903674262249672941707),(531,9298244509316563935374),(532,517521504236119265368842838156),(537,15101206673),(538,72845344589573134576918664),(539,132506252378321),(540,626470204061668936626499461265),(541,9335174030111238922385),(544,102262299353139),(545,1080987069898670224),(546,12987016787981905813536),(549,4612231017211802509372),(550,12323406884785988689934),(554,14295916658),(556,1099002566040248434),(557,14698569842),(559,14161174642),(560,120410684416114),(561,981901281160478835),(565,1058466323251191922),(569,139104932561010),(574,86441553675610017862246425),(579,9150670557827942850768),(585,136905372737696),(586,132506251952281),(587,355810211233259542),(588,16711950540),(589,563003285842821152),(590,103916265439409),(591,614085967153614203947693752455),(595,66196436616743308373516302),(596,129207717454027),(597,1558296054712582170),(598,1558295504352788506),(604,1302574),(606,1747449987975569480),(617,1117025214511456463),(618,100949253977952506867752974),(619,309514329630138465305336471574),(620,1612416773058781282),(621,9335106467318923386994),(622,355801964828901393),(624,123705863905308),(625,524934939556557586977948573835),(626,193520556802128),(627,193520556802080),(628,1585320401323032608),(629,1585333595798110240),(636,111230030490288337657135151),(637,129208120270962),(639,15436898419),(640,15705333875),(644,66196436612234760943820814),(648,9187528014428221104242),(650,8523413684433464967302),(654,127008761045127),(661,1531950),(665,8892389113699075989684),(667,120410617405591),(668,7674566190327541407759),(669,9335174030110097776695),(670,1288114707726852110),(671,119855156830240),(672,139103993340123),(675,1139543210299195573),(679,896306371617738378730550288463),(690,86871888371745),(691,1040455771018895529),(692,1053962723623813234),(693,4612194957624229470234),(696,127008291151986),(698,1121528813870227632),(699,71032730754029767500349595),(702,1121528812594897041),(704,8670987648569691291822),(705,1121528813870399654),(706,1837537373954220104),(709,1657386792527921232),(710,1657386792527921200),(711,1657386792527724592),(712,62129386946608),(713,72846451650959024357851345),(715,139104395567261),(716,123155906756641),(718,8633594173442526470191),(722,1139547061341741171),(723,940939013525403965817992208413),(724,104576326593708772664172570),(727,9335137997464788115511),(729,134705409843314),(730,124808731189362),(731,139104395690157),(732,134155586650226),(733,134154512908402),(735,124258908258418),(741,4868288383930469227183953877917722),(742,12766200861180406939674),(744,921139219441970303187357696050),(745,139104933027954),(746,136905641074802),(747,136905640812658),(748,1139531116543623282),(749,139104664068210),(753,9335169523759611019379),(754,1117027411990839411),(755,94909975052706117683920943),(756,9298276030114096889970),(758,206716307144808),(759,1693419988130267192),(760,206716307144760),(761,206716307046456),(763,128648968003659),(764,1837521980388663328),(767,4612212999513684181024),(770,114852565094406983399596124),(771,1711436585663037500),(772,563012631691485213),(773,1711436585126035516),(778,139104597016685),(780,123709756661963),(781,124259512238194),(782,563016481593196636),(783,13356510187279153061935),(784,97318255058982),(785,66528037625912),(786,83566574952471),(787,62128917176352),(788,213856219643910),(789,37783101309053563100954672),(790,216055242899462),(791,517973337956999210),(792,213308745809960),(793,222652312666118),(794,224851335921670),(795,224853617901608),(796,9150670557827942711496),(797,3449143),(798,1302582),(799,3514655),(800,3547451),(801,1914056233065988110),(803,409868250168680467),(804,1121528813870096557),(805,3579028655864109285390),(806,1346604327673872390),(807,32989308600346),(808,481935193277063238),(809,3547423),(810,91277847339953085911261201),(811,218256548134952),(812,220455571390504),(813,216059672625224),(814,8121024568),(815,120410416038027),(816,85768014356507),(817,3350823),(819,37783396492986988374745143),(820,8855085730906832756774),(821,515045021133498247701884706958),(822,123155906691105),(823,24181431311148993462222862),(824,3099395317538511470598),(826,10551749296938616569873),(827,930968390707639553604031447112),(829,17833685210871661313736710),(830,37782879731931553494065183),(831,70729761208644442509500458),(832,1292563332980850710),(833,3547447),(834,2103172047373022330904),(835,1117024664487215239),(836,1135043461982617789),(837,32989308665882),(838,52176945458194211648724393209652174875),(839,1843404),(840,1646745),(841,62870046267196970477142156),(843,27808651491856696322809878),(844,218258695880776),(845,797193762584780814),(846,3318099),(847,7261726632733180496448369571192930),(848,1121525515335147634),(849,68725987041312),(850,224306009833544),(852,747786514375157185341655736334),(853,571966081251154743316013768764),(855,409871001766641678),(856,3514703),(857,17594266599438),(859,1085491219147604110),(861,3579082731498653696032),(862,78617229123606),(863,413),(864,53332488618016),(865,3514715),(867,56826413324833400894414988),(869,11437765008663691845682),(871,1053968764427460658),(872,3514721),(873,8707921672962785812686),(875,623996742093032377856596467912),(878,1139543212648317101),(879,3449191),(880,3481959),(881,136904298438801),(885,16980475965),(886,3416427),(887,32438948806682),(888,37783396492986988307603485),(889,416),(890,347),(891,6368825186185023938097789209231366),(892,12322906976431190360078),(893,1035941174060408946),(894,371),(896,13651153631026661179442),(897,563012083009585200),(898,36573880323514957748928556),(899,139104396075212),(900,3416435),(901,428),(902,129207314407563),(903,9298276025712023183453),(905,113808983597127),(906,30790016974870),(907,120410281820299),(909,131951059410991),(910,127007486197902),(911,9298240005711164497980),(912,11585118260681968443421),(913,124259109585010),(915,563016481593065532),(916,355810211233259546),(917,355801964828868625),(918,544997684231667760),(919,896306371543924372040243961903),(920,13208949747138566045766),(921,420),(922,986403781007876235),(923,1062978720179241074),(924,563013732679901244),(925,716158662347989131),(926,123155504037921),(928,1080987069696835665),(929,8043708236831480209423),(932,623997044324487282064853745838),(933,4237642543515028428393852329292736487647207468),(938,8043600154838469697559),(944,986402131606364295),(945,8855419042361449373723),(947,11142617126028152455182),(948,1135030266030686301),(956,9298167939323516395550),(963,7261682063565781206096727329161263),(965,7600878300365559554063),(966,1085497268072366249),(974,1139514067938369561),(979,8486430115495793778730),(986,5792971277609987088524),(989,842271545871089778),(990,8265069173412978876431),(993,1121528812259319953),(995,136355884990579),(996,139104932995309),(997,58830449360938),(998,927837191353401366),(999,14698586266),(1000,8486511142352177471567),(1002,67706339863979995392180257),(1004,37783396492999086157127754),(1005,63779392733266),(1006,1053968764359983142),(1007,856730678146176996341057290266),(1009,136349642858551),(1010,94909310897861870236352559),(1011,14228791499),(1012,113813010628689),(1013,139104932954226),(1014,11142342353119804121105),(1015,139104060350578),(1016,1058459725644046478),(1017,932357836364963985),(1018,111833718681880553656836146),(1019,1058473471284658290),(1020,14228750489),(1021,127007687565462),(1022,12987052816778052313120),(1023,63779392602162),(1024,1139542662825287794),(1025,76171477279255118197964914),(1026,3088695),(1027,76170591758938245439946782),(1028,1139547061006008435),(1029,139103389261938),(1030,1139544862251368652),(1031,8121122872),(1032,517972787932479526),(1033,66528239034471),(1034,129207314825423),(1035,74962256311735308865028210),(1036,116562125701262),(1037,116562259992721),(1038,139103321718899),(1039,129758144512043),(1040,11142297321521979711530),(1041,113652309244507547402813512),(1042,1062978720179503218),(1043,2482463),(1044,114363101986887),(1045,1585329197751205905),(1046,10551947470165694996494),(1047,11142315338119512449038),(1048,9335169523211465982067),(1049,9298276030114432434290),(1050,14020088512500382261301),(1051,1058470171273437386),(1052,139104865845363),(1053,1139547061341495411),(1054,129208120156274),(1055,1139543212648366288),(1056,127007485771918),(1057,123709756276890),(1058,1139547609016713330),(1059,851248505401106459),(1060,17594266632214),(1061,111230030490288337657126959),(1062,120410080518278),(1063,136351656902713),(1064,86871888756769),(1065,1085494517749383337),(1066,87421711769734),(1067,127007553347786),(1068,68727597850680),(1069,129207314784410),(1070,120410416455834),(1071,1671321),(1072,3481903),(1073,986400482003206258),(1074,8338914711901907861618),(1075,120407194820742),(1076,76171182131349938308202610),(1077,3547439),(1078,5903665253401217884300),(1079,3416445),(1080,1139547610090455154),(1081,1058466322915647686),(1082,87420973473870),(1083,98416693690502),(1084,9335169526508390031475),(1085,1139547610761625714),(1086,3416411),(1087,111230326070596812241903664),(1088,114363102470286),(1089,6510313504),(1090,132506252320928),(1091,123709018054801),(1092,1139543210634641553),(1093,131953543487662),(1094,13208413754460270542886),(1095,8633787858466026315806),(1096,132505111175335),(1097,124255217016946),(1098,76171514199765411257778348),(1099,626472622134709627167352127603),(1100,1040445877024710791),(1101,120410079911963),(1102,3449203),(1103,6494024117452704669832),(1104,132502963200105),(1105,1139547610493157490),(1106,14094508182),(1107,14020088509751536082989),(1108,10671546506),(1109,113812741693455),(1110,12282159242),(1111,1918659564040838266886),(1112,32340684347767820887670790),(1113,11142315338119445266446),(1114,132505379938511),(1115,8338874179505261527154),(1116,13872496542762679066649),(1117,13208332681418425950255),(1118,129207784136843),(1119,120407999996018),(1120,129207784038539),(1121,111225640025575111036100625),(1122,1139543212648317098),(1123,14698102898),(1124,139104597450987),(1125,9335110974215340597362),(1126,716152614832693382),(1127,16980082805),(1128,3481963),(1129,32644945066126123295170586),(1130,16980476085),(1131,11585073225236054728730),(1132,109411771653779054783848495),(1133,12765583798204147130397),(1134,5132063720829772909830683678605519),(1135,481918149437308975),(1136,8634112154473641828406),(1137,12322934001327489499150),(1138,1139534962821079154),(1139,1116992773346967574),(1140,120410080534662),(1141,10551893420373096783894),(1142,15839232124),(1143,12617482349),(1144,1121520564311597170),(1145,123709018071197),(1146,123155906789409),(1147,117112149459078),(1148,1035943376841785487),(1149,1035943376841785478),(1150,85770296074299),(1151,1139543212648112304),(1152,9335174026812368273522),(1153,15054128499941815476256),(1154,123708951330966),(1155,1058472919582457970),(1156,123709286916174),(1157,114363102093451),(1158,1121528813870252208),(1159,14698143891),(1160,945869731268804746),(1161,563012083009781840),(1162,26391433527334),(1163,517946946456313882),(1164,1139539913509396685),(1165,1139539913509298381),(1166,62128917282895),(1167,37481165033591828967596064),(1168,129207717552242),(1169,1085494518957400233),(1170,12765628834750780792858),(1171,1499182),(1172,409860003831472150),(1173,856711332602670283501880361034),(1174,11437499272096421175318),(1175,55616491349509745386070151),(1176,56221766037669437796352171),(1177,123708950962329),(1178,9150670557278186627245),(1179,14020088505352482938909),(1180,14094033031),(1181,139101979893948),(1182,15101198369),(1183,1058472916428152946),(1184,12766200861180743499802),(1185,846764701413171340),(1186,626472622171607639805522198643),(1187,1121523315976364201),(1188,14698496114),(1189,1040455772629491847),(1190,1139547610090717298),(1191,76473450479738993235148974),(1192,129207314825421),(1193,12765561280205473407007),(1194,74961665912330613857763511),(1195,9335174030109628235890),(1196,891425031574052344718489616454),(1197,131955220553809),(1198,2170366398229017461856369264246802),(1199,1121528814205984976),(1200,10551893412126692425745),(1201,76473450461714700194660496),(1202,14698102867),(1203,14697521179),(1204,127007687098503),(1205,1139539912234213546),(1206,139104597008541),(1207,3357573164031870754841),(1208,9298240006267967471818),(1209,76473450479738995181469876),(1210,1058466322848006215),(1211,129207314809039),(1212,136904231338017),(1213,9335174029561348923596),(1214,14698496027),(1216,76171182131347190535807180),(1217,1058473471284396146),(1218,139104396075189),(1219,1139543212111134835),(1220,64080005226082965445083276),(1221,119860928594035),(1222,8523328098445674242163),(1223,179771359182854),(1224,1666456664415027250),(1225,132503232192657),(1226,139104932438130),(1227,132506655146185),(1228,15089792453708613804042),(1229,1666456664482406450),(1230,4206317070399232958482),(1231,139100368904306),(1232,481917599077490714),(1233,15168348274),(1234,66528238559257),(1235,409860003831472142),(1236,1139514621117661341),(1237,1085496717980950733),(1238,115462009725063),(1239,7564079388915934544008),(1240,120410684342406),(1241,198465338834984),(1242,1085494517883805879),(1243,139104396075196),(1244,129208120057970),(1245,9150666051479267508390),(1246,463901001410535438),(1247,139104396075209),(1248,10268893322),(1249,132506252378272),(1250,139100906021032),(1251,76171182131347189529133243),(1252,16175079584),(1253,1585329197751590944),(1254,139104597450957),(1255,1085496718383489169),(1256,1085496717980852429),(1257,132505379938449),(1258,2040012),(1259,1121523315976560841),(1260,1139541013624946888),(1261,120410617389203),(1262,1139547610493149365),(1263,139104932552885),(1264,1139539913039519931),(1265,86446239720617418101612558),(1266,10551803352778528759833),(1267,1612416766616059942),(1268,12765583798203610259485),(1269,797232803033186448),(1270,66526963695648),(1271,9335137998015416770772),(1272,139100905865373),(1273,132502963167313),(1274,563012083009732650),(1275,16980541613),(1276,481918149437284378),(1277,130306826453197),(1278,1135043460707532914),(1279,303),(1280,30829600828698431366184966),(1281,127558852821199),(1282,129207314849999),(1283,1058462474557808840),(1284,8670987639222433071242),(1285,15033040928),(1286,932325396946477190),(1287,539798683504857145659517665418),(1288,8634112154473709068347),(1289,9335137998014544224463),(1290,9335174029561348849864),(1291,13651153627726985224245),(1292,108207494967663784778072111),(1293,8855364955734205489222),(1294,1058470171206344843),(1295,4612231016111619711055),(1296,4243233054552609906714),(1297,16442662968),(1298,9298244509318241714379),(1299,1121528813870244045),(1300,1058460275534569670),(1301,76171514199766512648708300),(1302,1040451924406165709),(1303,1121523314701451409),(1304,1711498158918238268),(1305,5903665253400882323595),(1306,1040445326933483655),(1307,13355924648406880313355),(1308,1040455772629557383),(1309,136354475909272),(1310,1139531116275417202),(1311,127007485812883),(1312,1117024664487215302),(1313,1135011022429913265),(1314,114907086069852),(1315,91277847448039477437923375),(1316,1139543211574141042),(1317,5903674262249538740366),(1318,698121168188039223),(1319,32644945174223510810738702),(1320,132506251927705),(1321,1053962723154034888),(1322,136904298864847),(1323,136355549880497),(1324,62871706577750794416890001),(1327,113809520967815),(1328,264946674421302480245042307086),(1329,1842004685268148230),(1330,1824007878944710662),(1331,1058459725644292241),(1332,9335174030110903509197),(1333,113260301246479),(1334,1085497266528559277),(1335,12322785372643577421855),(1338,10551803340134145040398),(1340,98416425255046),(1346,127007083511974),(1347,127008761307302),(1348,8523413689381267292294),(1349,129204025663563),(1350,1612416766616289318),(1352,936862535235395729),(1353,11437499272096421175334),(1354,14161666190),(1355,127008760782983),(1356,120410080534685),(1357,113808983597131),(1358,11585118260682304167978),(1359,1040451924338589843),(1361,139104597401805),(1362,164378196393990),(1363,119853948723275),(1365,130304208887976),(1366,139104396075125),(1367,1837511533753065478),(1368,86441553675605619815735313),(1372,62870636635070971071570062),(1373,1085466478122467473),(1374,1121528814205984944),(1376,1896078671618916402),(1377,1139544862318485692),(1378,1058466322714157213),(1380,432),(1383,13355929156955920621615),(1385,1121523315976298665),(1388,8892398125847945208020),(1389,1121528813870252205),(1390,1058466322915647630),(1391,353),(1392,8892344068353730928655),(1393,139103993176252),(1394,129206643695786),(1396,16980254908),(1397,129207314800794),(1398,981899631557959818),(1399,8707921672960638042284),(1400,827011653689239581708784320526),(1402,1062942976655351883),(1404,104576031409769848825667615),(1405,9150404784419448447030),(1406,13872496542763753201720),(1407,15089576277628300705802),(1408,120410080764061),(1409,129207314800844),(1411,75264524642109965081100456),(1415,1085495067438088337),(1417,1013423729169129617),(1419,109412398870107956040917039),(1420,594274089419844137426158207116),(1421,8744693534779314937998),(1422,8043618172539877081231),(1424,15089702393262884872232),(1425,1842038771873669164),(1426,1117024664621220021),(1428,129207314800787),(1429,1058466322915647623),(1431,1751932692720738310),(1432,1121530463808970936),(1434,79172421165135),(1435,1085496716705767594),(1436,1085496717511073962),(1437,136905372737745),(1438,1751930493697449994),(1440,15100747921),(1442,138546586230899),(1443,14314948153214964662301),(1444,1121528814205984849),(1446,1612416773058781222),(1447,891425031574052344718489354278),(1448,11437526291494759424041),(1449,97318524297328),(1450,299598718729367594470465421318),(1451,3911169165217732329512),(1452,8195009592078595304595239553302568),(1454,1823983689688825871),(1455,950361788171845811),(1456,1139543212648169648),(1457,132506251944081),(1458,132506251927697),(1459,1085495068646301872),(1460,12322785372643845726225),(1461,15100780689),(1463,139104932561077),(1464,1010267275345448851108805279782),(1465,1062978718434410635),(1466,123708950945937),(1467,138553095626784),(1468,113259361722383),(1469,9298140877039728304144),(1470,8264983605023549251617),(1472,1053962173398212751),(1473,12322933991431280402446),(1475,7563885732483294199953),(1476,39216647955993635042601702099306913932),(1477,113813212414094),(1479,62870378371646739346210952),(1481,2914833287466285522969),(1482,1824007880823758854),(1483,5050916749743348250800121921994896),(1484,9335174030110903369933),(1485,8264988108623579283489),(1486,108203104088588605979025455),(1487,614090803558139169737283010694),(1489,86321931624589),(1490,76473450479738993033724076),(1494,1117024664487215311),(1495,1058470170803527819),(1496,9150593983438795243670),(1497,127007821783182),(1498,74961665912330613857640519),(1499,8043708259925788590112),(1500,7748434236364347834515),(1501,1058470170803470504),(1502,517946396431958042),(1503,8264938578374802260001),(1504,424),(1505,12322906976431257542670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11bc3cd8a4d0969 0xe742d788c906da 0x21e419c834d0492 0x15ec524853b1076) (w 0x14ee14f87fe873b 0x16be0e287c713ed 0x16f60e2834d0bc5 0x183a4bfc0671379)) (q (w 0x27de3db857b1446 0x1fbc511c4370b3d 0x1fbc4e94a498af6 0x92452480d514da) (w 0x15ec2d789f706a6 0x29b41e88a448b5f 0x15ec24a87b70f5a 0x1f8c1a98191073a))) (q (q (w 0x1a322d7c5b70b5e 0xa7c48b894f11be 0x19043cd87eb09fe 0x15ec1b187851592) (w 0xd4c3248339073a 0x124a346c5af069a 0x1a3447a44938322 0x16dc2d783530926)) (q (w 0x2af41418b068927 0x1ac4de42838382 0x1eac5ca81be8b5f 0x97445981f903a2) (w 0xd3430945b78432 0x28421a6c57b0f36 0xce4462860f0b82 0x4c45de8917041e)))) (q (q (q (w 0xe742bd82df0f56 0x165c3b2834d09fe 0x17044cd82828263 0xd362bd860f10f2) (w 0x235c330c6610f55 0xb7c14f834d0672 0x2b2432081310b2e 0xd361ce8733113a)) (q (w 0x15ec1418649130d 0x16f41a6879a8507 0x15ec16f81310506 0xe741e886c08263) (w 0x167c20285970926 0x184a141c7ad0af6 0xa0e2bd82830492 0x1fbc30982491445))) (q (q (w 0x4c609882830af6 0x75e17481d705cd 0xa0e14580610185 0x802174c3951509) (w 0x9ec12f425984b2 0x5f459e86310396 0x141c28d87ae869b 0x1ac428f87671706)) (q (w 0x2b24385859110d6 0x10543c285870e36 0x224c46343958e7e 0x1704189439d90ca) (w 0x124e14485748627 0x1ee2283c36f1705 0x15ee3d58575897e 0x1f5a15cc2cf0571))))) (q (q (q (q (w 0x1c7c3db45bd8e1e 0x1a3647e87b88c93 0x87a387c55f0c5d 0x9f42d742398472) (w 0x1d9e506866c8b5f 0x136026805702dd 0x28ca3ebc4ad0f55 0x1a343cd47e38366)) (q (w 0x1d145bd84e88d1b 0x31e06387748e8b 0x1360c8804d11e9 0x11ee23d84851031) (w 0xfca299c9d10a65 0xcec5a348198826 0x4bc09688df0c52 0x72c0e88a21053e))) (q (q (w 0x20ae56f882a90cb 0x104243cca2713a9 0xfea46bc4fb13a2 0x26ac20843fb940a) (w 0xe041fd48fd89f6 0x4641fa43fb877a 0x27de22d88149337 0x2d8220fc41f0d1d)) (q (w 0x248c46588c50486 0x20cc0f0424389f6 0x7ba0f0c1c50556 0xf844e341ef8702) (w 0x167a419c4fb104a 0xc442188ad90c42 0x20f44dc836d102e 0x1e1427d87f70392)))) (q (q (q (w 0x98a0f1c15703c6 0x13ec0f182638bea 0x78e0ab81e50fee 0x9b4218c3110821) (w 0x78c27d851502ae 0x188627d843083c7 0x2b642a1836910d1 0xaac47888e50e46)) (q (w 0x188402c88251776 0x55c3fb820309f6 0x13ec520472383c6 0xbbc2fa85b890d3) (w 0x7842f445f589f6 0x164c17982ef0486 0x55c27d85f510d2 0x10c439181e30fee))) (q (q (w 0xc7c3cd41e189f6 0x90e2b9841083c7 0x782177c1650da5 0xdec50342f388ee) (w 0xd8c0db8bb686f7 0xca4196819106aa 0x7f446a84ef0b7e 0xbbc1bd82f30c26)) (q (w 0x90c3f7882500b2 0x7f631081e109f6 0x78423b84891005 0x78627d89a303fa) (w 0x13ec0e182ab0051 0x2eec0ee82b68053 0xa627d89830052 0x4e603981390305)))))) (q (q (q (q (q (w 0x26620eec0f515fd 0x7740c086b3026a 0x1d4c2cc85f90272 0x2b2432987750f5a) (w 0x77615885be826b 0x7f62a283f90f95 0x1bd42e6844703b9 0xfa43ba87a70276)) (q (w 0x7f42a284fd0942 0x27e20eec3a90432 0x90e25086610dd6 0x167a0eec36103b9) (w 0xbbe4d182b193a6 0x151427e872f0f66 0xfa45bc83a903fa 0x157437986ed0662))) (q (q (w 0x74c48a8275006e 0x1ebc0ee87890432 0x9ec37586f685e7 0x151427e82ef0f66) (w 0x1ec1f48b79042e 0x157456486410662 0x245413a8037047a 0x1ebc0ee878903a6)) (q (w 0x8640fe82f30f72 0x90c3dc41dd8752 0xfa42a282190cfe 0x8f42ae8036847b) (w 0x20dc59540378432 0x1dd211ec981077a 0x6663a9873f0332 0x1042085c10b153d)))) (q (q (q (w 0x1aea121c4fb1232 0xbbe3d687ab0aea 0x6444d789eb0b3d 0x209436983a505de) (w 0x13ec18888170ade 0xca44a742ef83c2 0x205c177856d0c26 0x77c223845b04c6)) (q (w 0x11fc18881e50036 0x10445d987f702ae 0x2a5c28e89b9107a 0x71a00dc4fb070e) (w 0x20fc1108aef03b6 0x19040f141db8a26 0x2b8c19c80df0daa 0x78e188820f017a))) (q (q (w 0x8861b486dd0441 0x4940c8826f03c5 0x14d410682090416 0x260c1108aef038e) (w 0xa4c15780d703b6 0xad40f585bf08fe 0x1fac0058a3b08be 0x20941ed83df0776)) (q (w 0x7841b483110ae6 0x6c27d82430822 0x117c4d18802824b 0x2c9401441db89f6) (w 0x70c5cf41e3856e 0xf7411581e30bd2 0x13ec20883690622 0x2ebc00d81db0016))))) (q (q (q (q (w 0x13ec2b7800b07ba 0x78e00d81db0822 0x172c15683f70ec5 0x2e6c05e87410e36) (w 0xd5c0148567041a 0x23040f085e9038e 0xa63ba878509f6 0x1f4130882713c5)) (q (w 0xb745cd83430f52 0x26ec2dc81c90d12 0x1dd401481c30556 0x1e142b781e306c2) (w 0x20941f08a1d0096 0x1641158227045a 0x6c0ed800b00aa 0x1044188820f06d6))) (q (q (w 0x71a014c1e109f6 0x12e27d894711e2 0x12c28a8477116d 0x241158227045a) (w 0x13ec20883110036 0x24c2025c1250052 0xabc13681e70382 0x7ac28885bf1306)) (q (w 0x12c005845f056a 0x1044188801b0052 0x186a014c12509f6 0xa445f88c710ee) (w 0x13ec00d84110622 0x1ec03a86288053 0x16607988408097 0x17b203ac1a91495)))) (q (q (q (w 0xdbc44641258a4e 0xa4c2e085b88387 0x4e459e84bc83b7 0x1034441863f0816) (w 0x26144b941e38e16 0x941c3815683cf 0xbfc32e401b8036 0x122424587e10eb6)) (q (w 0x46453740258f2a 0x55e4ff882e8233 0x7ae0d6808d031d 0x2642104c1090051) (w 0x117c5dc420b888e 0x203c1898714841b 0x89e0e2824a8443 0x1eb2121c3e915e1))) (q (q (w 0x1d92125c73f1056 0x282a0bdc79b02f6 0x22d4229873501aa 0x3fc35b83ff080a) (w 0x98e2028a0a81ff 0x206c0b2824b0f65 0x114c0dd890b116a 0x53c1b083bf0962)) (q (w 0x7b4309424b8cbe 0x12c4229839311aa 0x92c02a814f06b6 0x24c00283bf0e3a) (w 0x7b648b87888127 0x1a34093826d8f36 0x53c125835b0126 0xefc25b83bf1292))))))) (q (q (q (q (q (q (w 0x156450283928127 0x197c0278055077e 0x13c1df80fe84df 0x13f41ce40ff8cbe) (w 0x92c32f815f04de 0xabe12587888557 0x18d42918aaf1021 0x1e943d0878703a6)) (q (w 0x3ec3d882b79442 0x1b7c0c1800f055e 0x1c2c39988490c7e 0x49c01c83e90556) (w 0x9bc07f80930f0a 0xabe125865f02be 0x1dfc3b98a210739 0xbb216ec4fd0ee2))) (q (q (w 0x1dc0e982b70542 0x96410087a10f46 0x1ccc36f8ac90d06 0x9e4190834c84b3) (w 0xadc35487a30ed6 0x96407d80fd02fa 0x1ccc43586410dbe 0x1e243d982ab1592)) (q (w 0x9bc07f82dd055e 0x1e14125803907d2 0x57c0a781270126 0xefc38e865f02b2) (w 0x2a027c65f009e 0x18d2049c04f1652 0xb44d740ff80e6 0x15bc0b08264829f)))) (q (q (q (w 0x83c32741598842 0x5860d7849482bf 0x1ec20bec3ad146d 0xd4405a409b8136) (w 0x18ba05ac5650502 0x14142d641af8536 0x14c408788948497 0x130436884e6821f)) (q (w 0x9961a8854684b3 0x101c1f883d30d81 0x214a137c70b0d62 0x3d431942ab851a) (w 0x1eac09d879a855f 0xb7625f861c856f 0xbb2177c7290f09 0x45614f8a93022a))) (q (q (w 0xbce3a7819f0edd 0xbfe3b6819f0e99 0x24ba189c6f10ec9 0x3cc1754321820a) (w 0x2d445ab85ac865b 0xd3623d88408687 0x55e3e981570f3d 0x1cfc05084d50f61)) (q (w 0x1ac403387ab0f5a 0x2863d4815d0e16 0x290c121859f0f65 0x5bc0b986b101da) (w 0xf7c3f3870b1072 0x231c25b83a507ba 0x12143d480d50142 0x6341ae885f0916))))) (q (q (q (q (w 0x19c04380970922 0x262c23f40978322 0x1cfc5bc88188143 0x2841b782438f5a) (w 0x1ea4003870b0d62 0x51c1b1878514be 0x43404b818f01aa 0x1ac412143558322)) (q (w 0xdbc121c7a90e16 0x111c01485cc86f7 0xeb638586c308fe 0x1734256856f15e9) (w 0xcc438d820f0f56 0xefe38586c3137a 0xefc3a183ed0959 0x1b0c12183ad0f5e))) (q (q (w 0xdec23f84470e16 0x51c1aa848506da 0xd8c3c287a901aa 0x63c09383610f12) (w 0x43404b8a5f0d22 0x1b0c2e642438322 0x15bc43f43558e16 0x1e6c52387b10ab2)) (q (w 0x1bfc410820f0f5a 0x1e24564886b0d7e 0xf8c05c437b8f0a 0xdec3d740b98182) (w 0x64405c8275135e 0xd841b1849110be 0x122c121802d06ba 0x90e086809714be)))) (q (q (q (w 0x49c0aa802906a9 0xe1c23f8447031e 0x64404b824314be 0x233c346437b821a) (w 0xa7c48b87ff0672 0xdec05081470f36 0x90c1c3847f088e 0x63c3c4835d024e)) (q (w 0x1c0c8809706c2 0x21641794097821a 0x13bc42782ff07fa 0x6843a984890836) (w 0x11b40c8818f028e 0x213c32e87b68487 0x1cf428d84890a3e 0x25c12180870042))) (q (q (w 0x4341c380a108fe 0x2982121c361000e 0x1ecc3d587b1082a 0x19c43a879b0e7e) (w 0x111c1aa42f38e36 0x116c093818d14be 0x90c014838708fe 0x16440124243821a)) (q (w 0x13bc28f871b080a 0x1e1439e851b1392 0xd841b180870042 0x4340c88243031e) (w 0x13ba012c387012e 0x1c6c12e820f15ca 0x644564886b1392 0x90e39e868f00ce)))))) (q (q (q (q (q (w 0x1e1403383610d51 0x272438d835d012a 0x1e141218ac910d6 0x21c39e8191012a) (w 0x1ec204ac025012e 0x13ba121c79b1442 0x90c3c442ff8866 0x63c093835d06c2)) (q (w 0x43404a83630f0a 0x2bb447942438322 0x1d921bdc005028e 0x1d4c1bd873f033e) (w 0x297c0c780970e7a 0x13fc00282431412 0x2541ae8363004a 0xf1a0cfc191021a))) (q (q (w 0x51c0508aed0cd6 0x28240cf82ff0342 0xd8c1ae8a5f0486 0x64427f8095031e) (w 0x25c0868007000a 0x111c3eb4095804a 0xf1c031839908fe 0x49c00283a515da)) (q (w 0x6840a3870b0d86 0x297c0c782ff012e 0x67e0c8810d010e 0x165427e82cd0bf5) (w 0x71c14885d70ade 0x2fc1f3802f044e 0xbe0318a3b0176 0x127c1d08b8f03d1)))) (q (q (q (w 0x9401789d506da 0xbfc0d0836306c2 0x67c0438191012e 0x43404a847f08da) (w 0x9140e28988805f 0xf841aa8559045e 0x274c1cd843f00c6 0x11fc223846d005e)) (q (w 0x51c0938363000a 0x25c1ae82ff0342 0x21c0c88a5f031e 0x1ec2017c19f021a) (w 0x90e19c81e993f2 0x222c11789890ab2 0x18c1f080b9044e 0x1e140c8843f06d6))) (q (q (w 0x1eba113c79b0342 0x11c42dd82930d96 0x1a0c22a8483109e 0x274c11342459592) (w 0x9141b680630176 0x67c017801d06fe 0x297c17f81270342 0xd8c1ae818f0f12)) (q (w 0x140c8808706c2 0x2540128097021a 0x2de44de87ae803b 0x1c6c01283610f12) (w 0x4340e689c90f0a 0x64404b873d012a 0x13bc39e4025803a 0xd8c0128097003a))))) (q (q (q (q (w 0x53c42f401d8322 0x252449e85990cda 0x96057801d0322 0x15742c782d70fa1) (w 0x24e428d84af07ce 0x71a017c0230042 0x282414686a90132 0x146c01784ff0f66)) (q (w 0x8c0108105000a 0xf9c12686bf0dfe 0x2b244358939095e 0x12443db808b0f52) (w 0x2243c28151004a 0x30c05d806704ea 0x64447a885f00c6 0x24f43368599005a))) (q (q (w 0x165452b402f803a 0x24e425783e7005e 0x18c05d80c30922 0xb40c888f510be) (w 0x7449e866d0b32 0x2b141a7871e805f 0x25619c801d11ea 0x55c1d288e30f65)) (q (w 0x1c2c42d86b1096e 0x9240e3828d012a 0xbc3da817301da 0x22c13a87850f52) (w 0x2ec06180670112 0x124442f87b700c6 0xb447a80250322 0x7449e85990cda)))) (q (q (q (w 0x30c24e8172804b 0xc8416a8176805f 0xa340e380ed0132 0x30c24881050506) (w 0x217c0318191005a 0x74245866d11ea 0x1ec446f879a812b 0x8bc14985b50622)) (q (w 0xbc19c824905ea 0x141ac8169141e 0x222c3c28021000e 0x64405d80890186) (w 0xbe33688f500c6 0x15fc417896d0f35 0x16cc1f3886b049a 0x14643d883cd1592))) (q (q (w 0x1e244bf87af0052 0x57404a8a57005e 0x41401280051272 0x8c01080670922) (w 0x2243c280c304ea 0x64401680bb0116 0x19b447a885f00c6 0x662012c01d0916)) (q (w 0x2260c9802f96d6 0x74012808b8b32 0x256245866c804b 0x26600e80978332) (w 0x7404c802d0281 0x122c00e80888133 0x1ebc13a872c815f 0x64401183870172)))))))) (q (q (q (q (q (q (q (w 0x12443db8099080a 0x12144e987b310be 0x94057866d0b32 0x26b42cc4023803a) (w 0x1eb20a7c01d015e 0x1edc3dc8157943e 0x1ecc40d87a90922 0x19b42cc848513a6)) (q (w 0x64e00e8025015e 0x14642788aa7149d 0x70403380210a86 0x157c52183570172) (w 0xa40b787b101da 0x10140c8846302d2 0x12441cd88f50132 0x1ecc40d87a907c6))) (q (q (w 0x1ee4336848513a6 0x18340c987af000a 0x53c003802507c2 0x1664082885f0046) (w 0x1f6a010c01d015e 0x844a485c307aa 0x18343dc81930f5e 0x1edc011814f088e)) (q (w 0x217c1f087e70922 0x19b42cc848513a6 0x8600e80af004a 0x147c35f87190bd9) (w 0x12443db81df0a32 0x16cc00e80af0b32 0x204c3d7838708fe 0x1a242f28353038e)))) (q (q (q (w 0x23d401085c105b6 0x1ecc24887b7020a 0x19b42cc848513a6 0x8600e8025015e) (w 0x19c38586b10899 0x20cc0ef87b10056 0x10140ab87af070e 0x1ecc24887b70132)) (q (w 0x19b440d87a913a6 0x9424287e71602 0x1664082834f0f72 0x841a3834b038e) (w 0x8e00e80af11ea 0x8c3d7898b12d1 0x2c041a787b902ae 0x41447a80070042))) (q (q (w 0x1ea43f384910f6e 0x12144e987b31036 0x94057866d0b32 0x1b0c4954021803a) (w 0x20cc3d883a90e16 0xe1c23f844708c6 0x1ee43d581570f5e 0x41400386131602)) (q (w 0xf843f384910f6e 0x206c3d489d30f66 0x644010866d090a 0x23d4012885f07c6) (w 0x8e00e80af0b32 0x111c3c4853b0f35 0xe1c28d814f03ca 0x55c2f687af0a3e))))) (q (q (q (q (w 0x1afc3dc87190b86 0x283c4a487c70c2e 0x840bb80ed0046 0xf8c1f087a90f66) (w 0x1edc4e9881b0fce 0x19b4248848510be 0x94057859911ea 0x160c88005003a)) (q (w 0x276a00ec8f5109a 0x217a010c8f508ba 0x14010800b0772 0x290a00ec01d0b32) (w 0x1743f1817301da 0xbc245801c8043 0x7600e819d003a 0x1cfa011c00510cd))) (q (q (w 0x8c42140258836 0x1400540238322 0xbe00e890f0057 0x644081819b031d) (w 0x644212873c8133 0x74011802f0132 0x40c466818e805f 0x1401781a101aa)) (q (w 0x740118191121e 0x76002801d10ce 0x8e3d585f707e9 0x1eac49f80370f61) (w 0x179415f8342805f 0x1a343db86110b82 0x288448b82110672 0x22740178bbd053e)))) (q (q (q (w 0x140c56487330d06 0x7400287a911f6 0x12143c481270f36 0x245a017c0e10342) (w 0xf7444988390d1a 0x206c1ff87f109fa 0xdb4248802f05e2 0xd843c488a5090a)) (q (w 0xd8c3c2879b031a 0x49c0d0810301aa 0xbe00e816701c2 0x11fc104836f0045) (w 0x2762011c45f0df6 0x1ec41078559114a 0x2ef434683a5088e 0x9b44f488db124a))) (q (q (w 0x8c3b283d10cc2 0x121438586b10d86 0x19c3d6800b0f56 0x7ac0c787890f52) (w 0x140c8802f06c2 0x40c06a879b003a 0x206c1ff40238342 0x1b0c30587de805f)) (q (w 0x1c2c34687690e4a 0x2c642b785790d7e 0xdb41f3855d1636 0x184a019c0bb0066) (w 0x1a340f440998486 0xdb41f085590132 0x121401780330736 0xd8c3c2879b003a)))))) (q (q (q (q (q (w 0x1540248057024e 0x3540118081031e 0x8e0c881a10206 0x1ea2019c29311bd) (w 0xdbc3d587b10df2 0x1c2c35888f708fe 0x63c033801d000a 0x8c00288550322)) (q (w 0x82415c81708093 0x115c07580e511f2 0x12400580750286 0xd8400281911152) (w 0x275447340498046 0x15e1b58789053e 0x1cec0ba84750b75 0x40c3cd805708aa))) (q (q (w 0x5140ec805d01e6 0x8c1b080490012 0x213c11087b68093 0x26343d740578906) (w 0x15c08a81c903a6 0xd8c3c28ac90d06 0x11e445487530f36 0xd843c480f30206)) (q (w 0x2a02bc049011a 0x15c040c1d900ea 0x8c0028049011a 0x23400280808093) (w 0x206c02f837880af 0xd202bc0571152 0xd605d80bf040e 0x40c454814509c5)))) (q (q (q (w 0xe944cd40818322 0x286c3d8409980ce 0x93c1ab85730af2 0x11fc1b7809907ce) (w 0x5cc0b782d901b2 0xd400587a9031a 0x76400281910f56 0x7402480570102)) (q (w 0xd6011806306d2 0x2c04cc14310d9 0x18c0ec80050322 0x8c0248081006a) (w 0x3c42ce8784806b 0x6444a183630672 0xd843c480050016 0x76401540af83b2))) (q (q (w 0x211435587b88057 0x28ec06b87b10f52 0x5bc19c80f10f56 0x1ecc22f86fb06c6) (w 0xac0a189430132 0x274c1f0879b015e 0x644031803507b6 0x12402b808103b2)) (q (w 0x2b02015c023003a 0x1674504873309e2 0x36414f81710672 0x22943c2844708be) (w 0x6440a1836d06c6 0x741e383610f12 0x22941b6403583b2 0x1401a800a815f))))) (q (q (q (q (w 0x2043cd81d900ae 0x1eb401580230092 0xd60a280908057 0x140c88143013d) (w 0x1cf408180050016 0x15cc2bc82f28093 0x1e14004824f06ae 0x5bc0b982d906c6)) (q (w 0x1cf4081818f008e 0xac0248145003a 0x27e202bc0230322 0x1ec435482770b6e) (w 0x1e3439f879b05f6 0xdbc23f85b3101e 0x2b24358886b07e6 0x71c3db85c10e16))) (q (q (w 0x1e141a982c5139a 0xd843c487a906c6 0x5cc16c833900ce 0x1014028855902de) (w 0x14c02b83e70886 0x6440a2818f008e 0x8c024873d0206 0x1392040c02b003a)) (q (w 0x1afc36687ad0af6 0x14c02b83e7080a 0x6440a2818f008e 0x8c024873d0206) (w 0x1f1a048c02b003a 0x2444e680810922 0x14c02b83e70886 0x11c0b7817305b2)))) (q (q (q (w 0x51439e8103031e 0x8c0c8802b0092 0x11e015873d10be 0x12613a859f0e35) (w 0x1ebc024897f07fd 0xf7c1f283e310ae 0x1e2442f800b0132 0xd8c01a878506c2)) (q (w 0xac39e8103008e 0x8e00281910046 0xfc412e820f15e9 0x10143d5890916f2) (w 0x1c2c56486b110d6 0x22140b283e10e36 0x740c8836b09de 0x1a3c1b187850046))) (q (q (w 0x10cc49e402b8046 0x6ea011c02b0046 0x662015c02316d6 0xae011802b0916) (w 0x1ec201ac6510f61 0x46449340478e6e 0x24fc01a404984da 0x141b783890092)) (q (w 0xadc3d487ab080a 0x5bc2478775003a 0x217c1f181770672 0x23d42cc80e70322) (w 0x38423f80230056 0x39c42f83e302de 0x23d42cc81910202 0x179201ac0230056))))))) (q (q (q (q (q (q (w 0xce40b1861701da 0x255425f826d0f72 0x23d40c8898b123a 0x7415b87ad0f56) (w 0x1664248848f0eea 0x11c3d740498046 0x1e14535872d14c2 0x1543ea82750502)) (q (w 0x2e6c0768121163a 0x1e6c2cc819102c6 0x23d402e87a90f56 0x205c1aa40478cda) (w 0x8d40c3867a80ab 0x16440fc82e10c7e 0x1e24385868b0c9e 0x1ebc0cb85210c46))) (q (q (w 0x2d43ea40578f6e 0x12fc3c280670f72 0x47448e89f90402 0x111c23f80f3023e) (w 0x15c40b80550f62 0x101402480470672 0xadc3d687ab0f36 0x274c3d98775003a)) (q (w 0x2c02e80390f52 0x19b447a8005006a 0xf8424887b7091e 0x8c015859910be) (w 0x1e141158ae48073 0xdbc32881190f62 0x1664202885f0072 0x1dd43d4801d0f56)))) (q (q (q (w 0x8c01580350016 0xac2cc8485000a 0x108c42f40358046 0x8c01a85990cda) (w 0x6640da88508073 0x8c01a8039085a 0xe60478784806b 0x1edc00280b10f59)) (q (w 0x13c418840478916 0xdbc198850f041e 0x1b7c3f88a2900ce 0x22ca024c1d30e66) (w 0x1243d88a470a72 0x21ac023878903a6 0x1e6c0c887851592 0x12141b680630f5e))) (q (q (w 0x23d401a8097091e 0x1eca023c0230916 0xb6c22c87b90fb2 0x2efc50781c706a2) (w 0x13f41d280310512 0x1fcc05d80bf0f62 0x2c023808f14ce 0x74002819100be)) (q (w 0xdb403187b70f5e 0xd404b848f090a 0x504011848b11ea 0x22a023c023012e) (w 0xb743d640498046 0x86414f80e280ab 0x1ec427980b30b5a 0x170c37987090dda))))) (q (q (q (q (w 0xa2c57740578f6e 0x147c3d985a30512 0x13fc01a85ed1026 0x15c2ae85c30cda) (w 0x1c643dc87b700aa 0x11c3d487af0d7e 0xac3cd801d0f56 0xa0405f40578046)) (q (w 0x2e241f383511702 0x152410c855d0f0a 0x1ec427983a90166 0x1ea43d5879b0322) (w 0x17e47a866d00c6 0x217c02f85731011 0x1bcc3768057090a 0x8c00e802b0f5e))) (q (q (w 0xae0248047006a 0x1eca02bc1010df5 0x15cc2b787b902ae 0x17e3db83bb07ce) (w 0x17c3d88af90ee9 0x1ebc38586c310be 0x23ec223866d00ba 0x743d5879b006a)) (q (w 0x12402b800b0f52 0xac0dd8005008e 0x26f43c2405f8046 0x2ec13a828100ce) (w 0x174076811b0186 0x2c7408f80ba8103 0x41c3c4808102de 0x1ebc005805d00be)))) (q (q (q (w 0xd400281910cda 0x15c00e80230376 0x122c02380490056 0x12244bc402b8092) (w 0x2672015c02b0046 0x12ac256854908ca 0x1c2c37986c30dda 0xf341d483e70aba)) (q (w 0x24281893f0f62 0x1ea43d58127018a 0x1ee42bc8b18808f 0x1e241af8055014a) (w 0x6442ae824f122e 0x1ef2024c339000a 0x1abc35886c307de 0xd7c0f6405f8e16))) (q (q (w 0xf9c1d2805f0f0a 0x1ea41b780470092 0x1e6c3d587b708fe 0x49c0708a3f0672) (w 0x5bc0bb848b0922 0x644247836d00c6 0x2401a8023003a 0x39c01584850202)) (q (w 0x8c0dd8023012a 0x1261448784808f 0x2c74349405f91a6 0x23d40c88b9b02ee) (w 0x17400e80350cda 0x23d400280470016 0x206011848b0cda 0x15742b988d90f61)))))) (q (q (q (q (q (w 0x1bb41f38a590042 0x1743cd81910de6 0x1ea43c2866d11ea 0x1d9c0298083163a) (w 0xdb400e87ab006a 0x11c0058485091e 0x8c245866d000a 0x157402f857e8043)) (q (w 0x1ec409383e70752 0x1eac01487e3009a 0x1ea433688f500ba 0x1562ae805480bf) (w 0x23d402e804d07cd 0x1ee402f80550cda 0x47c090824913e2 0xed405d80bf0062))) (q (q (w 0x17404083390042 0x1eac005836d0f6e 0x124447a866d0f36 0x11c2458485091e) (w 0x8c00e80050322 0x8c045802b006a 0x23d40a888c6803b 0x1740b94021803a)) (q (w 0x8e00e8191029a 0x1eec0a480e70419 0x166400e80050016 0x217c2cc402b91ea) (w 0x1ebc34d80c2806b 0x16c48383e100ce 0x1e1401a83bb0ab2 0x8b402e819106b6)))) (q (q (q (w 0xc40a683590f12 0x8c1a58347038e 0x166400e88f50056 0xf9c42f40238cda) (w 0x166447a802b00ba 0xc0c3d640358cda 0x10145e186ad10de 0x1eac3d9857f006a)) (q (w 0x1ea403380230f62 0xd3c3dc834b0672 0x1402d87671736 0x1740a680210012) (w 0x23d400e866d0056 0x274c14680c2806b 0x3bc0e38031006a 0x2e6c5be834b068e))) (q (q (w 0x740a685990322 0x19b447a802b00ba 0x3b41a3816c806b 0x1de431587b8808f) (w 0x2e6c03e8339069e 0x206c3d483a90cde 0x10143d9816f01de 0x227c05d8275051a)) (q (w 0x1443c281c70062 0x1eac10782230452 0x11c01187b10042 0xac0a6866d00ba) (w 0x64400e859911ea 0x2ec21483c4809b 0xd2c0b9405b8062 0xd4029805b038e))))) (q (q (q (q (w 0x1740118047009a 0x644010802b029a 0x19b447a8599003a 0x8e15d83368043) (w 0x534111802b86b2 0x1841a586c70016 0x740028191038a 0x8433688f50b32)) (q (w 0x74023802a806b 0xa3421a402b8322 0x2dcc02a87aa809b 0x1ecc22587b10e2e) (w 0x124442f87b7009a 0xc40a680210322 0x19b42cc8035038e 0x741a787b90672))) (q (q (w 0x24010802b11ea 0x166447a814d008e 0x1ee2004c191003a 0x1ecc5cd834f0e06) (w 0x2ec13a828d080a 0x8b4028889f0f62 0x11c0e380310012 0x166400e8191029a)) (q (w 0x2601a866d11ea 0x24005814910d9 0x166400e80050322 0x23d43368ba311ea) (w 0x44c04440058b32 0x122c3a94009800a 0x741ae80050012 0x260258630800b)))) (q (q (q (w 0x142c1e3851f139d 0x15b411784f10ab2 0x1e140e98131174a 0x1ec45bb840d12b6) (w 0x1eac39981dd0dbe 0x140c3d687890f52 0x1e141ae8361000a 0x63c0a38a5f06c6)) (q (w 0x2c04381a9021a 0x11fc00d8940803b 0x1c2c1c386c30142 0x51c00e810d0f5e) (w 0x297c0d4818f024e 0x76005810d010e 0x1e6a010c5730fd5 0xf1a00ec35d003a))) (q (q (w 0x2e1c1b6402b970e 0xc64e985a1073e 0x1ea43d581dd0f61 0x3643cd802b1412) (w 0x1e1437d88fb09fe 0x50c0d4890f000e 0xae0848075011a 0x1eb401ac6270f51)) (q (w 0x234023c7b3000a 0x5ba025c10900ea 0x36402580310156 0x1d40a181a908ae) (w 0x5b2025c01d0212 0xc40318993059e 0x15f455d4031815e 0x3ac5d889d3121a))))))))) (q (q (q (q (q (q (q (q (w 0x1682026c0e701d2 0x5bc15c80ab01ba 0x2b4018847102e2 0xd840d4804d01ca) (w 0x4240a1807506ba 0xd74015804b008e 0x42403a808d06c6 0x6a4212401d803a)) (q (w 0x7600e81d90206 0x24a2015ca9508fd 0x1e4531403183c6 0x10344f9865c8097) (w 0x440098810809b 0x10402187ca8027 0x14e06387ac80a3 0x1d7a02ac4fb03cd))) (q (q (w 0x2d4c486405b8d46 0x49c325405d8f66 0x17cc4028a9280bf 0x141c1ca40618a3e) (w 0x1c2c35887b30e7e 0x1e1438d825f0392 0x2b0a03acac910d6 0xac203cc5db06a2)) (q (w 0x1cac39f40818512 0x21e1af82ee8107 0x24a44d3806700b1 0x184413287c680b3) (w 0x22e08b875e8113 0x23e1538b5d0cf1 0x182048c94f136d 0x1865438a030392)))) (q (q (q (w 0x192a04acb3d0c61 0xf04456409780ce 0x107a04cc8410e3a 0x19c0f7409f8702) (w 0x122c3d640a1934e 0x1e2423e80310ea6 0x1ea456480870ca6 0x2963cd82b70f56)) (q (w 0x1eaa04bc0970699 0x2943cd805980b2 0x286050879a814b 0x9aa052c0050149) (w 0x132427440ab9002 0x11bc25a40ad880e 0x20ec47f836d1192 0x29e445e88c68167))) (q (q (w 0x13ec014801b0c36 0x19c202805e816b 0xef404c885715d6 0x26603387e880bf) (w 0x1ca205cca1312ed 0x202205dc7a912fa 0x2ce43fc40c38ada 0x1ee42e18325041e)) (q (w 0x29425884530186 0x1e6c3c4829f0f6e 0x5e405d892700a6 0x1a9c1bb40bb814a) (w 0x2dc061c01714c6 0x1c2c36686b10ffa 0x1ea439484970d7e 0x249c42f8052818b))))) (q (q (q (q (w 0x2ec1d283b7018a 0x1e6c052850302f2 0x29447e87ad0f6e 0x31631387ac8177) (w 0x2ee3d480bb0f66 0x1eb4063c95b1415 0x2ec02f87ac81ab 0x49c04b405f814a)) (q (w 0xef442b8aeb080a 0x5e402f8053012f 0x17e05280bb0f5a 0x12dc51a893f0015) (w 0x13c02f84fb0b02 0x17e05280bb077a 0xfc405b838b0185 0x49c35884b7074a))) (q (q (w 0x29ac24b87290e16 0x1e6c052850302f2 0x2d0439f40b78f52 0x147400540bb8ea6) (w 0x254425a83c30296 0x16b4223876509e2 0x1ee42e187010e42 0x2b2444e86410a82)) (q (w 0x1edc052805f0e66 0x249c3cd8789053e 0x29205bc0b70f0a 0x17c04f80b7016a) (w 0x54500405f800a 0x20ec529401583e6 0x103205bc501132e 0x5445940c38826)))) (q (q (q (w 0x125c09b8133105e 0xb7c493808714d6 0x21ac3d4850302f2 0x7dc0eb40159592) (w 0x198c59185ef1526 0x170c453867d1206 0x2dc0524087853e 0x543c480870f72)) (q (w 0x1c6439287330c76 0x1ec43d486bf0d9a 0x140c02f879b0f6e 0x35e31387b2810f) (w 0x143d487ad010e 0x13c085800a810f 0x37628080d99472 0x103442f84051459))) (q (q (w 0x294070c061109e 0x1e6c043805f0a02 0x3963c487ad0f6e 0x18454f89c1109d) (w 0x1863c487b7009e 0x29404380dd01c9 0x1422043c00500be 0x1e1403e8569176a)) (q (w 0x37622d835f136a 0x13c22d88ad0ff5 0x3a609388c681cb 0x116c3fd80f31092) (w 0xd7c4fc878481d7 0x3c627885b881df 0x229c2b185c10a96 0x21c06e4101842a)))))) (q (q (q (q (q (w 0x31c3d4805f014a 0x9c2063c0050f5a 0x39406340dd874a 0xeaa063c0a5010e) (w 0x40e1b282891112 0x12e359804b1091 0x12c07e80fb0c69 0x1ee408180d6820f)) (q (w 0x1cfc0be81071206 0xe7422d80c309e2 0x1bb43c487b10f36 0x1b343d481790de6) (w 0x29404380050d7e 0x31e06387ad00be 0x294063808701d5 0x543d84087800a))) (q (q (w 0x31e002805f0f36 0x17c28080d90149 0x3940634103818e 0x239a063c0a50206) (w 0x1d9452880e58c4a 0xa7c05b87b90e42 0x1e243cd8087014a 0x31c02f8ac90c82)) (q (w 0x1d4c0dc873e816f 0x40e09489e512c2 0x29440db86250105 0x15a44e181030eca) (w 0x1e6c04380a5016e 0x1c2c31f87890f52 0x1e22041c05f018e 0x40c27040b781ca)))) (q (q (q (w 0xf4c5b4827e81cb 0x102433984cf0b1e 0xbf459186570d92 0xcf41a0846510b2) (w 0x157c30287210e02 0x20743dc8649010a 0x128414f80b701ca 0x1e6c04384df014a)) (q (w 0x1e243d487b10f6e 0x18fc35f87250dfe 0x1ccc44e870b0d62 0x31c02f8ac90c82) (w 0x2ea081c0830f66 0x2ee09489e5032a 0x1372055c1b70155 0x1d94055873f01d2))) (q (q (w 0x2ae3c4879b0176 0xc7436d84f713e9 0x189405b88490096 0x2ac3dc848b0f12) (w 0x18fc04187b30206 0x1e6c3d887a90e16 0x21c02f80a50a06 0x18644a4404b818e)) (q (w 0x21c41d868e8107 0x17c280804b175a 0x252c030800a8157 0x2ac3dc867d0f0a) (w 0x12c0278501053e 0x17c3d8879b014a 0x12c04180c70f12 0x12e0028087014a))))) (q (q (q (q (w 0x1e1200cc5c10031 0x111c1e4406184e6 0x13fc1af85808107 0x8542b1854a810f) (w 0x2ae0518584814b 0x10e205bc3b31209 0xa1c4d440bb836e 0xadc09480b30eca)) (q (w 0x26dc19c864f024e 0x25144628935041e 0x2ce025879b09fe 0x8dc42480950d09) (w 0x152431780450636 0xb1c39986df03ea 0x49c25b82b6818f 0x42614381c68207))) (q (q (w 0x21240df80f7055d 0x31c022831b046e 0x1b7c0fa85490c5e 0x2572022c2c70e66) (w 0x212434580cb0532 0x40c04184b4818f 0x1b3a041c127056e 0x1ebc3178317119e)) (q (w 0xce447783390f62 0x1ee4059804b0f36 0x2274041879a8217 0x20e37986ed0e66) (w 0x42c04180ef04d9 0x1e6c05983f90f62 0x1eaa059c7b90096 0x10044398067134e)))) (q (q (q (w 0x42e20289ec81df 0x1edc398836f01de 0x1ea43d687330dbe 0x49c57582b6821b) (w 0x254c25d86988227 0x9fc1d287ab0ce6 0x19c12b83ff15ba 0x22340f981130306)) (q (w 0x105c20e80ef06de 0xb5c2c5823b080a 0x28e290879b0146 0x1eac15b85a90ddd) (w 0x155c1d283bd041e 0x1c2c361879b0aaa 0x9b412a8926822b 0x28c089864f0306))) (q (q (w 0x43408a855d05ae 0x13fc3d686270f52 0x1ebc3db87b30f36 0x1b0c31f86bf0dfe) (w 0x2cc39986df0e16 0x6dc0bd40a38096 0x10541f584ef0e7e 0x1e6c1b780ef0f52)) (q (w 0x101405180b30f66 0xd7c3128788821b 0x1e1439f8b410227 0x21240c182570152) (w 0x1ea208bc70b0c7e 0x1d941de8887166a 0x45c15b81290206 0x162c202810d111a))))))) (q (q (q (q (q (q (w 0x1ecc290879b05ae 0x1afc37f87af0f6e 0x12c05987330dbe 0x11bc40440a38146) (w 0x49c15b84b50c1a 0xce440f864e8207 0x28c2ae810311de 0x12c3dc879b09fe)) (q (w 0x18bc13a80608147 0x17ba030c2d7159e 0xce42e080c703ea 0x1842ae88ed0c1a) (w 0x724041818300ce 0x28c1fc87b10a16 0x1c6431f86df0dda 0x1ccc37985210dfe))) (q (q (w 0x2cc3d986bf0e16 0x1ebc3db879b0f72 0x25943ed40618096 0x2ce09385c30147) (w 0x170c30383190fe9 0x9c3c440c7824e 0x240c31a8107001a 0x31c2ae81150f52)) (q (w 0x13fc09b81330166 0x1b3403087b70f36 0x1ccc44e86bf0e4a 0x3fc48140278096) (w 0xa7c3c480870f52 0x1e6c3ed85ad019a 0x227435f86cd0b86 0x17b2043c00f0e66)))) (q (q (q (w 0x132426283410e0a 0x1e6c30e8607106a 0x1afc39287190b86 0x1cc15186348167) (w 0x83c3d486ef1206 0x2cc2ae8557022a 0x21240c1800f010e 0x13fc35187ab004e)) (q (w 0x1edc03087af0f36 0x1c2c31f86bf0d9a 0x101424340278096 0xef43d4806d07e2) (w 0x12dc2ae873f074a 0x4a43b280c716ca 0x1edc3cd8127056e 0x1c2c35886bf0e4a))) (q (q (w 0x1b60258733113a 0x2edc21584a907fd 0x1eac2d3876516d6 0x1afc392879b02f2) (w 0x19c56486410d86 0x21e385863f0306 0x2d942cf868d1461 0x1e1439f843d0512)) (q (w 0x5e43d48a6b12c2 0x2b72063c1830bfa 0x19c04380c70856 0x9c3d6806d0306) (w 0x1c943db80610b86 0xdc4385863f0d7e 0x1edc03085c30f5e 0x131438240278096))))) (q (q (q (q (w 0x2cc2b084e70bda 0x229c38c86cd0f5e 0xa6435f87250b86 0x1194142406d8f36) (w 0x4ec09483190e4e 0xd7c5588784810f 0xc8c3b28b6b0e7e 0x2ce3d8879b0f56)) (q (w 0x60c0bc8a6b124d 0x1b0c2fe80b30d3e 0x19c3d68ac90c82 0x284403680870306) (w 0x1b7c38c81250f62 0xfe43ed87af0e66 0x1c942e180270d9e 0x1e6c3db80610d7e))) (q (q (w 0x1b6025870b0c7e 0x192457e855f0089 0xfe43d8806d0f66 0x1bcc38c86ed004e) (w 0x12c3d7879b0d7e 0x1edc03085c30bfa 0x11645a8400804f 0x18642d88ff10c5)) (q (w 0x232430985b3129d 0x22041b6406d8ada 0x22d446e40879036 0x18e2059c4fd1016) (w 0x56438340c7872e 0x20fa081c0b301ff 0x18e2063c56d018e 0x2a086c56d137e)))) (q (q (q (w 0xb44027845b0222 0x20604087848223 0x2e608680b91479 0x456275840512ed) (w 0x2c4481800d0c69 0x19c05b83fe801b 0x1b5c35b40b1839a 0x38a05bc42b084e)) (q (w 0x40c3d487290062 0x9c3cd87ab056e 0x38e3dc80318096 0x3bc5db8a6b0101) (w 0x1fbc4d38437018e 0x1ee42b680e30f5a 0x12c3cd802702f2 0x2a6c34b40818f56))) (q (q (w 0x1892063c4bf09ae 0xd7c3c484ef01ca 0x1c2c21e87850c7e 0x1ea45db87291252) (w 0xadc3d5879b02f2 0x20429f87ad09a6 0x1edc013891e8103 0x12c04087b30f5e)) (q (w 0x1eac3d686a30f5a 0x2d0408987848103 0x24a40bc8bb714d6 0x38e3cd87ab134e) (w 0x1ac39f87f11209 0x396033835f0f0a 0x1e24077c48b0c49 0x3cc4d380e301ca)))))) (q (q (q (q (q (w 0x2043cd87ab1252 0x38e48f87b28103 0x9c5bb85fd0062 0xc602587af0f6e) (w 0x119431a86b908a1 0x17344928073019a 0x3c3d882b70f52 0x1e6c3d58929134e)) (q (w 0x2da072c70b0d86 0xce44ae41038166 0xb2418080f50c22 0x204c31187530b82) (w 0x3d63cd87b10916 0xb5c0548b6b0e7d 0xc8c2af89130eca 0x1ecc29080f50f72))) (q (q (w 0xc43d680e50206 0x1bfc39286c30c82 0x1afc3858ac900ce 0x2043d88929134e) (w 0x1e6c01387ab056e 0xc602587af0f6e 0x12d403685970211 0x1e22030c07900c2)) (q (w 0x1ee4481800d020e 0x4dc099876500c2 0x1b343cd81270252 0x240c3dc400d8d7e) (w 0xd7c3c480b9020e 0x1ca40c1878500e6 0x1c2c366863f001a 0x12c3db879b0d7e)))) (q (q (q (w 0x1ea43d68031004e 0x27dc3d687a901ae 0x2482006c031004e 0x360068031004e) (w 0xfa456e846b1211 0xe72036c0db00c3 0x3a4394878506be 0x3427e80270062)) (q (w 0x4441ce40798096 0x9c01880790f52 0x36006804b09fa 0x9e2558a8b0c15) (w 0x20fa006c0050019 0xa3a018c56d0876 0x2b6c486889104ce 0xa244ee8b0680f3))) (q (q (w 0x2b6c48682ab038e 0x1042040c15b0a62 0x1a8427d80b98a66 0x81417482d281af) (w 0x2b6c4868b9900f2 0x275203cc5311146 0x2752072c59f0ade 0x274c07240218042)) (q (w 0xedc4ea40e58512 0xc340e340e9896e 0x3d618485d3132a 0x1f44fd8b49094d) (w 0x116c1af878513aa 0xc428080808207 0x25444ea40318a62 0x13c428085b1088e))))) (q (q (q (q (w 0x42648c89d48103 0x27ec4a48493172d 0x123422d89d506ca 0x1d5402d87568223) (w 0x22ac206405b8922 0x20b43a841138d66 0x210424880670eaa 0xed208bc0f301f2)) (q (w 0x119c22741198906 0x220a08dc5b10b5a 0x18c402d81cf0b7a 0x8742d68b3d0596) (w 0xa7c5de84f3046e 0x1ccc44e86df122e 0x46a02dc84901f2 0x1a5435a834504b2))) (q (q (w 0x16b459e80030596 0x2ef42798237043a 0x1ccc44e8917053e 0x212407e80fb0e16) (w 0xb0c04781828007 0x27e4424863f0196 0xdd2047c70b1342 0x47607e80fb131e)) (q (w 0x1dc15082971161 0x1ccc31d86b305da 0x74c03b82a8823f 0x18cc0d241218076) (w 0xcc44de8041046a 0x4ee07d80fd02fe 0x1cc0c1804311c5 0x60409081848087)))) (q (q (q (w 0x1912039c6530d06 0x1fe007807f0c5a 0x1852090c29b1175 0x12943ff854d0b82) (w 0x50637986ed0946 0x86452380a90661 0xd0405382408153 0x2522053c74b105e)) (q (w 0x1a1c00541438762 0x2c8c42c4145921e 0x16b41a084f50db6 0xa7c28185c30cce) (w 0x1e020a3c733113a 0x2b3a0a4c7770c4e 0x2445941218242 0x219419d833f025a))) (q (q (w 0x21ac14f88df1442 0x15c427e40099592 0x4ac3e5412d873a 0x8641ce845b09e2) (w 0x52e24681188257 0x5362af84cb126d 0x53e4388b5f1299 0x2e7431782751141)) (q (w 0x17ba0a8c219148e 0xa7c2e18a930496 0x276129809c82af 0x1e120b1c25306c9) (w 0x94c4b141658fe6 0x5a6129857682cf 0x1f320b6c2531511 0x94c4a2416f84a6)))))))) (q (q (q (q (q (w 0x5de129858082eb 0x1d22048c2530121 0x2b4c3c2417984a6 0x5f628e878482f7) (w 0x1e120bfc2530461 0x94c0ff41818ec2 0x61e1298384830b 0x1d20c6c253060d)) (q (w 0x1743c2407584a6 0x63e15e878480bb 0x2052072c0e50f09 0xc7a0c8c1770416) (w 0xbec1a182110682 0x21643418641113a 0x64e14f8ac90e66 0xce1a080330201))) (q (q (w 0x105403741018e96 0x656006877480df 0x65e27f81770971 0x12e454881d30385) (w 0x162c202841d0e7e 0x66629085570aba 0x230c198807f05d9 0x4fc09e84b903a6)) (q (w 0x1b7c0cc820f177a 0x2b2439986ff0d06 0x1ecc3d5829f0d7e 0x343cd87af0f5a) (w 0x65c1f484ff032a 0x11e02387b7032a 0x13fc02381750971 0x12e40ca4047832a)))) (q (q (q (w 0x84413c825a80ff 0x1484564839110d6 0x1ecc25c813d83a6 0x11c2a287af0f6e) (w 0x20fa023c79b032a 0x1b7c285851f0216 0x1eb43d781d30e66 0x1fc04884f10f6e)) (q (w 0x1eca023c005008e 0x4545bb410b806a 0x11c3d686bf0d9a 0xcc42948b20822b) (w 0x18d41b9800f0a1a 0xb9c17580cb052a 0x1ccc36f8ac90d06 0x18d209fc21703a6))) (q (q (w 0xcc418f807b053a 0x4fc59182110682 0x1904481807f042e 0x1ea435f8ac90d9a) (w 0x1ebc3d687b9022a 0x1edc00280470f36 0x2a4c0ed82e6808f 0x1a0c35f871915fa)) (q (w 0x74c28584f11592 0x1ee39986df0a42 0x24cc5a086690f51 0x74c290807b109e) (w 0x45616f87af0f66 0x1fbc0e98a8d13dd 0x24427884ff0f5e 0x1b7c3cd81150ada))))) (q (w 0x1fc0ca80470e66 0x130c0af8026822b 0x1afc39287ab0cc2 0x9e3b2870b0d86) (w 0x4f409fc5c31025 0x15143cd87af0f72 0x9ec07f022a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,20605366676720917797968311814289874970),(2,33),(4,284758550716163460821070184477),(6,16644522015),(9,517972787932028935),(10,69823066965520762815119391),(12,9039890947661952901162),(13,129208119517298),(14,123155973906577),(15,136903090692231),(16,139104932946034),(17,465521978768795551508016021619),(18,123709286506512),(19,8670951585132552093755),(20,129208119640178),(21,113812742258830),(23,954876934013198478),(24,9335174030110902853747),(25,940943842255763620476385353773),(26,113257281757216),(27,5755866086190589894703),(28,113809185431598),(33,827030388608137522873677111307),(34,1085484072321990798),(35,9150643532931240771639),(36,132503030603822),(37,136354945515551),(38,8892123343589384585248),(39,14698537099),(40,58830448975883),(41,74962071794728035014606963),(42,76473450479741743960539250),(43,1035941174261735538),(44,8523377660575992774687),(45,23021148768180422616204389813667172769572810121242),(46,9187518994580220280878),(47,1117021915707818015),(48,8670983144970063560818),(50,111611974221965),(54,1058469622188728434),(55,100949475383917387656323089),(57,8782565639842110285384908540207126),(58,1080943080708104206),(60,76473745654668520405991538),(61,36574175471406391864254511),(63,16644522030),(64,13651712135661550985266),(65,6862706768207549816859),(66,37783101309035419481268255),(67,954876934147416206),(68,76473708761163329214586995),(69,76171219024824891184480280),(71,282282669899700414925699801114),(72,9335137998015013797935),(73,129207314800774),(74,16624648679265192862998538),(75,581901642010817707564226314271),(76,113813010128911),(77,128655343083563),(78,6309498121124226056239),(79,129208120254671),(80,69823768049925387691753503),(81,986372988575047778),(82,13356005718149585920045),(83,1432403508107330042181900375915180327583513747116402656373032150712337),(84,747748126294438480562763456529),(85,1010270297844469834767580012637),(86,12987070831176561827872),(87,116562327077014),(88,8670983138369168359439),(89,626472622171603138407065837682),(90,129208120205426),(91,623996742093032377857737351310),(92,8892389116449197031538),(93,76473413581746696365514897),(97,53331615809553),(98,123152886259744),(99,4198810400709563766922617561538582),(104,28110587807869520008265734),(106,131956429406240),(107,1121528814138876018),(108,1040455773435060407),(109,129207314276466),(110,14698045515),(111,1585399025263312928),(112,2765606863079965457879929202870990242339807264),(113,72540124514406264438792224),(114,9187564045424397525038),(116,136904970035354),(117,8523382164179311132703),(119,123698749366295),(120,134152364900451),(122,9335174030110903165042),(127,1139543212648161466),(128,517290349550174368700421426915617247027247),(129,5050916748231748069725895844429855),(131,123615579906902095955222538),(132,1139547610694828251),(133,131955220553760),(134,9335169526511544615120),(135,76171514199764861501964403),(136,41377110001515992673049020350783012978),(137,7637843812570435411990),(138,76473708734158223990267959),(139,389324404664698830578083149166215768039447),(140,1121523314701435022),(141,111838108831314865574789138),(142,23576710133417695275835402),(143,19109822793423367188100046196108943382),(144,4036922185888840249218562394648995687376961574),(146,1693419988130259017),(149,66195551632414178793709615),(150,8634062617081260793970),(152,139104395567159),(154,1008893188150878287),(156,10551947481160811274251),(157,262474420308425731350280232983),(158,74962071821751829318737975),(159,563016481593237607),(160,5131915129939209256279175743225883),(161,120410416455794),(162,74962256293718162851225738),(163,571966081546338682240187719735),(164,8855364983771751514142),(165,136904701501582),(166,114852565058373787259985949),(167,76473745587089785239273586),(168,7261850426733050246319304941690927),(169,981898528287678579),(170,1040451921117364338),(171,62481221061005004897964556338986418231),(172,1085496716705767610),(173,136905372606609),(174,119856365101171),(176,132506251944089),(177,102266796490799),(178,932357836364718126),(179,76473450461714700194414639),(180,71032730754029767500193839),(182,8523413689381266964527),(183,927828387811295254),(187,8670987648569691291695),(188,623997044324487282064853745711),(189,1121523315976249390),(190,127008760717358),(191,8633846428353745231919),(192,986402131606036526),(193,1288047087694594062),(194,75264524664630714949877807),(195,8523413689381267243055),(198,4685796223563058766862973427138607),(199,9335137998015349202990),(200,916146661543690014559314526255),(201,2535600817009057862418770816327727),(202,16644522142),(209,139102516559986),(215,307043890308155370335036063782),(223,222104838832168),(231,13208413748962376736809),(237,124252666609715),(238,8485984209099603533871),(240,1058472921126355058),(241,29319808788890781904789527),(243,9335137998015014060238),(250,1612345298024603689),(254,1035891143395065898),(260,1058472916696588402),(274,1085496717980688557),(281,9298240006267967193133),(284,10994750418568285085706),(286,76171182131347190535807111),(305,15034097696),(308,100067437764751),(311,436892599731879950),(312,14698496147),(338,17531416866987303042629638),(341,1085494517749325969),(342,927828394320977935),(345,100617327632498),(346,124257364500594),(347,119859249930267),(360,1017933924591100018),(363,13577348635934797389872),(383,15100805265),(386,4427475311459307946008),(389,129207314825355),(391,1121530463137374361),(392,129207784546474),(393,47152719195987748139262007),(405,120410617651387),(406,1396198901371297830),(408,463901001343385614),(422,127007485796494),(435,220457719136328),(446,9335137995815051034738),(449,136905372786864),(457,1067469673812541582),(462,1017933924792713330),(465,128103306305670),(467,886401642377635721902182293551),(471,67797402372312750923445173886997069834),(485,1139543211507310793),(487,1139547610761494696),(488,119857237205085),(508,128658296430691),(509,1085496718316495055),(510,139103322120307),(516,1837530776011939919),(518,6510215200),(519,129206508535835),(520,129208120082546),(539,132506252378321),(544,102262299353139),(546,12987016787981905813536),(557,14698569842),(560,120410684416114),(569,139104932561010),(587,355810211233259542),(588,16711950540),(589,563003285842821152),(604,1302574),(619,309514329630138465305336471574),(620,1612416773058781282),(621,9335106467318923386994),(626,193520556802128),(627,193520556802080),(636,111230030490288337657135151),(637,129208120270962),(639,15436898419),(640,15705333875),(661,1531950),(665,1085496717980836020),(667,120410617405591),(670,1288114707726852110),(671,119855156830240),(679,896306371617738378730550288463),(692,1053962723623813234),(693,4612194957624229470234),(705,1121528813870399654),(706,1837537373954220104),(709,1657386792527921232),(710,1657386792527921200),(711,1657386792527724592),(716,123155906756641),(722,1139547061341741171),(723,940939013525403965817992208413),(727,4169428061659701960721),(733,134154512908402),(744,921139219441970303187357696050),(745,139104933027954),(746,136905641074802),(748,1139531116543623282),(753,9335169523759611019379),(755,94909975052706117683920943),(758,206716307144808),(759,1693419988130267192),(760,206716307144760),(767,4612212999513684181024),(770,114852565094406983399596124),(771,1711436585663037500),(772,563012631691485213),(773,1711436585126035516),(781,124259512238194),(783,13356510187279153061935),(786,83566574952471),(787,62128917176352),(791,517973337956999210),(792,213308745809960),(793,222652312666118),(794,224851335921670),(795,224853617901608),(797,3449143),(798,1302582),(799,3514655),(800,3547451),(801,1914056233065988110),(803,409868250168680467),(804,9298276037814301646908),(806,1346604327673872390),(809,3547423),(810,91277847339953085911261201),(812,220455571390504),(813,216059672625224),(814,8121024568),(816,119857236893723),(820,8855085730906832756774),(824,3099395317538511470598),(826,10551749296938616569873),(827,930968390707639553604031447112),(832,1292563332980850710),(833,3547447),(838,138550948626493),(839,1843404),(846,3318099),(848,1121525515335147634),(850,224306009833544),(856,3514703),(857,17594266599438),(862,78617229123606),(863,413),(871,1053968764427460658),(872,3514721),(879,3449191),(880,3481959),(881,136904298438801),(886,3416427),(889,416),(891,6368825186185023938097789209231366),(894,371),(896,13651153631026661179442),(899,139104396075212),(900,3416435),(901,428),(902,129207314407563),(903,4612203994514123972650),(905,113808983597127),(909,131951059410991),(915,563016481593065532),(916,355810211233259546),(921,420),(924,563013732679901244),(930,871585958248666644077842006032),(965,7600878300365559554063),(974,1139514067938369561),(979,8486430115495793778730),(993,1121528812259319953),(996,139104932995309),(997,58830449360938),(999,14698586266),(1005,63779392733266),(1006,1053968764359983142),(1010,94909310897861870236352559),(1013,139104932954226),(1014,11142342353119804121105),(1016,1058459725644046478),(1021,127007687565462),(1022,12987052816778052313120),(1024,1139542662825287794),(1027,76170591758938245439946782),(1029,139103389261938),(1030,1139544862251368652),(1032,517972787932479526),(1040,11142297321521979711530),(1041,113652309244507547402813512),(1044,114363101986887),(1046,10551947470165694996494),(1047,11142315338119512449038),(1048,9335169523211465982067),(1053,1139547061341495411),(1055,1139543212648366288),(1058,1139547609016713330),(1059,851248505401106459),(1060,17594266632214),(1061,111230030490288337657126959),(1063,136351656902713),(1068,68727597850680),(1069,129207314784410),(1070,120410416455834),(1071,1671321),(1072,3481903),(1074,34760565182894980355907613),(1075,120407194820742),(1077,3547439),(1080,1139547610090455154),(1084,136905372786895),(1085,1139547610761625714),(1086,3416411),(1089,6510313504),(1094,13208413754460270542886),(1095,8633787858466026315806),(1096,132505111175335),(1099,626472622134709627167352127603),(1100,1040445877024710791),(1101,120410079911963),(1102,3449203),(1107,14020088509751536082989),(1111,1918659564040838266886),(1112,32340684347767820887670790),(1114,132505379938511),(1116,13872496542762679066649),(1117,13208332681418425950255),(1118,129207784136843),(1122,1139543212648317098),(1123,14698102898),(1128,3481963),(1131,1085496718316396658),(1135,481918149437308975),(1136,8634112154473641828406),(1140,120410080534662),(1141,10551893420373096783894),(1145,123709018071197),(1146,123155906789409),(1152,9335174026812368273522),(1153,15054128499941815476256),(1160,945869731268804746),(1162,26391433527334),(1165,1139539913509298381),(1167,37481165033591828967596064),(1168,129207717552242),(1171,1499182),(1172,409860003831472150),(1173,856711332602670283501880361034),(1174,11437499272096421175318),(1177,123708950962329),(1181,139101979893948),(1192,129207314825421),(1195,9335174030109628235890),(1196,891425031574052344718489616454),(1197,131955220553809),(1199,1121528814205984976),(1203,14697521179),(1205,1139539912234213546),(1207,3357573164031870754841),(1208,9298240006267967471818),(1210,1058466322848006215),(1213,9335174029561348923596),(1218,139104396075189),(1219,1139543212111134835),(1225,132503232192657),(1227,132506655146185),(1231,139100368904306),(1233,15168348274),(1234,66528238559257),(1235,409860003831472142),(1237,1085496717980950733),(1240,120410684342406),(1241,198465338834984),(1243,139104396075196),(1246,463901001410535438),(1248,10268893322),(1250,139100906021032),(1252,16175079584),(1253,1585329197751590944),(1256,1085496717980852429),(1258,2040012),(1259,1121523315976560841),(1263,139104932552885),(1264,1139539913039519931),(1267,1612416766616059942),(1270,66526963695648),(1272,139100905865373),(1275,129207314800754),(1276,481918149437284378),(1277,130306826453197),(1278,1135043460707532914),(1281,127558852821199),(1290,9335174029561348849864),(1291,13651153627726985224245),(1292,108207494967663784778072111),(1296,4243233054552609906714),(1298,9298244509318241714379),(1300,1058460275534569670),(1301,76171514199766512648708300),(1303,1121523314701451409),(1315,91277847448039477437923375),(1320,132506251927705),(1322,136904298864847),(1329,1842004685268148230),(1330,1824007878944710662),(1332,9335174030110903509197),(1333,113260301246479),(1338,10551803340134145040398),(1347,127008761307302),(1353,11437499272096421175334),(1355,127008760782983),(1356,120410080534685),(1358,11585118260682304167978),(1361,139104597401805),(1362,164378196393990),(1365,130304208887976),(1366,139104396075125),(1372,62870636635070971071570062),(1374,1121528814205984944),(1380,432),(1383,13355929156955920621615),(1392,8892344068353730928655),(1394,129206643695786),(1396,16980254908),(1397,129207314800794),(1405,9150404784419448447030),(1409,129207314800844),(1415,1085495067438088337),(1417,1013423729169129617),(1419,109412398870107956040917039),(1421,8744693534779314937998),(1425,1842038771873669164),(1431,1751932692720738310),(1432,1121530463808970936),(1435,1085496716705767594),(1436,1085496717511073962),(1437,136905372737745),(1438,1751930493697449994),(1440,15100747921),(1442,138546586230899),(1446,1612416773058781222),(1447,891425031574052344718489354278),(1448,11437526291494759424041),(1450,299598718729367594470465421318),(1452,8195009592078595304595239553302568),(1454,1823983689688825871),(1457,132506251944081),(1459,1085495068646301872),(1463,139104932561077),(1464,1010267275345448851108805279782),(1466,123708950945937),(1467,138553095626784),(1468,113259361722383),(1477,113813212414094),(1481,2914833287466285522969),(1486,108203104088588605979025455),(1494,1117024664487215311),(1499,8043708259925788590112),(1502,517946396431958042),(1504,424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x9a0afc1ab1391 0x55c0af868d1242 0x2b2434186bf0e32 0x1ebc3cd8733113a) (w 0x58442740278f72 0x65402382df004e 0x1edc08a813d0f66 0x11e2488752804f)) (q (w 0x8208ac91b13a9 0xd4013811509fe 0x4f600287b30f5a 0x87a0abc2df02c5) (w 0xf400782370c9a 0x208454982e705d6 0x1dd2007c1d3137a 0x122409e403d8972))) (q (q (w 0x2a8c24c413d804e 0x3e402341758ba6 0x21220ccc92d032f 0x9c0cb8929081e) (w 0x41c1d7419b8eea 0x1114021849b098a 0x66c3d4895b015a 0x1eb43d987b90eea)) (q (w 0x1b3409e85450f5e 0x1ac456486530d7e 0x24a056c79b0e16 0x12e4056419d847a) (w 0x66e0cd879a833f 0x4f40d0c17716ed 0x67c3d6810b09fe 0x42e0138489000a)))) (q (q (q (w 0x67e0d58a5509dd 0x6963d689f70a7d 0x6a6056810b1241 0x2b43d580ef1251) (w 0x12e43ba81a90f36 0x36c4ba88ba815b 0x42c0bb84f10f5e 0x2b605687330dbe)) (q (w 0x352085c9cb0f51 0x126c3d540ad815a 0x1eb40568b768353 0x122401340ad827a) (w 0x682056c005015a 0x1eb40cd84b90122 0x1c1a09ec4ff015a 0x1c1c3dc419b9236))) (q (q (w 0x4f40d280ad02b2 0x56424c413d800a 0x4f601380ad027a 0x120c06180e50e7d) (w 0x2b409e87ad0f52 0x2dda072c005004e 0x9c3d689d51356 0x39405684ff0122)) (q (w 0x14dc23f40ad800a 0x116c27888bb06de 0x58c39986df073a 0x7439f41a185be) (w 0x126c30484130eca 0x843dc81a10f56 0x1e6c3d787ad0f52 0x9c0568163027a))))) (q (q (q (q (w 0x122400282df01ca 0x17c01e4021804e 0x7406f40278042 0x3961e88882815b) (w 0xa7c0c8895b13d9 0x2b40728733113a 0x1edc3d686bf0d9a 0x8402f80270eea)) (q (w 0xff4479413d8f36 0x13c438681448323 0x170c0a385ad0f56 0xa7c2a281910f72) (w 0x1e6c399889d0f6e 0x4f4010805f0eea 0x51e2408830828b 0x51e0a383690d1d))) (q (q (w 0x1c042b589670f55 0xa7c0a387b90626 0x1ccc44e87b7027a 0x5143b2879b0f66) (w 0x1ee42e18192827b 0x4f6002813c828b 0x2442788aad0b59 0x15140a28733113a)) (q (w 0x1e6c14f80210a06 0x9e3db813d004e 0x6c01482090319 0x246c208401b89f6) (w 0x6c25c402989f6 0xb7c010805f0eea 0x4543d4401b804e 0x202013c01b0c4e)))) (q (q (q (w 0x1e6c14f801b0dfa 0x12444b7875280bf 0x1ecc013805f0f56 0x1eb400d879b0eea) (w 0x15b40c783ce804f 0xb7c0b180270262 0x422013c0210036 0xa7c399889d0102)) (q (w 0xf4202fc01b0f36 0x1b3444180df003a 0x1eb4013805f0d7e 0x14c4131883e803b) (w 0x14010801b003a 0x6a00ec01b0912 0x5f4005402793aa 0x12dc13888bd02d2))) (q (q (w 0x17e0108027076e 0xa7c5de889b0b61 0x83c2a98733113a 0x17c2ac879b09e2) (w 0x16c2040c027076e 0x111c399889d0882 0x17c278808113f6 0x2ddc3d64027804e)) (q (w 0x9c002801d00bf 0x9e29f87ac803b 0x2b243298043020d 0x72021c70b0d62) (w 0x1cfa00ec01b0912 0x135c063841d0072 0x1eb43dc87b30f56 0x13ec0ce8b768103)))))) (q (q (q (q (q (w 0x8400d89010f5a 0x122406a801d05be 0x2e2063c0050036 0x7427d80c70d42) (w 0x1dea00dc0210036 0x6044ea401d8292 0x27541d884b08043 0x13c0ca80211362)) (q (w 0xfe404180028043 0x6c3d787ad0f62 0x1e6c00e80038bfa 0x10c0558444803b) (w 0x1ea43ba87b10abe 0x1ebc3d687b90f66 0x7435f86ff0d9a 0x7600d80210f36))) (q (q (w 0x863cd80030ee9 0x1eb415b805b0f61 0x7400d82df0f5e 0x143ba80210f36) (w 0x1224006401d8972 0x10e25c80218eea 0x6c417f401d803a 0x291c2c48ace80b7)) (q (w 0x1ecc3d883f91432 0x21ac3cd82df0f5e 0x1bb439986df1592 0x7600e801b0de6) (w 0x12e00e804b0079 0x275c08c803901bd 0x1eb408586bf0d9a 0x12243d986bf0d9a)))) (q (q (q (w 0x6c00e85010096 0x643084039800a 0x1f943dc83390033 0xa7c042821911be) (w 0x1e6c3d987b10eea 0x6c01c8ac90c82 0x14045d680d48097 0x2852055c01b003a)) (q (w 0x50444140b990ba 0x14044eb80b90f56 0x2ac08581270f62 0x1afc366801d0f5a) (w 0xce451082190f66 0xa7c00d87b111be 0x23ca055c0390f36 0x1ea4004876515d2))) (q (q (w 0x14043db8bad16a2 0x237c19c8ac90d06 0x1982063c29f0f62 0x49c4eb819f0172) (w 0x1bc05d873e8173 0x1ea400c87ab0cc2 0xce405580c70172 0x1ec410c8a2111be)) (q (w 0x1ac400e85010f66 0x12c00d80390e16 0x13e200cc79b053e 0x763d9873f083a) (w 0xffc2028a990351 0x1eb400e810b011a 0x12c35f86ff0d9a 0xa7c56486410bce))))) (q (q (q (q (w 0x1ee42af854d074a 0x1bb410c87b30032 0x6c3cd87b10de6 0x12cc3d5401d8072) (w 0x181438084a5088e 0x1ea2037c3a5024e 0x1edc0cf86e31096 0x157c2a6801d00de)) (q (w 0x1ee42f382191442 0x1c9437f87b30f62 0x227456486410d7e 0xe437986ed0e66) (w 0x1e6c14f804b0036 0x2dba00cc0050032 0x76438814f059e 0x11ca01cc01905be))) (q (q (w 0x1eda025c30f13e2 0x1be3d787ad123e 0xb7c056812d01c9 0x1c2c36881950032) (w 0x592046c7ad0036 0x2ae406860d07ba 0x1952056c3dd0725 0x1404640b984fa)) (q (w 0x37c0558034811b 0x1eb42e986bf0d9a 0x1ecc046801b0032 0x23d402585988157) (w 0x642e984b90156 0x6c046803909fa 0x2b3c2ae87ea8097 0x12c3d886f30dda)))) (q (q (q (w 0x6c046803909e2 0x14fa025c79b0032 0x6416f80ab873a 0x12c27e87ad0f72) (w 0x45c04040bb8036 0x234025879b05be 0x2ec00c80eb0176 0x1ecc01a8ac90ca6)) (q (w 0x206002803d0f5a 0x220c25f8a990f55 0x5342a68765074a 0x21439286ed0eea) (w 0x8642af86bf0de6 0x6c3d887b30f36 0x2043d6804b0f72 0x10e021804b800a))) (q (q (w 0x2e439f408182ae 0x2164998b410f52 0x1834406818b0159 0x136c4d285c109de) (w 0x6c00c88010102 0x2e4012408d8096 0x2143a9808d0f52 0x1e6c3d987b10f6e)) (q (w 0x6440080810086 0x2b24435804b0036 0x13e416b80a6804b 0x157c10c871b0e7e) (w 0x213c03d8100810b 0x1edc3dc80851682 0x1bfc5e0804b0032 0x1bb4564886b0e4a))))))) (q (q (q (q (q (q (w 0x1afc3d887b30de6 0x1e6c16f801b004a 0x2b3c3d840258086 0x174c278860d0aba) (w 0x1bb400c879b0072 0x6c02180250de6 0x1a409786708073 0x20bc2c6838f0832)) (q (w 0x27e4305829d099a 0x1d9438d84f90e7e 0x67c589868d0bce 0x1c9437f80810096) (w 0x2b24320886b0d7e 0x1e6c10c854d074a 0x1ec401c87b90abe 0x9437986ed0f66))) (q (q (w 0x1ce2034c01b0086 0x1b8c34685e703b6 0x13c403487a91096 0x1ecc3d887b9162e) (w 0x1bfc00c804b0f36 0x1bb456486410d7e 0x6c02180250de6 0x3843d540198072)) (q (w 0x5443d788830282 0x21ac10c87b705be 0x140439986df1592 0xa7c46f83391442) (w 0x1ec403f879b0032 0x265c04440258036 0xe40a887ae8073 0x943d480090eca)))) (q (q (q (w 0x140439986df10d6 0x1edc564868316a2 0x6414f88df0672 0x6c3d8807f0f36) (w 0x2cc3d44009800a 0x963d587b103ba 0x9d439f80671571 0x86452380a90662)) (q (w 0x187c28b4039880a 0x1ebc29a88910b36 0x10144cf81c70072 0x1e6c09881a7081a) (w 0x2b24435800d0eea 0x1ec403f86f30dda 0x1eb4004801b0032 0xb403288e88073))) (q (q (w 0x19c0d680c1017e 0x2a419882750e7e 0xb62028219148e 0x10e00584610969) (w 0x12e44c804f10ce 0x14b441181bd0b9d 0x196c33b87110dce 0x12c3d487fd06ce)) (q (w 0xf44263802d0f5e 0x1034273840507ae 0x17f42c380390eca 0x1dd43db879b0262) (w 0x1c6438586d1001a 0x1fc564886b0d7e 0x2400d80190f62 0x18d2004c0050f5a))))) (q (q (q (q (w 0x1a9414e803b0022 0x237c4fc882f04b6 0x9d41eb838f08d2 0x1344f688830672) (w 0x22e432e80050f3a 0x1eb4004884f0ea6 0x1e6c10c87b705be 0x2b2443586bf0e32)) (q (w 0x6c00c87b100fe 0x57c43287648013 0x4656486831526 0x213c008812b0049) (w 0x1fc00482df02c2 0x6c3d8800d0eea 0x59a012c0190f36 0x16c4e4868f09da))) (q (q (w 0x1fc00480250032 0x3c2004c00d0eea 0x157446f8acf0526 0x96308860d0672) (w 0x612016c9b30a5d 0xc01e40398f92 0xb7c27e801d0f36 0x2cc2001c0090036)) (q (w 0x7242ef8a9305ee 0x14040bd8517038e 0x1e201dc5310262 0x1eb4206840500ba) (w 0x6c001803b0b0e 0x643cd8ac90d06 0x74c09040038012 0x1ec43d783f90432)))) (q (q (q (w 0x1ccc37986ed0dbe 0x1e6c2fe801b0077 0xb7c27e801d0006 0x1ec201ec0090036) (w 0x174c37986ed004a 0xc01e80390a02 0x6400d82df0f36 0x3bc3ba40038012)) (q (w 0x1a0c49680030972 0x6c01d879b1592 0xc7a012c79b0bfa 0x196410a862f047e) (w 0xb242e881f50e22 0x1ec436787af07f2 0x227436f8ac90c82 0x1e6c14f80250e66))) (q (q (w 0x242f585fd0036 0x6c16f84fd003a 0x29a424c401d8012 0x2400c8003003a) (w 0x2d143674003800a 0xc3cd829f0f6e 0x4cc22740098036 0x3e44b7869d1092)) (q (w 0x6640fa8305037e 0x171c2e480a50b62 0x1ebc1fc87b90eea 0x2b2434187b10d9e) (w 0x17ac37986ed0dbe 0x12e4399889d053e 0x2400d80030f36 0x237c3008ace8013)))))) (q (q (q (q (q (w 0x1ec436783f90076 0x1e6c14f86f30dda 0x26002801b0012 0xffc1b789e71449) (w 0x1ee200ec8b5008a 0x13f416f87ad0156 0x9600d80030012 0xf625c803b8042)) (q (w 0x2427e82df0739 0x2d8c5bc40098036 0x1a3433089f8808b 0x11405b819f0012) (w 0x8641988067004a 0xc00c87b10f5e 0xec01e879b0036 0xe3c4114009800a))) (q (q (w 0x18dc37489ed0bda 0xa7c2e18b51114e 0x2428180190b0e 0x1a0c35f87250e32) (w 0x2b243208219153a 0x9600187b90f36 0x2ddc4f684050095 0xcb201dc0090006)) (q (w 0x18dc59181550396 0x1bb434187250066 0x190410c8a9d0de6 0x1afc36689031592) (w 0x9401d87a916ee 0xc3dc879b0012 0x213c52885e6804b 0xc16f8011053e)))) (q (q (q (w 0x1dd43cd80190036 0x12c3304011801a 0x10ac479868d13f2 0x6400180090f36) (w 0x13bc0c488c68067 0xda01dc569086e 0x1ea401d87ab02be 0x943d680110066)) (q (w 0x343cd87750f6e 0x643d88ac90c82 0x36002807f0036 0x257c51283930f51) (w 0x103439f84050826 0x43c238804904d2 0x72454982f71662 0x14c416f85010b06))) (q (q (w 0x2eda008cac90d06 0xe0c25c81110092 0x1eb400882df10f2 0xc004800d0f36) (w 0x1224002801b0032 0x180c2724011801a 0xfc0e581d10dee 0x9d43d6882f04b6)) (q (w 0x257c55e84051676 0x29456787cb0aba 0x440bc821909e2 0x1b3443586410dda) (w 0x1ee435f8ac90de6 0x6416f879b0f62 0x34004801b0006 0x249c004c7890007))))) (q (q (q (q (w 0x461b5897a801b 0x6600483610329 0x3200dc0030c79 0x45402f402582c6) (w 0x3427f81770032 0xde3f889d48067 0x1eac41680df00ce 0x1c2c4fb863f0da2)) (q (w 0x1dd400c879b0066 0x25ac517809c8077 0xf64ea814b0766 0x1163cd80590ee9) (w 0x64012801f0125 0x124022803a8093 0xec48d84988077 0x1d92024c4ff0032))) (q (q (w 0x169c025c73f16ea 0x1c94320806b10fa 0x1afc56489a70de6 0x343ba87b90f56) (w 0x13fc0bb80490f36 0xea024c03b001a 0x136024801902ea 0x166024806d0075)) (q (w 0x269c304806b0095 0x1ee43d5879b001a 0x134024803b0eea 0x2843d5404980b2) (w 0x9400f80930eea 0x14024803b0032 0x1cfc033802e8077 0x20c3f680110306)))) (q (q (q (w 0x2b243dc83a510d6 0x1c2c38787cb0c7e 0x1dd43d8809b07f2 0x1ecc006803b0f5e) (w 0xb4400540118032 0x13f400c801f009e 0x1ec415b808e805f 0x12600680030f36)) (q (w 0xec012802f805e 0x112008c7750022 0x44012850101b2 0x13c02140118076) (w 0x440478049024e 0x64012801f0006 0x3401d87b10f36 0xacc23088448023))) (q (q (w 0xee00f804f0016 0x4600280110ee9 0x26c0fe80dd0015 0x7c027800d0f62) (w 0x10e00c8033004a 0x10341d280990305 0x26c3d681fd056e 0x34385863f0f62)) (q (w 0x4443c80430066 0x3fc00840338032 0x13f44d189568087 0x9401d83cb0086) (w 0x2c0c02f80110032 0xbc019801102b2 0x257a017c0250066 0x175451588b513f6)))))))) (q (q (q (q (q (q (q (w 0x3d415984610b76 0x12400f804f0016 0x4401788d7004a 0xffa008c0330032) (w 0x443ba401f944a 0x6c00280190912 0x1ecc3d680350023 0xab403a87a88033)) (q (w 0x643718011001a 0x29d43b24019832a 0x443cd877514d6 0x34385863f0032) (w 0x1ec2004c00906c2 0x1dd453587ab0002 0x600880030f36 0x652004c0050011))) (q (q (w 0xfe42d540198922 0x3443dc84690122 0x240c27f84d10816 0x231c362840d1106) (w 0xadc5978a630e12 0x3dc09381370252 0x4d4379826f0da2 0x24385816f0e52)) (q (w 0x29ac3d687a90f36 0x3400c87530022 0x1ea200cc7750042 0xc439f80110186) (w 0x65400c87ad0012 0x49c07487b08043 0x1ea4394801516ee 0x8400880030f12)))) (q (q (q (w 0x64006879b0f5a 0x35c0004015832a 0x1e2408185030012 0xc00a800d0f52) (w 0x640ca80090022 0x143ba81950912 0xe18a80018036 0x263d982d70f6d)) (q (w 0x2006c3490001 0xc10f4011865e 0x661ac8000802b 0x200dc52b0001) (w 0xccc000402186ba 0xbe19a8000804b 0x2018c3270001 0x278400040338652))) (q (q (w 0x10e4ef80008077 0x2022c32b0001 0x8940004049938a 0x13615a80008097) (w 0x8e202cc0030549 0x8c000405b8006 0x8e001813a8003 0x16c2001c00300e5)) (q (w 0x3ec06580cd11c2 0x19622d89fc80bb 0x1a6057893b0961 0x23843cc8afb0b55) (w 0x474372895880db 0x13642004073967a 0x1e9a03ac4f3003e 0x178a03cc01b15d6))))) (q (q (q (q (w 0x19c1b784030aa2 0x1e9c0e98331111a 0x83c3d787b70f12 0x6c0198bc10dc2) (w 0x91c44b407b8f66 0x1ee03d80330bc6 0x1ebc3db813f0f71 0x1ee03d807f8f66)) (q (w 0x162a011c0230305 0x74c033850d0e26 0x1edc3c483310a42 0x1b8435f86ff0f5e) (w 0x2062ae87b31782 0x1aca041c7a70aae 0x157400440238046 0x1e2401182550aae))) (q (q (w 0x18fc3ba85450f5e 0x2635f86ff0e16 0x1ec00d84ff0106 0x1e241d387b080f7) (w 0x2f0437087af0f6e 0x1400d807b0f66 0x19c01b8a6a80f7 0x18fc03d85450046)) (q (w 0x1e243d787750e16 0x65c08f40378036 0x28643ee8525035e 0x74c39f80370f62) (w 0x1dd43d787890b5e 0x2f0437085fd00f6 0x11a01bc7b30036 0x6fc14b82e705f2)))) (q (q (q (w 0x18ec48a827b04f2 0x52041c1d30e66 0x1994041820f0466 0x25c41d2864716ba) (w 0x1c40ce87f10f56 0x8c39f806714d6 0x151427f87af0b5e 0x1e24041c70b0c7e)) (q (w 0x1ae408d40858eea 0x22c431a854f052e 0x47c02e80fd023a 0x204429185250436) (w 0x28641fc81d30e1e 0x1b843d787b90f62 0x1bb43c480899782 0x2143ba86f30e12))) (q (q (w 0x1ec00d80370f66 0xcc2f14037800a 0xdc27f88c50ada 0xa5c2e286ce80f7) (w 0x47c02e80fd1162 0x74c2948811035e 0x1edc3c487b11432 0x2f0437087750f5e)) (q (w 0x1ec042c733113a 0x1e203dc01b0bfa 0x66c46281e7041e 0x2d3c59e86e480f3) (w 0x6bc0f8811f0436 0x74c09888bb038e 0x1ebc3c487b107f2 0x1b842fe85870eea)))))) (q (q (q (q (q (w 0x12443ac408d9782 0x17ac03c808c811f 0xdc27f801b00f6 0x1c2c31f802280f3) (w 0x147c5b380268047 0x3cc015836f0a1a 0x19c0e98bc10dc2 0xae42f884e804f)) (q (w 0xbac013828d0e7d 0x1ac4e88aeb0056 0x18ec0e985450046 0x71c535801b0e66) (w 0x1ee427f80370096 0x6c2a2802300f2 0x9e3c487750f5e 0xae14b82fb05cd))) (q (q (w 0x13cc31981cf037d 0x17407e821b0426 0x1b8435983310046 0x74c015889d1782) (w 0x2dc2025c7330c76 0x3f40fd821b0c6a 0x1acc4de833100ba 0x74c2858733113a)) (q (w 0x216202ecbc10dc2 0x7ec2f7407b85c6 0x97c13088b105fa 0x20a2015c07b0056) (w 0x29ac39f87dd085e 0x74c025806700d6 0x12e00d87af0f6e 0x4c2b1803f115d)))) (q (q (q (w 0x4e198862f0f96 0x34201fc04b0ee9 0xb0c393860707b2 0x2042025c0d300b2) (w 0x14402581d5002e 0x1c2c31f86b30306 0x1ccc44e85ad0e4a 0x5e35f8719024a)) (q (w 0x1e3c16185850e4d 0x1e2c05b80590c6a 0x5c033807700e2 0x1e4c2d6812501a6) (w 0x1e64470879715f6 0xfc3c8877100da 0x1afc3998719113a 0x1e401b801b004e))) (q (q (w 0x2b842178744802f 0x6c5758401080a 0x3e4047402780ce 0x1f0c3a3404b8d66) (w 0x14603e806b0f7e 0xdc00b853313a9 0x13cc02e405989fe 0xdac4ea405d8046)) (q (w 0x74c5e086e1003a 0x4a00ec01b00ce 0x33c16081f51162 0x1cc42482eb05da) (w 0x13cc5ce8811071a 0x1c400e87c10f8a 0x74c02e807700fa 0x2f0437085eb0b0e))))) (q (q (q (q (w 0x4e00d87330c76 0x48c1d1401d8096 0x2c6c00080bd000e 0x167c1278aab04a2) (w 0x71c217828b003e 0x1ac02887bf0e8e 0x4c00e806700fa 0x84c01640078036)) (q (w 0x4e4de833103f6 0x1dec2a485ff0145 0x101457083a5100e 0x234437080750806) (w 0x1e0c3bf801b1782 0x76033877d111e 0x15242ae815b0b45 0xab43bb899307da))) (q (q (w 0xe3450b8013003a 0x2e7445d851f06de 0x1df43bf8783111e 0x1b84468889d000e) (w 0x6c02c8bc10e66 0x5c2f580790b0e 0x10bc03a4007806e 0x1400387888027)) (q (w 0x1784040860e800f 0x9543d3891b010e 0x19c006801b0e36 0x24541078008802f) (w 0x74c00384ff002e 0x1ebc00d85450046 0x1eca004c0070086 0x6c004807f0106)))) (q (q (q (w 0x472004c7890eea 0x2dbc0424017871a 0x222006c5fd001a 0x2f04399889d11a2) (w 0x1e243ba800d0f66 0x26003801b0012 0x2f0200ec1d31229 0x2a9400a401f8c86)) (q (w 0xc444ea40158082 0x6c27f801d041e 0x2c3c5a68026805b 0x9e00d8a6b0e7e) (w 0x74c004802d04ea 0x2f04370870b0da2 0x15143d7802300d6 0x191c5aa402d8036))) (q (q (w 0x181c3d58237001e 0x1edc53585c315d6 0x2f0443086bf0e4a 0x1c403b87330c76) (w 0x742a287b90046 0x156c2ae83a50036 0x6c00e820f0aae 0x1b440e98026801f)) (q (w 0x1ac5e086e10e16 0x24016800f04ea 0x8c27f8007057e 0x1dd400d85450f5e) (w 0x1e240048007130a 0x86c0e58094801f 0x7c12f86b30426 0x1cfa00ecbc110c2))))))) (q (q (q (q (q (q (w 0x19c53587b10026 0x1b842c3805d00d6 0xfc2f587751782 0x6c3d7800f0012) (w 0x6c0078007001a 0x217a003c0050f12 0x19d439f87530fe2 0x60c033884901f2)) (q (w 0x6c093870b0c7e 0x1c093818314d6 0x1dd400d870b0c7e 0x5c40840098f12) (w 0x2f0437087b1173a 0x60c03887af03a6 0x194c09388490e52 0x1c3ba801b1592))) (q (q (w 0x2eb2003c7890012 0x19c28080098296 0x1f43d4400d800e 0x3600d800d001f) (w 0x1cfc21783810801 0x3c00d806b00ce 0x36003801b001a 0x6c0048a9702d9)) (q (w 0x4e5a080c48013 0x1c6c07c87530f66 0x97c3d486b30036 0x5e00d8ac910d6) (w 0x12443db85c50be1 0x1d4c35f8719003a 0x1c6a00ec6b301f2 0x1d4c3d9801d0026)))) (q (q (q (w 0xb8c00d80f90f52 0x140400486b3002e 0x20ec42f40138f62 0x140400d80390ea6) (w 0x3435980f90026 0x363c48775000e 0xcc57240138b4a 0x17744c3839b06da)) (q (w 0x4c01c895f0c1a 0x1c006801b0ada 0x5e42d885e8027 0x9e45ac82970c61) (w 0x1124204401d84f6 0x16c172858f0b62 0x13d400e801f04be 0x2cf431a86d90cca))) (q (q (w 0x5c3d5813914ca 0x3f444e81270ea6 0x1bfc435865301f6 0x1acc39987291726) (w 0x140c00d86bf1592 0x1ecc3d487750a8a 0x1c00687b70026 0x4e00d8775001e)) (q (w 0x1ea400d8b93008d 0x4e0098775002f 0x275401e803b02b9 0x1c006801b0296) (w 0x108c04e401d8026 0x25c0ae896b1452 0x14c3d6834d10be 0x27c00e87750036))))) (q (q (q (q (w 0x4c0038381001a 0x4e24b801a801b 0x1aca006c00d0f11 0x8d400a401d832e) (w 0x21ac00ac25f04c2 0x2b2406480fd00f6 0x1ee43d4872902de 0x5c2a2801b0f6e)) (q (w 0x6c0078775001a 0x29ac00e40178eea 0x5fc000401d8036 0x5c40b980ed01ce) (w 0xce40b587650366 0x1d4c42586490c0a 0x49c3db87b10f66 0x1afc39286ff0f72))) (q (q (w 0x18fc0c186b301f2 0x3c3d4801b0e16 0x5c00d800d003a 0x1ec42e1802a8003) (w 0x1afc38c86830f6e 0x3f407d8ac910d6 0x1acc00d81790f72 0x1c000800f0a02)) (q (w 0x1dd400b801b001a 0x16c417280148003 0x243fd84f1088e 0x3cc07d80fd0306) (w 0x1acc31f886b113a 0x6c3858ac90e66 0x1404004400f8a8a 0x14a007c00f0013)))) (q (q (q (w 0x404f814b069a 0x3c00ac067000e 0x400480070002 0x170c3ae4009800e) (w 0x13c451487db10be 0x111c236816d116a 0x21e43fd81530116 0x3cc07c83fb0702)) (q (w 0x4004801b0d66 0x2600a8007001a 0x2a1c5018203030d 0x1c00080090a02) (w 0x643c487750036 0x2b22000c021000a 0x1e07c80038006 0x231c057802f1671))) (q (q (w 0x1894009400988b6 0x1dd400287890f52 0xa2006c0210032 0xcc59b400f8002) (w 0x42b689d510f6 0x5601881a28027 0x4c08688b5136e 0x44a009c00f0002)) (q (w 0x1d4c3c487ad01f2 0x341c080190eea 0x1e2400387ae802f 0x6400d87750ea6) (w 0x5457440078002 0x2e2a00ac001116a 0xe0400b868f0d7a 0x1d4c00c878901f2)))))) (q (q (q (q (q (w 0x14003800d0eea 0xc00d40078042 0x124400340038002 0x5e00080b4801b) (w 0x422d895110bd 0x1214004401d800e 0x15c185800b020a 0x26003800108b6)) (q (w 0x1ecc01a800f00bd 0x1ba005c01d0f5a 0x17f4006800b0002 0x2e00e87b300be) (w 0x3e000800f00a9 0x151400fca6b0045 0x2c00787af0f12 0x2c009801b003a))) (q (q (w 0x7c3d7400b8eea 0x2c02f400f8f12 0x2c2005c019003a 0x3c001802301e6) (w 0x151400d87890f5e 0x14845a086688007 0x1ebc0e980070f66 0x1ea4004801b0f12)) (q (w 0x5c00687b70016 0x2c00080db00c2 0x240f080028013 0x643ba800b0002) (w 0x3ac01a4003800a 0x263d687b30002 0x18c42381b31255 0x60c1e884a3094a)))) (q (q (q (w 0x217c033888301be 0x1c31387a9069a 0x1b343d987ab0f5a 0x21f4385863f0d7e) (w 0x2e2fe80090de6 0x26005800900bd 0x9401887cf06f9 0x3cc034400b8002)) (q (w 0x1764075804502de 0x6c000845b0016 0x1ea40f1816e8017 0x59c1558048801f) (w 0x217c242837d002a 0x400587ab001e 0x243d6801b000e 0x14f446340098f12))) (q (q (w 0x1c2c31f800114d6 0x50c42f400b8036 0x17c00380010016 0x1a0447540098012) (w 0x231c00880688017 0x116c00d800b01e6 0x2442005c2930002 0x2c3d4804f1382)) (q (w 0x1c00d87af03a6 0x13430d800108b6 0xc27e80011016 0x403287890012) (w 0x34004800309fa 0x3c05980e28017 0x1eb43db87af0f56 0x24001801b0002))))) (q (w 0x1e242fe800b001a 0x643ba800b00be 0x122c0034001800a 0x210002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h107 h108 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z999 82),(R (R Z2009 u111 111) u119 119),Z3195⟩,⟨Z328,Z1211,(R u108 (R u107 Z2250 107) 108),Z3578⟩,⟨(R u107 Z542 107),Z1414,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3827⟩,⟨(R Z747 u31 31),(R u107 Z1789 107),(R Z2802 u114 114),Z3977⟩⟩,⟨⟨(R u65 Z126 65),Z1053,Z2040,(R u63 Z3267 63)⟩,⟨Z350,Z1251,Z2276,Z3637⟩,⟨(R u108 Z606 108),(R (R Z1470 u31 31) u61 61),Z2652,Z3866⟩,⟨Z790,(R u108 (R u98 Z1840 98) 108),(R (R Z2910 u119 119) u128 128),Z4059⟩⟩,⟨⟨(R u1 Z211 1),Z1100,Z2059,Z3339⟩,⟨Z404,(R u18 Z1290 18),Z2333,Z3738⟩,⟨Z643,Z1509,(R Z2697 u114 114),Z3906⟩,⟨(R u82 Z906 82),Z1894,Z2965,Z4109⟩⟩,⟨⟨Z287,(R (R Z1155 u31 31) u55 55),Z2109,Z3500⟩,⟨(R u65 Z450 65),Z1344,Z2449,Z3789⟩,⟨Z665,(R u127 (R u95 Z1598 95) 127),Z2761,Z3940⟩,⟨Z961,(R u98 Z1943 98),Z3010,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1009 82),Z2014,(R Z3200 u61 61)⟩,⟨Z332,Z1218,(R u108 (R u107 Z2255 107) 108),Z3589⟩,⟨(R u107 Z551 107),Z1424,(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R u95 Z753 95),(R Z1795 u97 97),Z2872,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1063,Z2044,Z3317⟩,⟨Z363,(R Z1260 u17 17),(R Z2299 u61 61),Z3670⟩,⟨Z621,(R u95 Z1475 95),Z2656,Z3875⟩,⟨Z805,Z1866,Z2932,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1113 82),Z2070,Z3445⟩,⟨(R u1 Z417 1),(R u18 Z1303 18),Z2343,Z3749⟩,⟨Z650,Z1533,(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨Z917,(R Z1901 u97 97),Z2972,Z4128⟩⟩,⟨⟨Z306,Z1161,(R u34 Z2134 34),Z3536⟩,⟨Z491,(R (R Z1364 u31 31) u59 59),Z2459,Z3800⟩,⟨Z670,(R u98 Z1735 98),(R Z2778 u50 50),Z3952⟩,⟨(R Z965 u81 81),Z1958,(R Z3017 u114 114),(R Z965 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1025,Z2019,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z341,(R Z1230 u96 96),(R u108 (R u107 Z2259 107) 108),Z3595⟩,⟨(R u107 Z558 107),(R Z1441 u96 96),Z2623,Z3847⟩,⟨Z777,(R u34 Z1812 34),(R Z2884 u55 55),Z4044⟩⟩,⟨⟨Z184,(R Z1072 u81 81),Z2051,Z3323⟩,⟨Z391,Z1274,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3686⟩,⟨Z628,(R u95 Z1484 95),Z2678,Z3882⟩,⟨Z812,Z1880,(R (R Z2938 u59 59) u61 61),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1121 82),(R (R Z2088 u33 33) u43 43),Z3465⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),Z2354,Z3762⟩,⟨Z654,Z1545,Z2736,Z3924⟩,⟨Z934,(R u34 Z1906 34),(R Z2991 u50 50),Z4135⟩⟩,⟨⟨Z314,(R u95 Z1172 95),(R u108 (R u98 Z2157 98) 108),Z3543⟩,⟨(R Z509 u66 66),(R u95 Z1379 95),Z2488,Z3806⟩,⟨(R Z720 u110 110),Z1752,Z2783,Z3964⟩,⟨Z970,(R Z1982 u55 55),(R (R Z3094 u44 44) u59 59),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1038,Z2027,(R u63 Z3235 63)⟩,⟨Z345,Z1242,(R u108 Z2266 108),Z3620⟩,⟨(R Z590 u44 44),Z1453,(R Z2644 u123 123),Z3858⟩,⟨Z782,(R u98 Z1829 98),Z2904,Z4049⟩⟩,⟨⟨Z194,(R u18 Z1083 18),Z2055,Z3331⟩,⟨Z400,(R Z1283 u81 81),(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨Z633,Z1500,Z2682,Z3886⟩,⟨Z821,Z1887,(R (R Z2960 u123 123) u125 125),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1141,Z2096,Z3491⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),(R u63 Z2396 63),Z3773⟩,⟨Z659,(R u127 (R u95 Z1592 95) 127),(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨(R Z941 u17 17),(R u34 Z1922 34),Z2997,Z4140⟩⟩,⟨⟨Z318,Z1186,(R u108 (R u107 Z2200 107) 108),Z3560⟩,⟨Z518,Z1397,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3813⟩,⟨Z724,(R u107 Z1777 107),Z2793,Z3971⟩,⟨(R u18 Z981 18),Z1997,(R u108 Z3117 108),(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z3197⟩,⟨Z329,Z1212,(R u108 (R u107 Z2252 107) 108),Z3579⟩,⟨(R u107 Z545 107),(R Z1415 u32 32),Z2594,Z3829⟩,⟨(R Z748 u31 31),(R u107 Z1790 107),(R Z2804 u114 114),Z3980⟩⟩,⟨⟨(R u65 Z127 65),Z1057,Z2041,(R u63 Z3269 63)⟩,⟨Z351,Z1254,Z2283,Z3639⟩,⟨(R u108 Z609 108),(R (R Z1471 u31 31) u61 61),Z2653,Z3868⟩,⟨Z792,(R u98 Z1841 98),(R Z2911 u128 128),Z4060⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1103 82),Z2061,Z3341⟩,⟨Z405,(R u18 Z1293 18),Z2339,Z3739⟩,⟨Z645,Z1510,(R Z2699 u114 114),Z3908⟩,⟨(R u82 Z907 82),Z1898,Z2966,Z4110⟩⟩,⟨⟨Z288,(R u95 Z1157 95),(R Z2115 u97 97),Z3506⟩,⟨(R u65 Z452 65),Z1349,Z2450,Z3791⟩,⟨Z667,(R u127 (R u95 Z1599 95) 127),Z2762,Z3945⟩,⟨Z962,(R u98 Z1944 98),(R Z3013 u114 114),Z4167⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1011 82),Z2016,(R Z3201 u61 61)⟩,⟨Z333,Z1224,(R u108 (R u107 Z2256 107) 108),Z3591⟩,⟨(R u107 Z554 107),Z1428,(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u95 Z758 95),(R u34 Z1800 34),(R Z2880 u55 55),Z4038⟩⟩,⟨⟨Z139,Z1065,Z2045,Z3318⟩,⟨Z382,Z1265,(R Z2300 u61 61),Z3680⟩,⟨Z622,(R u95 Z1476 95),Z2665,Z3877⟩,⟨Z807,Z1867,(R (R Z2933 u59 59) u61 61),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1114 82),Z2074,Z3460⟩,⟨(R u1 Z420 1),(R u18 Z1306 18),Z2345,Z3756⟩,⟨Z651,Z1534,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z922,(R Z1903 u97 97),Z2977,Z4129⟩⟩,⟨⟨Z308,(R u95 Z1163 95),(R u34 Z2135 34),Z3539⟩,⟨Z492,(R (R Z1366 u31 31) u59 59),(R Z2460 u44 44),Z3801⟩,⟨Z681,(R u98 Z1739 98),(R Z2779 u50 50),Z3956⟩,⟨(R Z966 u81 81),Z1965,Z3071,(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1027,Z2020,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z342,Z1235,(R u108 Z2261 108),Z3596⟩,⟨Z565,(R Z1442 u96 96),Z2630,Z3848⟩,⟨Z778,(R u98 Z1826 98),Z2897,Z4045⟩⟩,⟨⟨Z185,Z1076,Z2052,Z3325⟩,⟨Z392,Z1277,(R (R Z2324 u110 110) u111 111),Z3688⟩,⟨Z630,(R u95 Z1485 95),Z2679,Z3883⟩,⟨Z814,Z1881,Z2946,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1129,(R u107 Z2091 107),Z3467⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),(R u63 Z2385 63),Z3763⟩,⟨Z656,Z1546,Z2745,(R (R Z3925 u32 32) u96 96)⟩,⟨Z935,(R u34 Z1910 34),Z2992,Z4136⟩⟩,⟨⟨Z315,(R Z1178 u119 119),(R u108 (R u98 Z2158 98) 108),Z3547⟩,⟨Z512,(R u95 Z1384 95),Z2499,Z3808⟩,⟨(R Z721 u110 110),Z1765,Z2787,Z3965⟩,⟨(R u18 Z971 18),(R Z1983 u55 55),(R (R Z3096 u44 44) u59 59),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1039,Z2028,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z346,Z1245,(R u108 Z2267 108),Z3632⟩,⟨Z593,Z1455,(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z784,(R u108 (R u98 Z1836 98) 108),(R (R Z2906 u119 119) u128 128),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1087 18),Z2056,Z3333⟩,⟨Z401,(R Z1285 u81 81),Z2330,Z3733⟩,⟨Z634,Z1506,Z2690,Z3897⟩,⟨(R Z828 u96 96),Z1888,(R (R Z2961 u123 123) u125 125),Z4104⟩⟩,⟨⟨Z244,(R (R Z1151 u31 31) u55 55),(R u107 Z2102 107),Z3493⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),(R u63 Z2398 63),Z3774⟩,⟨Z660,(R u127 (R u95 Z1594 95) 127),(R (R Z2752 u119 119) u125 125),Z3936⟩,⟨Z950,(R u98 Z1932 98),Z2998,Z4153⟩⟩,⟨⟨Z319,Z1189,(R u108 (R u107 Z2205 107) 108),Z3572⟩,⟨Z524,Z1398,Z2525,Z3817⟩,⟨Z725,Z1778,Z2794,Z3972⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),(R u18 Z983 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1007 82),Z2011,(R Z3198 u61 61)⟩,⟨Z330,Z1214,(R u108 (R u107 Z2253 107) 108),Z3582⟩,⟨(R u107 Z547 107),(R Z1420 u32 32),Z2598,Z3830⟩,⟨(R Z749 u31 31),Z1791,(R Z2805 u114 114),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1058,Z2042,(R u63 Z3270 63)⟩,⟨Z352,(R Z1256 u17 17),Z2285,Z3641⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),Z2654,Z3873⟩,⟨Z795,Z1852,Z2912,Z4061⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1107 82),Z2062,Z3384⟩,⟨Z406,(R u18 Z1297 18),Z2341,Z3742⟩,⟨Z646,(R Z1526 u32 32),Z2700,Z3909⟩,⟨(R u82 Z910 82),(R Z1899 u97 97),Z2969,Z4113⟩⟩,⟨⟨(R Z298 u66 66),Z1158,(R u34 Z2122 34),Z3524⟩,⟨Z455,Z1355,(R Z2456 u44 44),Z3793⟩,⟨Z668,(R (R u95 Z1600 95) u96 96),Z2767,(R (R Z3946 u32 32) u96 96)⟩,⟨Z963,(R u98 Z1950 98),(R Z3015 u114 114),Z963⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1012 82),Z2017,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z335,Z1227,(R u108 (R u107 Z2257 107) 108),Z3593⟩,⟨(R u107 Z556 107),Z1429,(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R u95 Z764 95),(R u34 Z1802 34),(R Z2881 u55 55),Z4040⟩⟩,⟨⟨Z172,Z1069,Z2046,Z3319⟩,⟨Z383,Z1268,(R Z2302 u61 61),Z3682⟩,⟨Z624,Z1478,(R Z2670 u50 50),Z3880⟩,⟨Z808,Z1868,(R (R Z2934 u59 59) u61 61),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1115 82),Z2083,Z3462⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),Z2348,Z3758⟩,⟨Z652,Z1535,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨Z924,(R Z1904 u97 97),Z2978,Z4131⟩⟩,⟨⟨Z309,(R u95 Z1166 95),(R u108 (R u98 Z2145 98) 108),Z3540⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),(R u108 Z2479 108),Z3803⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2781,Z3959⟩,⟨(R Z967 u81 81),Z1971,(R (R Z3092 u44 44) u59 59),(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1032,Z2021,(R (R Z3228 u110 110) u125 125)⟩,⟨Z343,Z1236,(R u108 Z2262 108),Z3598⟩,⟨Z571,Z1447,(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z779,(R u108 (R u98 Z1827 98) 108),Z2898,Z4046⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1077 18),Z2053,Z3327⟩,⟨Z395,Z1280,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3703⟩,⟨Z631,(R u95 Z1487 95),Z2680,Z3884⟩,⟨Z816,Z1882,Z2958,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1132,(R u107 Z2093 107),Z3488⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),(R u63 Z2390 63),Z3764⟩,⟨Z657,(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨Z936,(R u34 Z1911 34),Z2994,Z4137⟩⟩,⟨⟨Z316,Z1182,(R u98 Z2163 98),Z3553⟩,⟨Z513,(R Z1391 u123 123),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3809⟩,⟨(R Z722 u110 110),(R (R Z1768 u33 33) u43 43),Z2788,(R (R Z3966 u32 32) u96 96)⟩,⟨(R u18 Z972 18),(R Z1984 u55 55),(R u108 Z3111 108),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1043,Z2031,(R u63 Z3265 63)⟩,⟨Z347,Z1247,(R u108 Z2269 108),Z3633⟩,⟨(R u108 Z595 108),Z1464,(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z786,(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z4055⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1089 18),Z2057,Z3335⟩,⟨Z402,(R Z1286 u81 81),Z2331,Z3735⟩,⟨Z637,Z1507,Z2691,Z3902⟩,⟨(R u18 Z891 18),Z1892,(R Z2962 u123 123),Z4105⟩⟩,⟨⟨Z275,(R (R Z1153 u31 31) u55 55),(R u107 Z2103 107),Z3495⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),(R u63 Z2402 63),Z3786⟩,⟨Z663,(R u127 (R u95 Z1595 95) 127),Z2753,Z3938⟩,⟨Z952,(R u98 Z1937 98),Z3003,Z4157⟩⟩,⟨⟨Z320,Z1192,(R u107 Z2211 107),Z3574⟩,⟨Z529,Z1403,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3823⟩,⟨Z729,(R u107 Z1780 107),Z2795,Z3975⟩,⟨(R u18 Z985 18),(R Z2006 u111 111),Z3177,(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1008 82),Z2013,(R Z3199 u61 61)⟩,⟨Z331,Z1215,(R u108 (R u107 Z2254 107) 108),Z3585⟩,⟨(R u107 Z548 107),Z1423,Z2604,Z3832⟩,⟨(R Z750 u31 31),(R u107 Z1792 107),Z2859,Z4034⟩⟩,⟨⟨(R u65 Z129 65),Z1059,Z2043,(R u63 Z3272 63)⟩,⟨Z357,(R Z1259 u17 17),(R Z2297 u61 61),Z3651⟩,⟨Z618,(R u95 Z1474 95),Z2655,Z3874⟩,⟨Z804,Z1854,Z2922,Z4064⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1109 82),Z2064,Z3439⟩,⟨(R u1 Z411 1),(R u18 Z1299 18),Z2342,Z3745⟩,⟨Z648,Z1532,Z2710,Z3912⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1900 u97 97),Z2971,Z4124⟩⟩,⟨⟨Z300,(R u95 Z1160 95),(R u34 Z2125 34),Z3531⟩,⟨Z486,(R (R Z1363 u31 31) u59 59),(R Z2458 u44 44),Z3794⟩,⟨Z669,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2768,Z3951⟩,⟨(R Z964 u81 81),(R Z1955 u110 110),(R Z3016 u114 114),(R Z964 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1023,Z2018,(R (R Z3225 u125 125) u128 128)⟩,⟨Z336,(R Z1229 u96 96),(R u108 (R u107 Z2258 107) 108),Z3594⟩,⟨(R u107 Z557 107),Z1440,(R (R Z2620 u55 55) u59 59),Z3845⟩,⟨(R Z772 u111 111),(R u34 Z1811 34),(R Z2883 u55 55),Z4041⟩⟩,⟨⟨Z173,(R Z1070 u81 81),Z2047,Z3321⟩,⟨Z387,Z1271,Z2320,Z3684⟩,⟨Z626,Z1479,(R Z2673 u50 50),Z3881⟩,⟨Z810,(R Z1877 u33 33),(R (R Z2935 u59 59) u61 61),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1120 82),(R (R Z2086 u33 33) u43 43),Z3464⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),Z2351,Z3760⟩,⟨Z653,Z1536,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨Z926,Z1905,(R Z2990 u50 50),Z4132⟩⟩,⟨⟨Z310,(R u95 Z1169 95),(R u98 Z2151 98),Z3542⟩,⟨Z498,(R u95 Z1378 95),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3805⟩,⟨(R Z719 u110 110),Z1746,Z2782,Z3960⟩,⟨(R Z969 u81 81),(R Z1979 u55 55),(R Z3093 u59 59),(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1037,Z2025,(R (R Z3229 u110 110) u128 128)⟩,⟨Z344,Z1239,(R u108 Z2265 108),Z3613⟩,⟨(R Z588 u44 44),Z1452,(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨Z781,(R u98 Z1828 98),Z2901,Z4048⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1081 18),Z2054,Z3328⟩,⟨Z399,(R Z1282 u81 81),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3704⟩,⟨Z632,(R Z1498 u125 125),Z2681,Z3885⟩,⟨Z818,Z1886,(R (R Z2959 u123 123) u125 125),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1135,(R u107 Z2094 107),Z3489⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R u63 Z2392 63),Z3765⟩,⟨Z658,(R Z1548 u96 96),(R (R Z2748 u119 119) u125 125),Z3931⟩,⟨(R Z940 u17 17),(R u34 Z1916 34),Z2995,Z4139⟩⟩,⟨⟨Z317,Z1185,(R u108 (R u107 Z2198 107) 108),Z3559⟩,⟨Z517,Z1394,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3810⟩,⟨(R Z723 u110 110),(R (R Z1770 u33 33) u43 43),Z2789,Z3969⟩,⟨(R u18 Z974 18),Z1988,(R u108 Z3113 108),(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1048 u17 17),Z2039,(R u63 Z3266 63)⟩,⟨Z349,Z1248,(R u108 Z2275 108),Z3635⟩,⟨(R u108 Z600 108),(R (R Z1469 u31 31) u61 61),Z2647,Z3864⟩,⟨Z788,(R u108 (R u98 Z1839 98) 108),(R (R Z2909 u119 119) u128 128),Z4056⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1094 18),Z2058,Z3337⟩,⟨Z403,Z1288,Z2332,Z3737⟩,⟨Z638,Z1508,(R Z2696 u114 114),(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1893,(R (R Z2964 u123 123) u125 125),Z4108⟩⟩,⟨⟨Z277,(R (R Z1154 u31 31) u55 55),(R u107 Z2106 107),Z3496⟩,⟨(R u65 Z449 65),Z1341,Z2435,Z3787⟩,⟨Z664,(R u127 (R u95 Z1597 95) 127),Z2755,Z3939⟩,⟨Z953,(R u98 Z1938 98),Z3004,Z4161⟩⟩,⟨⟨Z322,(R Z1203 u32 32),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3575⟩,⟨Z541,Z1404,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3826⟩,⟨Z735,(R u107 Z1781 107),(R Z2801 u114 114),Z3976⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),Z3194,(R u82 Z997 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
