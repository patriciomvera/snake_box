import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 11879702697) (lf 119311441666201) (lf 3244363)) (node (lf 3422773267) (lf 12416639145) (lf 13208400238713586335782) (lf 3539325)) (node (lf 990895282651873420) (lf 56630151028807) (lf 68727597867123) (lf 100066161770526)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 3514795) (lf 13825065027))) (node (node (lf 1269903) (lf 133603213615283) (lf 6241869909) (lf 3408225)) (node (lf 100066162573463) (lf 103916399648923) (lf 108807751456828358694338600) (lf 113259361976336)) (node (lf 2080612377) (lf 7047094345) (lf 66528440393817) (lf 12482723875)) (node (lf 12550774955) (lf 7583965261) (lf 3326247) (lf 13825343566))) (node (node (lf 43432789811215) (lf 12148170901) (lf 778331) (lf 3391851)) (node (lf 972861642219094152) (lf 11658900734476825231388) (lf 129758144315562) (lf 102264782405656)) (node (lf 1482925) (lf 58829979639883) (lf 8389615675) (lf 15369355310)) (node (lf 12684992683) (lf 133605361377491) (lf 3326259) (lf 128657491050586))) (node (node (lf 79724190736521) (lf 101717107957927) (lf 128658297356515) (lf 3473779)) (node (lf 120409073885339) (lf 1515697) (lf 1657386792527921200) (lf 100066027552796)) (node (lf 127005875314855) (lf 6241755211) (lf 1007711) (lf 12214730806)) (node (lf 11142112669538808283150) (lf 119311441748167) (lf 3244349) (lf 133056342933606)))) (node (node (node (lf 4764917767) (lf 797232803100295312) (lf 52232909905995) (lf 3440975)) (node (lf 99516339658901) (lf 12416524441) (lf 127558852821190) (lf 3441023)) (node (lf 2080595991) (lf 118211393167559) (lf 68727597867061) (lf 14362591262)) (node (lf 15637881001) (lf 114912858267791) (lf 3260685) (lf 15435874371))) (node (node (lf 1663131) (lf 133053390684339) (lf 68725718605901) (lf 3514795)) (node (lf 1253401) (lf 103366643826842) (lf 1925227) (lf 15369109520)) (node (lf 237593) (lf 15638012103) (lf 66528306077785) (lf 1876003)) (node (lf 129205167055019) (lf 114912858284177) (lf 3326251) (lf 14631485530))) (node (node (lf 43433863667727) (lf 16443187381) (lf 6376087583) (lf 3539307)) (node (lf 1269787) (lf 12685058205) (lf 68727060930667) (lf 119856968712216)) (node (lf 1368103) (lf 129206509478091) (lf 8255266907) (lf 133052584837166)) (node (lf 15906250925) (lf 7852433491) (lf 3424567) (lf 14630748250))) (node (node (lf 97316510998665) (lf 101167352037526) (lf 827491) (lf 3424633)) (node (lf 981886983952629915) (lf 680003) (lf 1990771) (lf 14362574876)) (node (lf 126456052383911) (lf 14832738507) (lf 778303) (lf 12482797626)) (node (lf 96768768688294) (lf 118761685926086) (lf 3547567) (lf 133056611369066)))) (node (node (node (lf 110511187435657) (lf 63225878454323) (lf 104576584825607806998102042) (lf 3277139)) (node (lf 1237015) (lf 34638710399019) (lf 1908841) (lf 83572547584016)) (node (lf 17044242358287) (lf 117661570236615) (lf 134705476960436) (lf 126454441230366)) (node (lf 32438747504683) (lf 114363102445710) (lf 3195173) (lf 983107))) (node (node (lf 10537279629) (lf 4094074931) (lf 8389369885) (lf 3359079)) (node (lf 101715094462601) (lf 1548349) (lf 13355992207901063921706) (lf 133050571571216)) (node (lf 352291) (lf 14027399305) (lf 13872496543863466164312) (lf 983075)) (node (lf 1417261) (lf 114912656949392) (lf 3440943) (lf 15705227370))) (node (node (lf 96217938927759) (lf 9002857885867424759956) (lf 729169) (lf 3441009)) (node (lf 32437673615379) (lf 4228341807) (lf 130307900154029) (lf 128653061865496)) (node (lf 30239724199943) (lf 15772262603) (lf 68727732019293) (lf 12214362166)) (node (lf 1433647) (lf 16443416787) (lf 3211577) (lf 917605))) (node (node (lf 936828446616682632) (lf 66524279136297) (lf 1876195) (lf 3187075)) (node (lf 121506572230805) (lf 11953940565911115726914) (lf 111830139851395168316571698) (lf 126454307012636)) (node (lf 3825541159) (lf 15906513101) (lf 3195139) (lf 12483076154)) (node (lf 96218677297294) (lf 118211594469526) (lf 3260741) (lf 983152)))) (node (node (node (lf 1171597) (lf 92484965266054652776169490) (lf 120960977617050) (lf 3473755)) (node (lf 100615985504407) (lf 94905178124558541550665770) (lf 66527500754985) (lf 95667175669776)) (node (lf 10671571094) (lf 5436416071) (lf 7986896999) (lf 10604183582)) (node (lf 10994736881380184383522) (lf 5436465225) (lf 3326245) (lf 13825253454))) (node (node (lf 112710479126669) (lf 7852236853) (lf 995415378645057692) (lf 3506535)) (node (lf 119307280490633) (lf 68723570860061) (lf 130307900334251) (lf 86871619387416)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 13872496542763149099064) (lf 113261375242286)) (node (lf 7315267629) (lf 12470512450370236071954) (lf 3211569) (lf 1753212))) (node (node (lf 13892837519) (lf 93696104730989123407855654) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 102815008792731) (lf 4228243487) (lf 62129722695729) (lf 10201563160)) (node (lf 88858040197222780681601030) (lf 15772377291) (lf 14020088513050675347516) (lf 12214640694)) (node (lf 25841409253391) (lf 14564368533) (lf 3359035) (lf 1876088))) (node (node (lf 936845489248239752) (lf 11511025036863824265240) (lf 1892455) (lf 3416479)) (node (lf 121508719730837) (lf 1876173) (lf 134156727894194) (lf 10469965852)) (node (lf 89464347826477860678582280) (lf 8707854109071898132620) (lf 3326211) (lf 12483166266)) (node (lf 62125695688721) (lf 8120901705) (lf 3227975) (lf 1015928))))) (node (node (node (node (lf 1006706695) (lf 11879702673) (lf 119311374647496) (lf 3342667)) (node (lf 5570256915) (lf 12416639129) (lf 13208400238713586106406) (lf 3359103)) (node (lf 8117414155484147122316) (lf 56630151012359) (lf 66528306159701) (lf 102265185058846)) (node (lf 12416589993) (lf 12322848423588720590862) (lf 3547567) (lf 1753155))) (node (node (lf 1400975) (lf 133603213631667) (lf 6241869901) (lf 3440993)) (node (lf 117658348617879) (lf 103916399583387) (lf 128108608430249) (lf 14362476560)) (node (lf 253981) (lf 7047159881) (lf 66528440393785) (lf 13825064995)) (node (lf 129205167038635) (lf 7583965257) (lf 3424553) (lf 133054732320846))) (node (node (lf 43433863553039) (lf 16443154611) (lf 778319) (lf 3441003)) (node (lf 972878684850667668) (lf 12685107381) (lf 1062978719843958954) (lf 10201096216)) (node (lf 1876141) (lf 12175256455500821782594) (lf 8255332459) (lf 126455514972206)) (node (lf 11611234445) (lf 119861130461395) (lf 3424565) (lf 14630649946))) (node (node (lf 97316511015053) (lf 100617327796375) (lf 133056343867619) (lf 3252619)) (node (lf 12550660251) (lf 12617973936) (lf 1657386792527724592) (lf 102265050841116)) (node (lf 127005875364007) (lf 7315497035) (lf 1007679) (lf 133053121708086)) (node (lf 97318524510375) (lf 119311441748119) (lf 3309885) (lf 15436021862)))) (node (node (node (lf 4765048839) (lf 1466419) (lf 104576584825608357357961290) (lf 3457359)) (node (lf 117108525703317) (lf 833265998702641304) (lf 127558852821158) (lf 3473791)) (node (lf 2080595983) (lf 127007486189767) (lf 134706483601589) (lf 119857371365406)) (node (lf 15637749897) (lf 113813078204559) (lf 3490079) (lf 15704342595))) (node (node (lf 1663147) (lf 133053390700723) (lf 68725718605853) (lf 3162467)) (node (lf 84122774184073) (lf 103366643761306) (lf 59930565173323) (lf 126453501706256)) (node (lf 237585) (lf 13490512009) (lf 66528306077753) (lf 15704342563)) (node (lf 15772016811) (lf 114912791199944) (lf 3375405) (lf 1753189))) (node (node (lf 10671497359) (lf 12685058197) (lf 6241853521) (lf 3285391)) (node (lf 32437673631771) (lf 12684992669) (lf 68726792478765) (lf 10201374744)) (node (lf 30239724216359) (lf 13893214411) (lf 8255266875) (lf 11677925422)) (node (lf 15906349229) (lf 7852499029) (lf 3473719) (lf 15436914790))) (node (node (lf 114910844559501) (lf 100617260679318) (lf 860261) (lf 3449251)) (node (lf 1286173) (lf 811075) (lf 111830139851395719213367378) (lf 119857237147676)) (node (lf 126456052433063) (lf 15906480331) (lf 1720442135784439870) (lf 113262180548666)) (node (lf 792729753094504590) (lf 972895731106496662) (lf 3178821) (lf 15704457322)))) (node (node (node (lf 110512261243017) (lf 32439284424723) (lf 121510733439131) (lf 3342675)) (node (lf 30238650343447) (lf 34638710399003) (lf 66528037642343) (lf 85771570872336)) (node (lf 86441664369572064459407374) (lf 126457663258823) (lf 8121147507) (lf 128653464518686)) (node (lf 58827831894059) (lf 113813011087502) (lf 3227941) (lf 1015875))) (node (node (lf 11611119757) (lf 7852171315) (lf 121510733455517) (lf 3408231)) (node (lf 119307280507017) (lf 33539064504349) (lf 13355992207901063725098) (lf 9664659472)) (node (lf 417827) (lf 15638143177) (lf 13872496543863466164280) (lf 100067235512366)) (node (lf 3288703019) (lf 1728595) (lf 3457327) (lf 1753200))) (node (node (lf 113810124972175) (lf 1499191) (lf 1585318752055656528) (lf 3457393)) (node (lf 50031738740763) (lf 4228341791) (lf 130307833233580) (lf 10201464856)) (node (lf 56628540203047) (lf 129207314800843) (lf 68727329366109) (lf 113261912113206)) (node (lf 26941189349415) (lf 14295916693) (lf 3277113) (lf 1876080))) (node (node (lf 7674638247921714299016) (lf 66524279136281) (lf 1908965) (lf 3219847)) (node (lf 103914386186381) (lf 1679561) (lf 134706483716275) (lf 128653330300956)) (node (lf 3825606697) (lf 15906611405) (lf 3260675) (lf 15369453626)) (node (lf 1450033) (lf 1777753) (lf 3293509) (lf 1015920)))) (node (node (node (lf 1269901) (lf 92487031319405306755432466) (lf 120960977551514) (lf 3490139)) (node (lf 118208171548823) (lf 94905178124558541550665754) (lf 66528037642313) (lf 100065222246416)) (node (lf 10671571086) (lf 5973286983) (lf 7986896951) (lf 10604216350)) (node (lf 102816082665643) (lf 7583965263) (lf 3162407) (lf 15369617486))) (node (node (lf 112711552966797) (lf 93091568025198314593337364) (lf 121510666338460) (lf 3211625)) (node (lf 119309428007061) (lf 68723570810909) (lf 129207851638955) (lf 10200834072)) (node (lf 1417385) (lf 1663051) (lf 8389615731) (lf 14362722350)) (node (lf 7315365933) (lf 120410953392339) (lf 3326257) (lf 14630559834))) (node (node (lf 13892968591) (lf 93696104730989123407855638) (lf 106994141352965631956762658) (lf 3359091)) (node (lf 120407194837147) (lf 11732412989545260630046) (lf 62129722499121) (lf 86871887822876)) (node (lf 88859811120682653817520134) (lf 1053962173398221003) (lf 14020088513050675216444) (lf 15369420854)) (node (lf 11142112670088899674150) (lf 16443482325) (lf 3391803) (lf 1876092))) (node (node (lf 1812127763) (lf 11511308765289616048152) (lf 57731273482311) (lf 3441021)) (node (lf 846763051944411276) (lf 1876181) (lf 134156727763122) (lf 10469998620)) (node (lf 11879653543) (lf 1695823) (lf 3350935) (lf 133053390143546)) (node (lf 11215841098488869093392) (lf 5973286937) (lf 3293511) (lf 11215841098488869093392))))) (node (node (node (node (lf 2617368583) (lf 11879686289) (lf 119311240331416) (lf 3359055)) (node (lf 5570453523) (lf 101717107875993) (lf 13208400238163494748198) (lf 3383707)) (node (lf 990895282651824268) (lf 12027628456416746422278) (lf 66528306159669) (lf 10603749406)) (node (lf 11879653513) (lf 12322848423038629232654) (lf 3383707) (lf 14630469699))) (node (node (lf 1663119) (lf 102266796671155) (lf 8389369947) (lf 3473761)) (node (lf 117659959230615) (lf 102816351084699) (lf 128108541542600) (lf 119856431841296)) (node (lf 253977) (lf 14027399367) (lf 66528440295513) (lf 1753123)) (node (lf 15772000427) (lf 7583965201) (lf 3162411) (lf 13825409102))) (node (node (lf 25840603750407) (lf 12685090997) (lf 778271) (lf 3457387)) (node (lf 972878684850667656) (lf 12685107373) (lf 129207784521898) (lf 113259898847256)) (node (lf 1876149) (lf 12175328513094859710530) (lf 8255332443) (lf 128654538260526)) (node (lf 15906218155) (lf 133055538430163) (lf 3359031) (lf 133055537627226))) (node (node (lf 97316511015049) (lf 101167352135846) (lf 133056612303075) (lf 3375481)) (node (lf 14698143899) (lf 581699) (lf 1657386792259289136) (lf 10469531676)) (node (lf 100067236446375) (lf 6241787981) (lf 974943) (lf 12214796342)) (node (lf 97318524510351) (lf 119311441649815) (lf 3244351) (lf 15436054630)))) (node (node (node (lf 9740205143287027277830) (lf 32439284441139) (lf 104576584825608357357961242) (lf 3490127)) (node (lf 116560313385109) (lf 1531963) (lf 127558852591782) (lf 3506559)) (node (lf 4228112411) (lf 127008023060679) (lf 134706416615636) (lf 10604027934)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 3522847) (lf 917571))) (node (node (lf 909820593553129612) (lf 1482805) (lf 8389369941) (lf 3309923)) (node (lf 101715094462613) (lf 846779546229620890) (lf 58830516477995) (lf 128652524994576)) (node (lf 204817) (lf 14564335817) (lf 66528305946681) (lf 917539)) (node (lf 15772115115) (lf 114912791199888) (lf 3359023) (lf 1876182))) (node (node (lf 11745239183) (lf 16443220149) (lf 761945) (lf 3375473)) (node (lf 50029859676187) (lf 851282596235411612) (lf 68727060930637) (lf 15369175064)) (node (lf 56628003282983) (lf 129207314784459) (lf 8255135803) (lf 11677958190)) (node (lf 15906218125) (lf 14564368595) (lf 3522871) (lf 15704342629))) (node (node (lf 114910844559497) (lf 1515577) (lf 893029) (lf 3473785)) (node (lf 86322065875085) (lf 696393) (lf 111830139851395719213367346) (lf 10469810204)) (node (lf 1384489) (lf 13758980237) (lf 3162371) (lf 14362820666)) (node (lf 96768768688270) (lf 118761685926038) (lf 3195205) (lf 15704490090)))) (node (node (node (lf 109962438246537) (lf 63225878470707) (lf 120960977617098) (lf 3359067)) (node (lf 30238650327059) (lf 33539064422427) (lf 62129454243913) (lf 86871082516496)) (node (lf 87421510402190) (lf 126458200129735) (lf 8121147495) (lf 10604118046)) (node (lf 10994520702001000833058) (lf 1712209) (lf 3260709) (lf 14362984526))) (node (node (lf 13758603405) (lf 4094107701) (lf 121510733389981) (lf 3424615)) (node (lf 119309428007063) (lf 68723570860085) (lf 13355992207350703931434) (lf 9664692240)) (node (lf 811043) (lf 14564270217) (lf 13872496543863466033208) (lf 102266258800686)) (node (lf 4094009387) (lf 63227623530515) (lf 3506479) (lf 16242098290))) (node (node (lf 113811198713999) (lf 34638441930803) (lf 1859683) (lf 3482023)) (node (lf 50031738707987) (lf 4228309039) (lf 130307430383788) (lf 133051108442136)) (node (lf 56628003266567) (lf 14698537163) (lf 68727329366077) (lf 14362787894)) (node (lf 26941189349391) (lf 14832836821) (lf 3309881) (lf 16242221170))) (node (node (lf 936845489248256140) (lf 66524279119897) (lf 1941733) (lf 3375485)) (node (lf 103914386137229) (lf 1745097) (lf 133605898215603) (lf 10469900316)) (node (lf 7046832169) (lf 14832738445) (lf 3285391) (lf 126456320278586)) (node (lf 62125695688749) (lf 8120901717) (lf 3342661) (lf 16241328242)))) (node (node (node (lf 1400973) (lf 102816619602099) (lf 120410617757850) (lf 3318163)) (node (lf 118209782161559) (lf 94905178124558541550600218) (lf 66528037642281) (lf 102264245534736)) (node (lf 10671538318) (lf 7047028807) (lf 7986798647) (lf 11677319203)) (node (lf 11745468587) (lf 5436465169) (lf 3211559) (lf 126457662455886))) (node (node (lf 1171471) (lf 12416622771) (lf 121510666272924) (lf 3342697)) (node (lf 119309428007049) (lf 68723570745373) (lf 129758144512202) (lf 95667712540696)) (node (lf 1482921) (lf 50033081294923) (lf 8389615723) (lf 119858445107246)) (node (lf 90673421238059478307651596) (lf 133605092925651) (lf 3162419) (lf 15369715802))) (node (node (lf 113811198828687) (lf 93696104730989123407757334) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 12550643867) (lf 1548473) (lf 62129454063665) (lf 10469269532)) (node (lf 100617059377319) (lf 1679437) (lf 14020088513050138345532) (lf 126456051843126)) (node (lf 11142112670088899674126) (lf 14832803989) (lf 3473723) (lf 128658296356966))) (node (node (lf 3422740499) (lf 12416639157) (lf 65427989127207) (lf 3473789)) (node (lf 990878240020267148) (lf 125358554317000) (lf 133605831098546) (lf 10603487262)) (node (lf 12416524455) (lf 44535523139599) (lf 3449251) (lf 12483231802)) (node (lf 11879702701) (lf 8120901657) (lf 3342663) (lf 11879702701))))) (node (node (node (node (lf 4764852231) (lf 11879653521) (lf 1794139) (lf 3408207)) (node (lf 1220629) (lf 12416622745) (lf 127008828350631) (lf 3408255)) (node (lf 1302559) (lf 12027736542807803314182) (lf 68727597867093) (lf 113260301500446)) (node (lf 15637815465) (lf 114912858300615) (lf 3211529) (lf 1876035))) (node (node (lf 1400987) (lf 133053122248883) (lf 6241869853) (lf 3490145)) (node (lf 117659959279767) (lf 103366643826858) (lf 128108407095464) (lf 9664503824)) (node (lf 253969) (lf 14564270279) (lf 66528440295481) (lf 14630469667)) (node (lf 12550791339) (lf 114912858316945) (lf 3244331) (lf 13825441870))) (node (node (lf 43433863536647) (lf 12416622741) (lf 6376087631) (lf 3506539)) (node (lf 972878684850651272) (lf 12685107357) (lf 1941613) (lf 14362542104)) (node (lf 125356406571176) (lf 12175328519691929477186) (lf 8255332411) (lf 11677859886)) (node (lf 12685025453) (lf 5973385299) (lf 3408183) (lf 14630715482))) (node (node (lf 114910844559503) (lf 101167352135830) (lf 1876069) (lf 3408249)) (node (lf 14698373275) (lf 614467) (lf 13577312604388730732592) (lf 113260167282716)) (node (lf 126455515512999) (lf 14027432139) (lf 974911) (lf 12214829110)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3350935) (lf 15704391786)))) (node (node (node (lf 92919001391241) (lf 63225610018867) (lf 104576584825608357357895706) (lf 3162451)) (node (lf 116560313417877) (lf 34638710399027) (lf 127008761233574) (lf 3539327)) (node (lf 2080563215) (lf 127008023109831) (lf 134706416615604) (lf 15369224222)) (node (lf 1400875) (lf 114363102478478) (lf 3178789) (lf 16241279043))) (node (node (lf 1207006483456327693) (lf 3825639475) (lf 8389369933) (lf 3342691)) (node (lf 119307280507029) (lf 102816283967642) (lf 13355992207901063921738) (lf 9664593936)) (node (lf 319523) (lf 15638077641) (lf 66527500640313) (lf 16241279011)) (node (lf 1053944579064430763) (lf 114912791167120) (lf 3408175) (lf 15436791910))) (node (node (lf 13892722831) (lf 16443154581) (lf 761937) (lf 3408241)) (node (lf 50031738724379) (lf 4228341815) (lf 68727060930605) (lf 126454038577176)) (node (lf 56628540153895) (lf 14698520779) (lf 68727732084845) (lf 102266795671606)) (node (lf 8707709976289488486540) (lf 14832804051) (lf 3178809) (lf 15705350250))) (node (node (lf 792713258540826760) (lf 66524279136309) (lf 958565) (lf 3506553)) (node (lf 103914386186389) (lf 696397) (lf 111830139851395719213236274) (lf 15369207836)) (node (lf 3288670247) (lf 14832771277) (lf 3187075) (lf 119859250413626)) (node (lf 96768768655502) (lf 118761685827734) (lf 3227973) (lf 16241279088)))) (node (node (node (lf 109962438312073) (lf 63225610002451) (lf 990912328639266970) (lf 3391835)) (node (lf 30238650327047) (lf 32439015923739) (lf 66527500755017) (lf 9663963152)) (node (lf 87421510402190) (lf 1646665) (lf 8121147447) (lf 133051511095326)) (node (lf 10994736874783114616866) (lf 62127843434573) (lf 3309861) (lf 119860592590926))) (node (node (lf 95118293082253) (lf 7852204085) (lf 121510666338508) (lf 3457383)) (node (lf 101715094446217) (lf 68723570860077) (lf 130307900334283) (lf 85772107743256)) (node (lf 434221) (lf 15638012041) (lf 13872496543862660726840) (lf 11677491246)) (node (lf 4094042157) (lf 12470404363979179180050) (lf 3522863) (lf 1753208))) (node (node (lf 11745353871) (lf 31339772796967) (lf 63229100089443) (lf 3506545)) (node (lf 10671595675) (lf 4228309023) (lf 62129722695761) (lf 10201530392)) (node (lf 56628540137479) (lf 15772278987) (lf 14020088513050675347548) (lf 119858981978166)) (node (lf 26941189316623) (lf 16443449557) (lf 3326265) (lf 983141))) (node (node (lf 936845489248256136) (lf 66524279021593) (lf 2007269) (lf 3391869)) (node (lf 121506572181645) (lf 1745101) (lf 134156727894226) (lf 133051376877596)) (node (lf 7046897705) (lf 15906480269) (lf 3293443) (lf 128655343566906)) (node (lf 62125695688745) (lf 5973385241) (lf 3211591) (lf 16241361010)))) (node (node (node (lf 1663117) (lf 133602945179827) (lf 1810525) (lf 3375457)) (node (lf 118209782210711) (lf 94905178124557991190806554) (lf 108807456308923179341512744) (lf 9664225296)) (node (lf 87421510402190) (lf 5973352521) (lf 66528440393833) (lf 12214255651)) (node (lf 129204361732267) (lf 62127843434513) (lf 3309863) (lf 128656685744206))) (node (node (lf 25840603766799) (lf 12685058227) (lf 121510263619740) (lf 3359083)) (node (lf 828746454143238280) (lf 11658617006051033448476) (lf 129758144512170) (lf 100065759117336)) (node (lf 1876137) (lf 58829979623499) (lf 8389615707) (lf 11677769774)) (node (lf 11879686315) (lf 133605361361107) (lf 3277107) (lf 126458467762266))) (node (node (lf 927837191354318991) (lf 93696104730988573316399126) (lf 133606435250403) (lf 3424627)) (node (lf 14698127515) (lf 1548465) (lf 1657386792527921232) (lf 95667980976156)) (node (lf 127005338443943) (lf 5436448843) (lf 1007735) (lf 128655075131446)) (node (lf 11142112670088899641358) (lf 16443416725) (lf 3522875) (lf 15435956326))) (node (node (lf 5570224147) (lf 101717107974297) (lf 13208400238713586335814) (lf 3506557)) (node (lf 990895282651873428) (lf 1630279) (lf 2007157) (lf 95668115193886)) (node (lf 11342766217) (lf 12322848423588720623686) (lf 3482023) (lf 12483264570)) (node (lf 97318524526737) (lf 119311441764505) (lf 3162443) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfa3fdc3c107d1 0x11fa3fec39b0886 0x12023ffc2e505d6 0xbf2400c12f026a) (w 0xc941c74803865a 0xbfc1f448058726 0x202628a847e900f 0x18c2405c03f03b9)) (q (w 0x19ac2d8480d8d0a 0x20461fe86ce901f 0xff436948138926 0xe9c1c748158fe2) (w 0x204640887e2902f 0x194240cc66b0cd1 0x12f240dc6690cd6 0x117c244481d86ae))) (q (q (w 0x208620082fc903f 0x14c22d6c6850b59 0x15aa411c4930a2a 0x1992412c5850d06) (w 0x19a429a48278d0a 0x206441148298afa 0x20b6342861e9057 0x1992417c6850d05)) (q (w 0x208c23f8831901a 0x1762419c5150926 0x26c08e45d98d0a 0x1f7c1d286aa906b) (w 0x1c541d28694906f 0x20ee2bf86369073 0x20bc332483d890a 0x208c41fc56b105f)))) (q (q (q (w 0x1712421c5151083 0x9642998827904e 0x211e1a98414908b 0xaa2424c181094d) (w 0x2136153884b804e 0x200a427c3c10829 0x214e1c8885186ce 0x1a0c42ac6850c99)) (q (w 0x124c2b584e510af 0x941c848598a2a 0xe9c1d482fc90b7 0x217e1bc82fc90bb) (w 0x76a2c6c5830b19 0x16b4326486182a6 0x1f0c21386f490c7 0x219e346856a90cb))) (q (q (w 0x1eba434c85d0719 0x11043d4486b8a2a 0x21be43587b690db 0x21c63db85170ea9) (w 0x1d72429c8530725 0x1f8a439c5150a2e 0x21ce43987650a3a 0xd541c980210835)) (q (w 0x1104222870a90eb 0x21e60c981dc90ef 0x16f243dc6ff0e06 0x92428845bd8ce2) (w 0x142415a855890fb 0x7dc24e84e090ff 0xc9419683ee9103 0x221642a86309107))))) (q (q (q (q (w 0x1324249848309be 0x9426048878a2a 0x892445c1ed1113 0xd4c379488d847a) (w 0x122a447c6eb0dce 0xa1c0a3489182c6 0x225604d81189127 0x1d5244bc6ff0e76)) (q (w 0x226608c80990136 0x1d3244dc05d0235 0x161433a489d80ae 0x22863148626913f) (w 0x97a305c6550c15 0x18a430648a3852e 0x1722452c5b50c1b 0xb3c38148a78afa))) (q (q (w 0x22ae34286149153 0x22b63b7853f0efd 0x1dba457c6790bb5 0x19d2458c0dd01be) (w 0x15ec2fa48b39156 0xe3245ac59905e2 0x1a242b548b7861e 0x224e14488929173)) (q (w 0x1e5a410c3ff1041 0x15fc2d948bb80b2 0x171634285c4917b 0xa6a413c82704b9) (w 0x160c32c48bf8416 0x145c3a948c189ca 0x195434548c38f4a 0x16ce2b585b3118b)))) (q (q (q (w 0x160c2db48c783be 0x232e0ce81ec9193 0x162a466c6790ced 0x16408d45818b02) (w 0x233e0fe81468b17 0x156a468c7db0e9a 0x15d42df48d38a76 0x1d322bac5950436)) (q (w 0x51a2dfc8d10402 0x17ac17848d18f5a 0x235e3ed814691ab 0x236638085170e31) (w 0x15ee09c857b0b31 0x13e22ccc0570235 0xe4a46dc47108ee 0x46246ec41d07ce))) (q (q (w 0x238608e88df8042 0x22bc2e348e3813e 0x12fa2e3c25f0536 0x1a1430248e588be) (w 0x185a474c61f11cf 0x203c2e446178cf2 0xf7407c808e8b93 0x941c6480f8496)) (q (w 0xb4c39a48eb8722 0xb4438148ed8dfe 0x1822476c8ed05b2 0xd5420a46098cd6) (w 0x23c60b1848c91df 0x1c22479c4930905 0x111438848f5888a 0x23e622b871291ef)))))) (q (q (q (q (q (w 0x23f622288fb8e2e 0x1c3a047c241011d 0x10d407e48ff888a 0x11c423b84f69203) (w 0x16c0d381ec9207 0xb0c10e82a6920b 0x24262bf8652920f 0x242e01484c108c9)) (q (w 0x24360e081cb0981 0x243e23a837109a9 0x244617a82f70761 0x14da489c6850c7d) (w 0xa7248ac4df1036 0xa2a48bc2b90326 0x138248cc13b0282 0x19ac32f491b90c6))) (q (q (w 0x74011806e8cbf 0x247e42a863e923b 0x12c2490c6850cb5 0x46a48fc4df123e) (w 0x248432649238046 0x227e44f865a924b 0x19ea493c6650a6d 0x15f6334855b0afa)) (q (w 0x91611e82450551 0x782334c8cd0ccd 0x19c42b645c98b92 0x4e4000858f1253) (w 0x24b61fe85349257 0x1972497c5010e31 0x2484332465d8cf2 0x24408c493189da)))) (q (q (q (w 0x24d615885589267 0x1c6a49bc3350029 0x15b4000492f925e 0xc9418a456d8ade) (w 0x20a6414867a8adf 0x12c249cc0db0235 0x193a31fc5850c7e 0x1404277493b919a)) (q (w 0xe4c2b7838e927b 0x176c33c85ae8adf 0x1df40c9874a8bb7 0x25062218752927f) (w 0x250e22084430f2d 0xfaa4a2c1290db5 0x160c2ef43eb85fe 0x177e139892c8b07))) (q (q (w 0x118a496c1530909 0x176433a446388e2 0x172a4a4c29b128f 0xa4262457f8afe) (w 0xe4a4a6c0271297 0x94262494f86a6 0x124c29b49518046 0x181642a860492a7)) (q (w 0x215622184450e0d 0x13924aac87706a6 0xf40ee4957874a 0x256e222870092b3) (w 0x248a4aec21509e1 0x39420e4923804e 0x2586095869492bf 0x19c42c749638db6))))) (q (q (q (q (w 0x1bfa4b2c1390c1e 0x4b434a4967888a 0x25ae222871292d3 0x7b2322c6550c89) (w 0x7b20e3c1c1038e 0x15fc31b496d82f6 0x25be0c984b28aff 0xa62320c6790c81)) (q (w 0x218c0ee49718b06 0x25d602c894092e7 0x250c1bd84411175 0x25de22087be9177) (w 0x17ac307c6710c1d 0x17fe33885fe92f3 0xd0e17883430bd6 0x138a4bdc5010f4d))) (q (q (w 0xca40c6497d83e6 0x15944a9497f8656 0x2606264855c92a7 0x138a4c1c3c10839) (w 0x19ac31a49858992 0x246e48d81de930f 0xe3a4c4c30f0725 0x9c08d498b8042)) (q (w 0xf5417e498d83da 0x264602e838e931f 0x13aa4c9c02b03d9 0xbf232dc5850cb6) (w 0x39408d4995879e 0x260c012811a932f 0x266e01484149333 0x46a4cec029071d)))) (q (q (q (w 0x26861c9899f8052 0xe4a4d1c1ab03e1 0x23042db49a580ba 0x161433a855c8b6f) (w 0x449485ea8b0b 0x84c49548c185e2 0x9342884929841a 0xcc16580fa934f)) (q (w 0x26ae025811a9353 0xaaa4d6c223055d 0x22d409c49af858a 0x11862388460916b) (w 0xc424d8c4430e71 0xbdc21e49b3864e 0x18a432b443b8876 0x26d61e083ec887b))) (q (q (w 0x10644dbc3db09ed 0xd4c1c649b9877e 0x15d62ba81389377 0x10624dec20303d9) (w 0x177a4dfc41d06d2 0x88c27e45df8a2e 0x270e24384629383 0x20be2b5882f0a69)) (q (w 0x1a1a4e2c5130a02 0x15ac20589c78c2e 0x272e22084251393 0x1232460c33d1181) (w 0x10624e6c32f064a 0x161430a49cf9336 0x23a422945858816 0x12ba474c39b0702))))))) (q (q (q (q (q (q (w 0x5a4e8c53d0992 0x33420749d38656 0xa9a4eac5490682 0x1e24ebc243049a) (w 0xc3c1f849d9802e 0x14fc212840e93b7 0x25b64b681f093bb 0x180a4c5c0291315)) (q (w 0x41a285790bce 0x180e029811c868b 0x13e221ec43d0c4d 0xe8c26f49df8446) (w 0x36408d49e1892a 0x279604d860293c7 0x14fc3a483c10e79 0x12c08a49e78a76))) (q (q (w 0x92411e84fa822b 0x27ae093869893d3 0x1b7a4f6c39b09bd 0x49409486ff01ae) (w 0x26b60d689ac93df 0x15aa4f8c1250d79 0x19e434349f38d0e 0x27de2b589f58cee)) (q (w 0x14fc21289f98aae 0xbc24fdc4ff0e9a 0xb5c39945f58bea 0x27fe09286fe93fb) (w 0x27404f8a018d7a 0xfb41ff8a009407 0x281404e8a00940b 0x281604f811c9403)))) (q (q (q (w 0x18da500ca0100b2 0x124c404856b118a 0xb5c4fd48c58e8e 0x177c35e809b0dfe) (w 0x155c33b86790cce 0x14742638441084a 0x14fc27f87430e66 0x177e1eb83ed0e9a)) (q (w 0x124c40488310a6d 0xbfc418c7430e8e 0x9cc3a1851d07e2 0x281e02c839293f7) (w 0x1af44fd83e50142 0x115439983f307fe 0x15aa4fdc5df09ee 0x1954345874d0a7e))) (q (q (w 0x1d1c24988090c6e 0x11043a187330a3a 0x282637f873305ae 0x26c35e82731061) (w 0x1d0c399851d1412 0x28261f683e905fe 0x282e326845109bd 0x124c40486310d0a)) (q (w 0x28243a184c70e8e 0x11544fd83e905fe 0x28043a585df09ee 0x24522efc73b0e7a) (w 0x1d1c28a84930736 0x1af4263873304e6 0x245404f89fe922b 0xfcc1ff86bd0e96))))) (q (q (q (q (w 0x24563a183f107d2 0x1a0e341882d08a5 0x20b626f888508fd 0x15724fdc4930736) (w 0x1a3a500c56b13ea 0x15ac14f8a098b06 0xc4c48a873a941b 0x1b7a2efc5df0e72)) (q (w 0x39406f86ff0246 0xc4a2efc5df083a 0x1cec48ac3e906ae 0x177c25b84f707ae) (w 0x17362f485cc896f 0x177e2b5825b0d1e 0x27d42ac45e984e6 0xae414d49f58ad6))) (q (q (w 0x10f621e8452941f 0x71426a4a1189be 0x181c3fe87469427 0x10942ab86770cf2) (w 0x131419d853f098e 0xbfc18787391426 0x13fc3a082f707d2 0x117c27b874d07ae)) (q (w 0x173412f4a13896e 0x1cf4509873a942b 0x284c4cd89b89427 0x12dc22f84f707b6) (w 0xe3c01184c4896f 0x26e618983e89337 0x1ce41cd845307e6 0x19e4310873b1336)))) (q (q (q (w 0x13dc27f85570cee 0x13c34c4a138e9a 0xfa250bc453074a 0x27ec50882ff07e6) (w 0xc541c649fb8926 0x13c4f586fe862b 0x286e1c78a1980b2 0x1d0c3a5851513f5)) (q (w 0x1cec39c839b0882 0x115421287471436 0xdc41b584c71426 0x1094220853f0e8e) (w 0x1d0425b82fd0e9a 0x284e0b3826493f7 0x2876132813d02cd 0xdac4fd84150e79))) (q (q (w 0x1d0425b82fd06e6 0x287e0d6822493f7 0x1442510c48b02c2 0x288e27b84fd0486) (w 0x12dc4fd8a2588be 0xef439d44b78e82 0x286a513c2fd13f7 0x32444b4a2986e2)) (q (w 0x18642b5840d05ae 0xff432a86bd0d16 0xe6c26f8a110ca6 0xecc2638a290e72) (w 0x124c28a8441096e 0x109429f87430e96 0xc4c1f746538e9a 0xff435e809d1453)))))) (q (q (q (q (q (w 0xe6c39d8a1107e6 0x194c3998a1b0e72 0x131c1b8874d084a 0x1d1c3a584930882) (w 0x12dc3a08a270e86 0x194c1b58a268ca7 0x1cea329c4b70e82 0x194c50dc73d0782)) (q (w 0x215c2b54653896e 0x289e071811890af 0xbc431586710bd5 0x15ac086840c8bd7) (w 0x19e434286870c2a 0x2022086c6770cea 0xa0413246778926 0x17be2f782f08cf3))) (q (q (w 0x1cd428f82930ad5 0x6b42ae8557081a 0x1a14346867f0c2a 0x114c313861f0c52) (w 0x22dc39c839b1422 0x101c3a583b30786 0x14fc22f84c50882 0x30a149c74d084a)) (q (w 0x4f4253848907ce 0x185643e8511049e 0x1a1e26f893b0aad 0x592290c5250a42) (w 0x129c0a3848b043e 0x4f422f8a208d1b 0xf9c1348a1e9443 0x224c5108181091e)))) (q (q (q (w 0x185427c868d027a 0xfcc39d83fd0d7a 0xdc426884c50526 0x131c3a082fd06d6) (w 0x1d1c329845f096e 0x187c22942938e96 0x194e18884888c2b 0x27ec149468d8922)) (q (w 0x21242474293896e 0xa4c50d48498912 0xcec2604293896e 0x4a435e44b7831e) (w 0xc561a4831493f7 0x214a50dc0d3081d 0x202417f83e90046 0x15ac344866b0c6a))) (q (q (w 0x14543a086ff05ae 0xb3c0d68734943f 0xfc404d84049443 0x18d440482ff07d2) (w 0x28842b586890cd6 0x13043a58515143e 0xbf41a484bd08aa 0x23b2344c2930e82)) (q (w 0x2742024a1f835a 0x1a62510c3e907e2 0x101422989e5074a 0x287c04f83ed07e6) (w 0x195430f868b0ad6 0x202431886370d0a 0x1a243998a2105fe 0x1454220853f084a))))) (q (q (q (q (w 0x1154260874b0926 0x1d0417e8349097a 0x9c4df46318526 0xd2426086310e7a) (w 0x18c63a082fd0526 0xc042f9c5f305e1 0x11542cb88090c3a 0x14240b984f70272)) (q (w 0x14dc27284ff0a0e 0x19bc31c86571046 0x114c26786270c52 0xe6c24985151422) (w 0x1cf41a684148c6f 0xfcc31b841f084a 0x18c439c89b11372 0x1d0c39f871d0e6e))) (q (q (w 0x1d1c3a082fd06ba 0x115427b46318e96 0x1cea342c4ff0cab 0x114a318c74d0c62) (w 0x1a0c2b546898aa6 0x20264bc82f08d07 0x107230dc6290c35 0x28242b5497981ce)) (q (w 0x1cd42a08a0c93cb 0x10740c780c9054a 0x12f2504c20b0982 0x21043a34a1f922a) (w 0x1d0c28a88c49083 0x1d0c28a8840918b 0x28862668a109083 0x12f2515c2cf0e69)))) (q (q (q (w 0x28be25f8a2d8056 0x287a4f2c9e50535 0x23b446244f389e6 0x19dc3a34a1f8136) (w 0x189c31486390e86 0x287c35e83fd08a6 0x6b4011838f072a 0xfa417f89150982)) (q (w 0x1d2c14989b907da 0x2882313c4f708aa 0x18a624986370736 0x4b44f781150d31) (w 0x20c41398733013e 0x281a31bc7430a2a 0x27fc31b82ff06ae 0x1cdc3a386290e72))) (q (q (w 0x1d0c3a5873f0e3a 0xfcc41086bd084a 0x1d0427b84550c4e 0x14fc212863105ee) (w 0x27f437f46278e76 0x1af404d809d0c53 0x1d1c462883307fa 0x13f417f84550e86)) (q (w 0xf5c27983ed07d2 0xa4c29f862709fe 0x1d3439d874b0c62 0x1826304863489e7) (w 0x211c4dc46278ffa 0xf541ac84148c6b 0x13cc39e873b1372 0x23b450446378c62)))))))) (q (q (q (q (q (q (q (w 0x10743a682a501ca 0xa4c31b83530982 0x1cf43a1874b0a2a 0x18d231bc4fb09e6) (w 0x1cec31b83d707b6 0x13ce31884f30e7a 0x110439e835312bd 0x13ce27989b112ce)) (q (w 0x18c62b589c70819 0xfa231ac2c70551 0x117c5164637861e 0xa4c279863991ca) (w 0x20c60a4848089e7 0xe0a419c0210239 0x11dc28648e585fe 0x143e23b850e8a1b))) (q (q (w 0x144243ec47710f9 0x11cc252451188ee 0x129e23984a6894b 0x134a26ac47509a9) (w 0x22ec43b44d388ea 0x24561ed89a69177 0x127a0cbc131032d 0x150443f449f88d6)) (q (w 0xc1e172830690ff 0x6621a3c2e7068d 0x11ac25041998262 0x86e099821a8943) (w 0x56210cc1330431 0xba41db4159825e 0xee617483b8876f 0x56a0cac1310329)))) (q (q (q (w 0xb94182415b825e 0x116e09a845a860b 0x117222cc13508b1 0x25d44ad4135826a) (w 0x256e02b89a288bb 0x245a4afc44113b9 0x14fc4e549178a82 0xd16173834492eb)) (q (w 0x171a43dc8ed10f5 0xb9c46045c7859e 0x161629f85849183 0x22bbc5770001) (w 0x15c400045798af2 0x62b980008ae3 0x4e22b9c58f0271 0x164c09c458f8b22))) (q (q (w 0x164e2ca81388b23 0x5e209cc5970271 0x16ac0de41798b46 0x8ee2e1823a837b) (w 0xbc216dc5e505b5 0x17c417845958bda 0x165e347856a85e3 0x5e22b5c68b0ad5)) (q (w 0x19ac11d41798cd6 0x168e338862a8477 0x16922cdc6710b35 0x19cc2b845a58ce2) (w 0x163e339858e8ae3 0x17e22cac6730b29 0x198c2c845ab8cc6 0x170e33185ee8b23))))) (q (q (q (q (w 0x22c4c64b0b11 0x192c2c940018c96 0xbc632582f08b27 0x15da2f2c61d0bf5) (w 0x18742f945778c3a 0x16862f385a08bdb 0x16ea2d4c5e70b51 0x179c2e045bb8bce)) (q (w 0x175e2f385d68b83 0x116a2bcc5e70af1 0xbac22c445b85d6 0x4d6175813488b3) (w 0x116222dc46908b5 0x11a409a445988d2 0x11962388464826b 0x245a234c4771229))) (q (q (w 0x110c47445e785a2 0x17c6013890a8bdf 0x283a2f9c6170c0d 0xc7c45a45f9819e) (w 0x125c24c88b4863f 0x181e42b84e28bf7 0x26da30ec2950965 0xf4427e462b879e)) (q (w 0x32408d464b89f2 0x15aa335c03d0cc7 0x1d1c4e886718c8a 0x22cc20746738e8a) (w 0xae421580cf0aba 0x1a3e00c80fc8d17 0x2752474c0d70236 0xecc32a490b8856)))) (q (q (q (w 0x245616382a68cab 0x3f4080824b0119 0xd0445b87388497 0xecc27d49178676) (w 0x1d1c2648a00934f 0x132430349b18e8a 0x18ce46686328c0f 0x156a4dbc4c70aad)) (q (w 0x131c51749c78cea 0x13241a085849397 0x137c302837e8b0b 0x277626384bc93ab) (w 0x13144f7c1c509a9 0x118c4ffc4bd13fb 0x28061f48637070e 0x126c24e81b71169))) (q (q (w 0x137c271855910fe 0x14d2503c64d0cea 0xd4c20d457d8afa 0x212422b87429413) (w 0xe1c3a284650ce6 0x1d0420a88470676 0x1d2429d874b0a26 0x287e26489f4941f)) (q (w 0x22d2510c0290725 0x137a516c4cf099a 0x132426f4a3190ae 0x27fe1a989fe9467) (w 0x28d6066842b0819 0x184c18382ed0771 0x1c04185790bfa 0x184e3fe840b081e)))))) (q (q (q (q (q (w 0xee251bc741028d 0xd044e448099012 0x28e600383069393 0x28ee1cd83810ffa) (w 0x124451ec1490915 0x29061cd8682947f 0x20bc2988177093d 0x290e04d83ec893f)) (q (w 0xe04521810b0dfd 0x185c30683b3081e 0xd044f988671392 0x12f419d840a948b) (w 0x291e279845f0766 0x1c2fe80830af1 0x1ff4205840f1493 0x126c1a085ef1476))) (q (q (w 0x131c1498a110e8a 0x28ee1cd871d0e6e 0x1d24289850113f1 0x14ca149c4c70526) (w 0x292e24e84e502e6 0x13b4299849308b1 0x292c09c8231046a 0x133c26685ed0c5a)) (q (w 0xfe41fa855711a6 0x197c40c88cd1212 0x22e44f9856b1482 0x29361cd85130a02) (w 0x1ec040826f04b5 0x5bc0ac88c10272 0x231424084cf0606 0x124c09a84df09ca)))) (q (q (q (w 0x17b43a1859d0c5a 0xcf4523840d0b2a 0x185c48483f907ea 0x29044ba85cd130e) (w 0x165c45c89f30ad6 0x13cc1d982930736 0x14fc3a38a4d0e92 0x1cfc39b871d084a)) (q (w 0x13242ab407b8e8a 0x10942808a4d04b7 0x1d3428989f3119a 0x1cfc39b871d0e96) (w 0x291e1e283e88527 0x1032527c45509d9 0x1d1a528c0c90766 0xc3424442938526))) (q (q (w 0x1244249874308be 0x2914484874509be 0x14ca529c39b0ad6 0x56409c850904de) (w 0xc0c24084e502de 0x1cfc3a188c50926 0x22e440c89870e3a 0x16743a3856b1212)) (q (w 0x16542f6845508be 0x131c26784cd145e 0x29143a2807b14a6 0x1d1c1cd87370e7e) (w 0x132431c874480f7 0x14542908743098e 0x1d1c1cd874d00f6 0x1cec1fa83f907e6))))) (q (q (q (q (w 0xff435e82930e92 0x28e41bf407b8e96 0x1ff452485218702 0xd042f7840b081e) (w 0xc34248881f0e8a 0x131c51d8a11062e 0x1d0c1cd871d0e6e 0xd0430985ee8b3b)) (q (w 0x22ac2ce86390e8a 0x1cec30f874311ce 0xe6c52084530a2a 0x1d243a5871d0e6e) (w 0x1ee3a3807b0526 0x12f2149c5070aad 0x10943a6459d88be 0x2741f7407b80f6))) (q (q (w 0x184e186848c8bdf 0x18ec45c8819093d 0x9420d449f8b2a 0x6dc2ac463b8236) (w 0x4e42678a3989c6 0x18b422c84ed045e 0x292c298849b0bda 0x206432f8501138a)) (q (w 0x24244f988cd1172 0x154c2984a3b8ad6 0x8d40db82be948b 0x14044e28559140e) (w 0x13ac04283b6940f 0xb240a34a4989da 0x115c1a3837e94a7 0x183c2278a4908f6)))) (q (q (q (w 0x125c2e188d50c02 0x1cdc39f85010a62 0x183445c88190cbe 0x11ee216842f10ce) (w 0x107c307c3c1139d 0xe6c23d849e9493 0x10bc39b873f0732 0x138a23dc501085a)) (q (w 0x170c26485e1140e 0x1d1c411849b1476 0x1d24280853108f6 0x10c4217842d1492) (w 0x1d2c38e87370e7e 0x209439d807b0e7a 0x27cc46688b91032 0x11ee3a6856b1212))) (q (q (w 0x11ec289860f0e91 0x1cf439d841f0e96 0xbfc1f7447b80f6 0x11ee226847a893f) (w 0x10fa31ec57b0c79 0x1d1a503c98301be 0x13ca51dc47b1482 0x28963a08a2505ea)) (q (w 0x132426f851f0aad 0x24244668a250e8a 0xe6c22986250c42 0x14543a1847b0e8e) (w 0x28ec28987490782 0x1ec39e873b0e96 0xbd45034a3b8e9a 0xf04279835905e6))))))) (q (q (q (q (q (q (w 0x12a4526874c940f 0x1d2c38e87370e7e 0x29263a4874708f6 0x1d3412dc50104b5) (w 0x1d2c3a48a490e8a 0x1d1c23d89f3119a 0x292606f898288f7 0x1ff4091833b0dbe)) (q (w 0xfa452182ff0dfe 0x219c306847b0782 0x1cf439d83f30e8e 0x28ec1fe86bd00f6) (w 0x2744da447b8e96 0x145c28987330e92 0x1cec1fe86bd08f6 0x1ec39e8a3b07e6))) (q (q (w 0xd6420d407b8e96 0x13fc27c447b81ce 0x123c194848a9477 0x295609d8164949b) (w 0x295e288887d1439 0x1d32126c24d0a21 0x296603d87490a76 0xabc155823f044d)) (q (w 0x1cec3078a5894b7 0x14f450387448c1f 0x1ec3078a590e9a 0x14fc3a6460f8e76) (w 0x1ee03d860f0e7a 0x6b4307c0dd0555 0x124417f848894b3 0x13ec06488be94bb)))) (q (q (q (w 0x68c1554a5f8832 0x133426f4a61858a 0x291a1cbc39714c7 0x2092532c2f5061a) (w 0x88c1324a678a8e 0x28ee22a8a3a94d3 0xbf2535c42f0be9 0x27ba536c4350866)) (q (w 0x27be25e84c506e6 0x1af4025812d0d31 0x225e37f88970236 0x18ea302c60509c5) (w 0xf4c125463b81b6 0x29be0b2848a8497 0x9ac134823d0451 0xfbc01e88e484d7))) (q (q (w 0x2142538c11f11cb 0xdbc4014a73879a 0x197c275480387aa 0x12442444a759172) (w 0x277619d89dc94ef 0x284253cc00f0189 0x105253dc39b0992 0x116a53ec37306d6)) (q (w 0xdbc17e4a7f8bd6 0x2a0e1cd8a329503 0x1ba542c5eb0269 0xf0c27b4a87806e) (w 0x2a2e1118a129513 0x4d4546c5a30ae5 0x2a46029811a951f 0x1cec549c30f0911))))) (q (q (q (q (w 0x2a5e1e68846952b 0x211a54cc04f0725 0x15e254dc3db07a2 0x17f42788733042e) (w 0xfbc18283b3013a 0xbfc18d800b07d2 0x1c7439b847f0902 0x216c45b431b8e76)) (q (w 0x106a54ec30f10b7 0x4ac34c4a9f94da 0xd5c4cd4aa18dbe 0x187c22a865a9337) (w 0x283c22988490766 0x22dc1ca832d1006 0x1d041f98841061e 0x14ec289807b0e72))) (q (q (w 0x196e3a587490a02 0x1ce2507c3d5152d 0x1a0a54bc07b153a 0x13c48846838a26) (w 0x1a0a551c30f148e 0x1ce43a58aa307e6 0x151454b839500f6 0x2622551c73d0e92)) (q (w 0x1ec39c8aa306ae 0x1ec4cd87389547 0x131c40e4aa588c6 0x1934552839509be) (w 0x1d0c2318493104a 0x1d2c28987471546 0x1cf42a2807b0e72 0x295426a481d8e92)))) (q (q (q (w 0xdbc1d884c1139a 0x21d40278023013a 0x1a0c1f783fd0d7a 0xc3c3a587490cb6) (w 0xd4c45b83951312 0x14ec03d8739103a 0x266a32dc7490e9a 0x13140e28683921e)) (q (w 0xd4c32d8463097a 0x196e03d8739103a 0x20761a9898b0835 0x22da32dc65b0e75) (w 0x1404469487586aa 0x2a8e197884894ab 0x1d041878a93153a 0x119403d87390e76))) (q (q (w 0x17dc1824aa58cb6 0x140c24085950016 0x210424983a30742 0x1cdc39f8747118a) (w 0x22e44c3874300f6 0x124c18d45038a26 0xe3218dc07b0e8e 0x140c22948c586aa)) (q (w 0x140e28988250c3e 0x1d0a553c5950bed 0x22e432f89870636 0xff435e83f30a26) (w 0x2a943a184570a06 0x1d2c32d87450a86 0x53c240431b8e92 0xcec1c7414f8932)))))) (q (q (q (q (q (w 0x13cc1d98975009e 0x13ca24cc8eb0612 0x195420544f38612 0x263a281c53d13a2) (w 0xe5448b465b86d2 0x2a8c54b49179422 0xc3c3a0845f103e 0x140a54bc07b0e72)) (q (w 0x155c27f851f122e 0x18844558913119a 0x140e264853f0c3e 0x114c1ca8a170721) (w 0x23aa281c30f0a06 0x209430f8453072a 0x14fc54b87450a06 0xc6c3a5874d0e8e))) (q (q (w 0x140e03d8739061e 0x231448bc39508a5 0x1ccc28b88250c3e 0x276c3a2853d1406) (w 0x140c39e83c1144a 0x1d343a5831b061e 0x140e39d807b0e72 0x13840db817303f5)) (q (w 0x16ec3a289b10992 0xe8c34c85f50932 0x14dc1ca83a50742 0x187c326866508a6) (w 0x14fc42088250a0e 0x1ec39c87370e7e 0x1d1c3a184930a2a 0xf0450388468b77)))) (q (q (q (w 0x13dc27f8840918b 0x23143a284610a7a 0x1ce42dd873d0782 0xc6c3a5874d00f6) (w 0xe3a281c73b0a06 0x13cc1f445bb86ae 0x1d0442e849889e7 0x1a6409388968933)) (q (w 0xef420680c90932 0x219c30d84f30766 0x1cec462873d0a7e 0xfcc18d807b0e72) (w 0x17ba24cc74d0a06 0x145c3a18733061e 0x14a426f44f38a2a 0x43441285570c9a))) (q (q (w 0x279c54b87450992 0x18dc1d984f30e8e 0x1fec39e8a9d072a 0xc3c1f7809b0dfe) (w 0x1af41f9807b0e72 0x4363a6873b07fa 0xff435e84f30931 0x1ec39c83f30e76)) (q (w 0x282a24cc5030e96 0x1d1429e84c9104a 0x1af4279874d0932 0x1ce41f9873b07fa) (w 0x4343a1849300f6 0x1d2c3a3831b0a06 0xc6e1a48816821b 0x89218ac2f30629))))) (q (q (q (q (w 0xda44ca4349847e 0x24244f083428933 0x146422b856b0ce6 0x14ec03d87370e7e) (w 0xd0e3a287470992 0xd4c279c0df0835 0x17be1e683c48a07 0x19ce24483331091)) (q (w 0x1d2a40bc37105f9 0x124454a48418a26 0x225e412864d09be 0x231609389390dfd) (w 0x225a1a1c3430e85 0x1d1423284c91082 0x113c20f87470a06 0x109439e84310dbe))) (q (q (w 0x14ec03d8739021a 0x140c1a1874d0e92 0x10b420f807b0e72 0x1b7c212873d085e) (w 0x1d24086874d0862 0x28641aa838e8687 0x4343a684250e7a 0x23ba281c07b0e72)) (q (w 0xe9c1d482fd077e 0x1ce41a187410d32 0x1d34212873d00f6 0x2314281810d083e) (w 0x1cf421886df1432 0x1ce4086874d084a 0xb2407d407b80f6 0xd0e18487fa821b)))) (q (q (q (w 0x86a281c30907d1 0x160c14e48418b7a 0x225e21e84e4853b 0x13b41da82550431) (w 0x18bc2de845909d6 0x866516857b0ae6 0x159c280882911a5 0xed626d845284ab)) (q (w 0x16f628485071459 0xae424e849b0431 0x14c441182bd0576 0x234c12d85570a6a) (w 0x24842b385630a02 0x206431088cd0c3e 0x9dc29b42198c46 0x2122414c567093a))) (q (q (w 0x50426a48c588be 0x35c08d48d38a22 0xd5446e811e91df 0x11043ab875501ca) (w 0x130222ec45d1282 0x69c15548dd8356 0x265602588ee9283 0x131c26484c10ebd)) (q (w 0x279e11a81389363 0x1a6c09688990d7d 0xaba501c04b0042 0x26f43994a078352) (w 0x21c2505c74f05a2 0x4a435f88250136 0x26c42ae4a178cea 0x1d8450b87670572))))))))) (q (q (q (q (q (q (q (q (w 0x1b84014845d084e 0x3943ab854d01ae 0x38c0138a0b0e9e 0x117c262445d9406) (w 0x47422e869a9363 0x1274516445d9406 0x4ac3704a0b8936 0x260222ec45d01ae)) (q (w 0x117408d49818a7a 0x153450d445d9406 0x285e28c8a669407 0x2866155823f055d) (w 0x1c0250dc75b028d 0x289635f845d024a 0x13da533c45514ed 0x1c0253bc3d7079a))) (q (q (w 0x29da54ac45d024e 0x16c1c94a7788be 0x25b40b481f0952f 0x2aa609286be954b) (w 0x274a555c45d0e01 0x274e0388075030a 0x2ab616582c91435 0x1e40c5833713b1)) (q (w 0x188c2a7882a955f 0x124c2b084531422 0x167422f89fc9057 0x2ac6294855693fb) (w 0x15f62b385630af9 0x7a232ac65513a1 0xa2450d4ab382be 0x841c94ab5850e)))) (q (q (q (w 0x2ade42a88f5061e 0x252255cc12b0db5 0x252627d855d0416 0x28062608a01098e) (w 0x259c0a481f303d5 0x24242f38485130a 0x19f447e85d9101a 0x11844c0862b0cea)) (q (w 0x1c0c15c8a0112d6 0xbfc1c480e7004e 0xfa438d86db11ee 0xf6c53680c9156e) (w 0x105420e841f07aa 0xe542b085650ad2 0x21dc17e83bb0e2a 0xd5447f88f510aa))) (q (q (w 0xe9c1d4887710aa 0x251c4c0438990aa 0xe3a20ac2b90bce 0xe2442a8485809e) (w 0x179e41389528713 0x21dc42a83550711 0x200c01084168713 0x209e1aa838d0726)) (q (w 0x215447a88ff07d2 0x29b455c48f790ee 0x23d442a88f70612 0xe2434a88ff10ee) (w 0x105c06f8ab891ef 0xe2434a887711ee 0x23de42a887706aa 0x137a4a9c21509d9))))) (q (q (q (q (w 0x24bc24984eb124a 0xe942b085650e32 0x1c6c26483890d2a 0x1c5c47e871512d6) (w 0xecc47a88770782 0xdc44cd48f791ee 0x23d447f830905fa 0x23f64aa8855097a)) (q (w 0x71447e890f1375 0xeec23184bd098a 0x21dc42a88f50782 0x200c1f448fd92aa) (w 0x25224b5c8471376 0x1c0c23184c70572 0x9c07384c50982 0x15a41b782fd1536))) (q (q (w 0x1074064841f0ac2 0xc2453686db12aa 0x215442388f512d6 0x10744c588ff10ee) (w 0x1c6c47b895511fa 0xc2623c887710aa 0x12022b0c4c709c5 0x19342b04847910a)) (q (w 0x77c23285ad0982 0x158638a8a9303f2 0x221642a835510ed 0xeec1b98a6d087d) (w 0x11944b584c10836 0x22dc47f89cd091e 0x8c43b8ab71306 0x23d418788850726)))) (q (q (q (w 0x10fe42a83090e22 0xdbc17e832f0ac1 0xf445b83950836 0x15a44c1830f0726) (w 0x2adc1c4869511fe 0x16c4b3802310ee 0x23d418788850726 0x52442a83090e22)) (q (w 0x209c31b4389887e 0xc3c1c483bb087f 0x23d447f83090e22 0x10fa184c87710aa) (w 0x11141844389861e 0x10fe2db81de8613 0x11164c2819312e5 0x250a2b0c0570611))) (q (q (w 0x46c2dbc30901ca 0xaba413c3090ac2 0xf3c540485584c6 0xc2243bc41d0836) (w 0x892442c561132e 0x23d627e84f70486 0xfba47bc0271549 0xc2247ec39114e6)) (q (w 0x156247fc561023a 0xc3c55244cb8996 0x46c0148027134a 0x221443688ff013e) (w 0x15861848561104e 0xfc41f683270625 0x13dc12184fc904f 0x89427e48858782)))))) (q (q (q (q (q (w 0x296a442c3c1110a 0x58c13448ff834e 0xc3c0158aa49293 0x26824aac391071e) (w 0xc3c184896780b2 0x5924a1c86d1286 0x25ae244848f0302 0xc2404f88bb0239)) (q (w 0x64c0ed497390da 0x2696170806e9343 0x1f1c13983fd0bcd 0x1b242b285690f86) (w 0x22ec08e80910136 0x25dc4b9875702a6 0x1584184873d1286 0x12d22b0c44110da))) (q (q (w 0xdcc26a456588aa 0x176e2ed82988bcf 0x158618489970ac1 0x16de2db81190611) (w 0x1b14025812d0d41 0xc243ca85b70136 0xc3c24745b78886 0xc2402c85b690db)) (q (w 0xe3c19288768613 0xc242b045b78726 0x158618682fc8613 0x99a45dc30f12d5) (w 0x59c09e817d0452 0x7e434e426b84d6 0xb9455383049287 0x25de1b783b092e7)))) (q (q (q (w 0x76a500c65d09dd 0x85412c4a739192 0x11cc54987ca9503 0x23f44ed4a9b88e2) (w 0x214a47ec30f1312 0x12321f0c3cd07c2 0xca41f74aa7861e 0x54c22c43298666)) (q (w 0x2ae62aa8298956f 0xd3420d83730985 0x2aee0e584d48987 0x127a2edc5db03c1) (w 0x1404299449f87e6 0x2afe18683ee957b 0x106a560c3290949 0x63c4ac4ac3883e))) (q (q (w 0x19a6334855892b3 0xa62562c14903b5 0x2b1e167820d056a 0x13b2564c23f0451) (w 0xdac2624acb88ae 0x12434a4acd897e 0xfc3504acf8086 0x1392567cacf0e0e)) (q (w 0xb543804ad1873e 0xe403c4ad385b2 0x2b5e08d870895ab 0x1dac38380cb0dcd) (w 0x2b6e1cd838095b3 0xaaa152c2a51295 0x2aee56684bf1576 0x2aea4b8c9710b2d))))) (q (q (q (q (w 0x18143fe42a5854a 0x131425f833b098e 0x1f540a346058736 0x233e10088ce95bb) (w 0x1c0256fc773028d 0xb5451548a99152 0x2b8601081ec9457 0x2b8e16b82d30e9d)) (q (w 0x18a2572c12b0d39 0x38c4a0462995a6 0x68407182aa95a7 0x2b82569cad3146e) (w 0x28ac56f8599033a 0x117416a82cf15a6 0x2b4e57188a89457 0x66c573cae10555))) (q (q (w 0x2bae387814715d3 0x2bac16b8ae91569 0xb74515862915a6 0xa0c143828905c2) (w 0x104c1e783c49457 0x2bb6387814695d3 0x23ec49789310a65 0x158c10582230e2e)) (q (w 0x14ca498c7190ace 0x19a62b385630cd2 0x13fc49784f90e2d 0x24c415382b10cd2) (w 0x124c389871b0992 0x192c43e46698e32 0x227c52a487d89f2 0x7a2577c4ed1263)))) (q (q (q (w 0x15c08e4af182d2 0x2bd6526831095e7 0x130257bc45f0915 0x5f40f44af98052) (w 0x2645794afb8306 0x2bfe1e783c295fb 0x71e0cd81c70555 0x2c061ce83a50f41)) (q (w 0x2c0e21284270df5 0x1b8a4fdc9fb0dbd 0x1ada582c6c10252 0x1b22583c6f907fa) (w 0x286a584c7c707fa 0x1b8a585cadf059e 0x18bc22d4b0d884e 0xd041bf4b0f8af6))) (q (q (w 0x2c46071811a86ff 0x89c1544b1380ae 0xb543ab4b15848a 0x10c43e44b178e7a) (w 0x1e8a581cb030dd6 0x14043584b1992f6 0x14043e24b1b8d6a 0x46c01182aa963b)) (q (w 0xb5439d4b1f81c6 0x944c14b218eaa 0xb540258aa09647 0x18a4163845d0236) (w 0x18a40718629163e 0x2c9609586909543 0x2582593c20312c1 0x2a840d381ed009a))))))) (q (q (q (q (q (q (w 0x2a8436d8b270db6 0xb5c09186e092c3 0x15c550496192c2 0x2582594cb11164f) (w 0x2c444b04b27964e 0x3642cc4961964e 0x2a8435f82d70d72 0xb1c1714b2792c2)) (q (w 0x2bb416b8a1a9657 0xb8c0f2860e965b 0x28ac4b08aa1058e 0x3744b041e5964e) (w 0x2cb411088ff165f 0xb1c17181fd0402 0x25845938aa11456 0x23fc59782a891ff))) (q (q (w 0x7944f18961058e 0x6a426241e592c2 0x258627f89a691ff 0x7924d3c4c90e25) (w 0x2841f649e3824a 0x2a841018968964f 0x2cb659489e303ca 0x2cbe0d3804d03d9)) (q (w 0x278c0f28aa112d2 0x27420f2cb2d1652 0xcbc1d549698c82 0x5045754aa186e2) (w 0x2ca60e581c90276 0x5cc11a8365063d 0x15642ab84df036e 0xd64279431f89c2)))) (q (q (q (w 0xeb417983ae89e7 0x2bec01181ee875b 0x13820c1c18302fa 0x4406043af8926) (w 0x27cc32084b095f7 0x2cc609686b8965b 0x1c2a599c9450d71 0xd042074b358682)) (q (w 0x2ce60708418966f 0x129a518c4c91461 0x64c2584b3b8666 0x2cfe212870a967b) (w 0xcce1998327103d 0x1b6a5a0c1610449 0x1a2c0e681cb0206 0x1c6c29f84c709aa))) (q (q (w 0x1a2e18787088207 0xc3451183590785 0x2d0e22f870f05ea 0x1c0c594822314dd) (w 0x12fc57684a70206 0x2b3417e864b0c56 0x1352081c45f0e1e 0x142c1ef81030276)) (q (w 0xa418883bd09ee 0xbf41ac870b088e 0xac25f8acd1686 0x1c1c22f870f0676) (w 0xbdc4fe41038d16 0x87c43e826687bf 0x142e09e84a714de 0x584245818904d1))))) (q (q (q (q (w 0x144457684f9044a 0xf7c51183e70a16 0x1c3c0d581ad0622 0x13142ce81c50d16) (w 0x15aa081c45f0206 0xc3438443df8a82 0xbcc4fe41038206 0x123c0c0802b094e)) (q (w 0x142e081881f08be 0x5040b18b290449 0x2b3c0fc891a8d17 0x25441ab80730d2a) (w 0x52440f849111da 0x131c2628103091e 0x1bfc22f850b097e 0x1cc111896a80e7))) (q (q (w 0xcdc28884f90d16 0x60425382f5065e 0x1c54081881f091e 0x13540e681c90282) (w 0x117c28584bf159a 0x40e1a9838e80e7 0x142e38185410e35 0x150c22b883d0ad5)) (q (w 0x20f651580c28d17 0x2b4a48dc32f094d 0x2ca6167828d08ba 0x2bca5a1c3fd0d8d) (w 0x2d0c3db4b45813e 0x2d261a087ec968f 0x15625a5c64d09bd 0x18cc240489f913e)))) (q (q (q (w 0x2d3601181e88c67 0x1c625a7c22904c9 0x2d4e35c8b5187fa 0xb4c5a98b45168d) (w 0xff43a54b459652 0x2d161688b450d7a 0x1ccc470c09911c1 0x2d5457e845c96ab)) (q (w 0x117616882cf168a 0xb8a57ec3310029 0x2bb44678b558596 0x20f41e98241011e) (w 0xfb4133826902ba 0x23b43878709013a 0x2d14515845d1152 0x117614683f305a6))) (q (q (w 0x2bb2454c20516a9 0x25525a2c2cb0592 0x6ac445495580b6 0x2d365a681ee9117) (w 0x7741c084b70e25 0x1c1c567839d10f6 0x23b418486ff0d2a 0x2d560398716896f)) (q (w 0x2d5e0c3818103dd 0x11c4230815f028d 0x16f4138853696b3 0x156c2ae83a309ae) (w 0x286a5adc51708a6 0x13025aec205040e 0x2240634b5f86e2 0x2d8e024875296c3)))))) (q (q (q (q (q (w 0xf661ec80890809 0x2ad24f1c9e315c5 0x11245014ab58506 0x2b1e2a08ac69407) (w 0x28d22f8c4710be1 0x14fc2fc44498892 0x242e223890a8bf3 0x2cf20a7c517029d)) (q (w 0x240c5114a358a96 0x202617488089447 0x272212dc54304b5 0x110c53d49c98a92) (w 0x28b62368a2c94f7 0x16f2505c46b1415 0x11ac2fd45bd88da 0x112629f84488bf7))) (q (q (w 0x271256dc44315b5 0x110c52049c58a76 0x272622389c89483 0x1a2a518c53d1461) (w 0x48c37d468b8a32 0x192c28884f895c7 0x11fe249847e8c97 0x207a59ec41f0831)) (q (w 0x6ec45a4b658622 0x2d9e22b84808377 0x51a005c00b02b1 0x26320acc28104fa) (w 0xcdc03b498d80ae 0xa0413e8a3696d3 0x2dae0138ae0946f 0x2db62458a4d094d)))) (q (q (q (w 0x23c624882ff11e1 0x9e25b7c4c90e35 0x73a5b8c58f0ba2 0x2d1401b8713033e) (w 0x4a438d86db0992 0x137c263812d0d2a 0x124c33689090736 0x58c38887150e32)) (q (w 0x9f45768a2b0d72 0xb4c5948b4d02ba 0x13240cf871296e7 0x1a5402a871b03da) (w 0x137c1698715025a 0x28ac35c866d1212 0x1c1c0ae827d15da 0x1c54249853716e6))) (q (q (w 0x2ca45a681630e22 0xb4c2b3871908ba 0x7b40e1807496eb 0xe54096869500aa) (w 0x2bb45b9870716ea 0x574515827d0d72 0x124c2b3845d0a6e 0x58c38887150e32)) (q (w 0x2dce1698b29169a 0x141c09a83190bd5 0x15f412a84531302 0x1b6c218855d099a) (w 0xb8c1588b450e36 0x2284240848316e6 0x199c337880d119a 0x159c2b185370cca))))) (q (q (q (q (w 0x5740a4845d0ad2 0x1c64249870d0e0a 0x2d340b187110e2a 0xe3a12ac2d31652) (w 0x1544de857d8056 0xe6c1d287070d2a 0x8dc54645eb872a 0x13942ad813502e6)) (q (w 0x203448488cd0902 0x188410c84c9099e 0x114c508861f0c4a 0x1c6c36d84310bd6) (w 0x9b417182b1168a 0x1c64388849304aa 0x1c1437e870d0e2a 0xb4c2b485670ac6))) (q (q (w 0x58c0ae814908ba 0x1fe210ccb29169a 0x23ba12ac7e50926 0x263410c45eb80ae) (w 0x2a360948b248433 0x16ea592c4f508c5 0xe9439c869900a6 0x15a422983950736)) (q (w 0x1d1c14688ed08ba 0x20725b9c2d10432 0x137c39e8739072a 0x107c2a9842513da) (w 0xb4410c874716e6 0x1b7c31d873c903b 0x18ee20f8431084a 0x157419d82910965)))) (q (q (q (w 0xe5402c863b071e 0x132454184df0e72 0x23b42b1881d0e8a 0xb4410c8747051a) (w 0x158c31d8556903b 0x1d1431d8b7296eb 0x228440e8b750992 0x19bc48988cd1212)) (q (w 0x14dc33286670cda 0x23b422e85670926 0x8643a58747051a 0x984171481d85a2) (w 0x117c158848b09f2 0x14042de87490aba 0x124424e849b09fe 0x233440c85370a6a))) (q (q (w 0x158c5b986210c46 0x1c743a3845d0ace 0x20743a1874b0e6e 0x86414688ed0c76) (w 0x2c3a5b9c2d11652 0x244c40c84b11052 0x2dd62b1861f0c46 0xdc39c805300e9)) (q (w 0x114c34c83950736 0x28dc35e8b75025a 0xa4415b82e31456 0x96c4c0887f0562) (w 0x1c74594845d0ad2 0x1d1c264874b0e7e 0xa3410c88ed05a2 0x1a644c58a908523)))))))) (q (q (q (q (q (q (q (w 0xe541cd83a50e72 0x19fc45084530d33 0x1d1c22e85690522 0x86414688ed0c76) (w 0x23844fd429185a2 0x23b45b987450522 0x864168881d051a 0xb4410c874d1652)) (q (w 0x7ec09682788523 0x8dc2c785b90ba2 0x133c272853102e6 0x1c7416785671422) (w 0x1894484874b0e7e 0x1a6422986231032 0x15a43a6863b0e8e 0xb4414688ed0522))) (q (q (w 0xb8a167c45d0432 0x14ac2ad858f8562 0x114c31088cd059e 0x9b43a6863b0d32) (w 0x23b43a3874b0522 0xa342b485630432 0x1d2210cc45d05a2 0x168c22c84ed0c72)) (q (w 0x1d1414782350ae6 0x158c4c284cf0ab6 0xb4439f871d0ace 0x7cc27184c708f2) (w 0xb443a6428f8432 0x14ac49088cd051e 0x187c3128909093a 0x11742b484530c42)))) (q (q (q (w 0x14d42de874c851f 0x159c24e849b051e 0x206416887370e3a 0x189448484e30c46) (w 0x7cc22e856908a6 0x18f4250428f8432 0xb44147874a8523 0xa3c31d874c851f)) (q (w 0xb4414688ed0d32 0x1392147c2d10e8e 0x23b410c81f30d32 0x10f414782d1051a) (w 0x1d343a3863b0d32 0xa34476845d0ad2 0x15a444b428f85a2 0x18ec10c81f308ba))) (q (q (w 0x124c14688ed0e9a 0x1d1c14787430e96 0x23b43a3869905a2 0x267a147c2d1051a) (w 0x1a5435082cf80ba 0xb4c14782190406 0x80c34a86a11322 0x86416983a50736)) (q (w 0x472168c395051e 0x109438d405180a2 0xb4c22e856908a6 0x1a5404e8b30887b) (w 0xb4c10c828f0406 0x124c38c445d9652 0x208406f84c28943 0x1ae438586db107a))))) (q (q (q (q (w 0x4b421e88fb0256 0x195c40688a10902 0x118c25084e50c9a 0x87c120814903c6) (w 0x252413382690e22 0x1c3c16881f30ace 0x2bb413e82030d2a 0x864147820103fa)) (q (w 0x1c2422e8b2905a6 0x2b3426a42d185a6 0x124c3fa443d897e 0x1f640a3445d8fc2) (w 0x130e57a848e8943 0xa3a2b7c3570add 0x188e16885d195e6 0x18ee2ad85bd0ab9))) (q (q (w 0x264351812d0d8d 0xb445948623013e 0x86610c828f0406 0xa3e3da85010f71) (w 0x1eca168c3410969 0x86459485d1013e 0x86616982190e2a 0x51a169c337002d)) (q (w 0x241a2e8c2c50586 0x99a311c2c31096 0x88c43e463d813a 0x192c0b084608caf) (w 0x1c761118a690d33 0x132422b86330ab1 0x29a2319c5670ac6 0x56239cca8b02f6)))) (q (q (q (w 0x14043ed473f88e2 0x51c3a1c7d90faa 0x1d1e23881468e8b 0x1e8a3a5c21d028d) (w 0x1fba1cfc6b1073e 0x13823a6c7f30a02 0x115c24984ed124a 0xafa40ec5670ac6)) (q (w 0x1d5a2f0c5910bc2 0x1d9241ec70b05ae 0x24bc38b484b8a02 0x23b62498532912f) (w 0x13da492c1a915cd 0x38420d49498782 0x27ee0f28ad29323 0x5d40fc859105b5))) (q (q (w 0x8641d284df09c6 0x2bb43a5862285b7 0xb8c2c8c207040a 0xaf416d8a118d2a) (w 0x23344c082b10576 0x94c31286211212 0x1c3c10c870313f6 0x1324515870d0dfa)) (q (w 0x1646387859085b7 0x3c384809d0189 0xb8c16282c315da 0x15a4229859107e6) (w 0x189651582190e06 0xb0c03b800f15d9 0x1644171804f058a 0x18941ca839b0e0e)))))) (q (q (q (q (q (w 0x27ec16d812b0d2a 0xb6e51582190e06 0x1c22312c3570989 0x1ae451589fb0c7a) (w 0x2bce1ac8978946f 0xfb44e18acd1041 0x2bd604e83f104d2 0xf341f789c30549)) (q (w 0x27457a8269078a 0x6b438784070e12 0xb6c3898a370446 0x86438186b91456) (w 0x179c26042a593f6 0xd6423d82ab121a 0x6b4152870b01ce 0x1c0c35c82db0e26))) (q (q (w 0x2612152c7150432 0x1a5412d83a51276 0x7cc38985910e2e 0xb8c52c87190446) (w 0x27ec1638715109a 0x1ae451582190e06 0x1d2a152c2a50db6 0xb8c16dc205040e)) (q (w 0xb1c0968695079b 0x86438189fb0e1e 0x73a203c2a5128a 0xb6c01b88cd136e) (w 0xff429a86950cce 0x24bc5a2874b025a 0x9b414089450e32 0x158c1118717080e)))) (q (q (q (w 0x86438189fb0ace 0x1c0a203c2a50e1e 0x101c4a28219122a 0x88c1534407854a) (w 0xa040d08aec922b 0x86438189fb04fa 0x24ec2c882e29277 0x4a434a86db058e)) (q (w 0x86438189fb025a 0xc7a152c2a5080e 0x14c429984eb078e 0x206432f864d0cea) (w 0x124c25886431226 0x1c3437e870511f6 0x1c4c26485670ac6 0x79438144078e2e))) (q (q (w 0x19a438845918432 0x1c54136846516da 0xb141538261122a 0x864381827d15da) (w 0x2db4231894a8c87 0x199449084ed08aa 0x190c4978b530a6a 0xa9c155820b04c2)) (q (w 0x28ac13685670ac6 0xb1448a87170e32 0x864381827d15da 0xa942bd8a6a8c87) (w 0x126c38d85070a12 0x1c1429a85371052 0x9b42b3870d0dfa 0x2d4c0d887150d72))))) (q (q (q (q (w 0x1b6a334ca2b0e32 0x10c419d870b1322 0xa94259841f084a 0x1c0c2b1871b0992) (w 0x199448987150432 0x63c0d187130cd2 0x1c0c13e8aed0c86 0xc9c4c746438432)) (q (w 0x101a334c3ed07e2 0xa043214407925e 0x190e10c870303ca 0x10c436d82c70c1d) (w 0x1c6c10c8703054a 0x20a646781e8854b 0x18ca49dc4c91039 0x58438886338926))) (q (q (w 0xb14161871515da 0xac42c882190e06 0x18ca4a2c5010292 0x72425f46338a02) (w 0x26de171894b887a 0x2db24e1c1f90d29 0xecc59e4a37830e 0x15f6011857c94d7)) (q (w 0x1d2a57ac395054a 0x2ca6133826902c2 0x99259ec39b0e29 0x1c6c38e8717128a) (w 0x190c154862315da 0x1c4c01381a10b22 0xa9410c8703035a 0x2dce0b084c2928b)))) (q (q (q (w 0x221c47d814914d1 0xbfc24984c9105a 0xe4c3888af50e36 0x1c5432185671312) (w 0x6b438980230056 0x1c2415282190e06 0x88c4a2482d8b22 0x221e2c882190e06)) (q (w 0x58438884070e35 0x6b438a818f0b22 0x1c5c15282190e06 0x23ec48f4407910e) (w 0x1c540c785630926 0x86438181ad0e26 0x20b43838b3d054a 0x25e459a491f910e))) (q (q (w 0xbfc1f3849113aa 0x247c388848f0916 0x1d2c5b7840704d2 0x1c5432185690e1e) (w 0x1c24389802b0342 0x20b43838b3d0b22 0x1c0c0d6888708ca 0x1c644a282a50432)) (q (w 0x12d420484ea854b 0x19d44898921104a 0x101e29e842b14aa 0xecc20f893109d5) (w 0x101c38589790836 0x14f438b88fb125e 0x6b401587130e3a 0x14540c7871b054a))))))) (q (q (q (q (q (q (w 0x101e0b087110e32 0x102629d89f714a9 0x1b6c15882a3080d 0xb0c5768281058e) (w 0x25842ad42a3858a 0x186c33a8407881a 0x13ae29f8867104a 0xac415285918612)) (q (w 0x1c6c16386db0856 0x1c5c18484088c87 0xac415285150c86 0x10ac06481610e22) (w 0xb0c57680e70e16 0x1b6c15182af058a 0x99438c871b058e 0xb141618aed0502))) (q (q (w 0x102628984088547 0xc2421886438e32 0xa9415182230e2e 0x1c6c16386db0562) (w 0x20b61008ab28547 0x221e29f8825138d 0x187c332867516b5 0xf044bc48fb904a)) (q (w 0x14fc389870b06a6 0x1c1447d891f8a7a 0x1c5c28e870d0dfa 0x156a47dc2a50812) (w 0x19d431d49318b7a 0x23ec1fc891f104a 0x5b437e87050e12 0x1c5416282c315da)))) (q (q (q (w 0x1c5c38087110a3a 0x1b6c21887190812 0xa94158871b058e 0xfe449889ec8c77) (w 0x2094520864d0cea 0x1c241e08af291f7 0x1c4c47d853f0e16 0x18ec383839b1462)) (q (w 0x1c6420484930e2e 0x1bf438287110a3a 0x2bb40b682b1054a 0xa8c38082c50586) (w 0x1b6c38d84310612 0x1c4a31dc715058e 0x247e38b88fb80e6 0x2092498c53b0a7a))) (q (q (w 0x1c4c4c0867511b2 0x24c421882a500e6 0x25143218716928b 0xc2421887150c76) (w 0xb1c36d82b1054a 0x20b2151c2a30e36 0x227c276463b8352 0xac4c1482d8a76)) (q (w 0x794360489f804e 0x1b340a349458432 0x271e3e7814692c3 0xa044eac7470c95) (w 0x2bd63cd814693ef 0x2cd63ce81530ea5 0x2cf603d82190e69 0x1d3a5adc0cb0dd5))))) (q (q (q (q (w 0x2d6a5b7c21905aa 0x5a45a64b5b81a6 0x151c2a1877682d3 0x1d3c0c9875e96eb) (w 0x2a0610c8a8096ef 0x2de606780d30db5 0x2dee0a980930d9d 0x51a5bec3fd08a5)) (q (w 0x22941c04b7f8f96 0xcec2594b8183ba 0x29ce53985969707 0xf044df86690831) (w 0xf7e10c83de937f 0xaba4f2c21913c9 0x39c0d684c5164a 0x68c48a4b2592f2))) (q (q (w 0xb7413e89f7170b 0x2e260c781da970f 0x281c15382df15c1 0x133c2ac4b8b8352) (w 0x13e431784ff0af6 0xa625c6c455026a 0x13525c7c219032e 0x8dc09c437786ee)) (q (w 0x143211bc46f02e2 0xe421b4b9187ae 0xa925c9c0ff01f6 0x54c3ee4b9585b2) (w 0x2e5e0ef88790ebe 0x7a25ccc4c91469 0x24525cdc2a704c2 0x1daa5cec2c50342)))) (q (q (q (w 0x2db25cfc21903ca 0x1d43514ba18292 0x2e9620f81009747 0x88c311871d1515) (w 0x864590876d0cae 0xc244124ba783a2 0x21ae23c886b1753 0xe543ca84850d45)) (q (w 0x138426f89ed03f2 0x287432544858926 0x12143d94a1d90fa 0x12a45d3886b0c9a) (w 0x115419d87b90a7a 0x121622b87b508f2 0x131c25584bd0f61 0x1ec2255c33b08aa))) (q (q (w 0x11540c784ad098a 0xc544ff44ad8676 0x1ecc1ca839b0f2a 0x9c42678572862b) (w 0x2412e87b904de 0x1c943d5837b060a 0x21ac1cd879490d7 0x120c27084e50632)) (q (w 0x16b445389870c9a 0x74459081db0b62 0x124c3aa851d02a6 0x82c422486b8f6e) (w 0x9bc3dc864b0a12 0x7dc0fa857b045a 0x1c943d5849310d6 0x14740a981d11642)))))) (q (q (q (w 0x14ca422c7b70eaa 0x12c08e483f907e 0x88c50e486b8132 0x14ec2a087b50eda) (w 0x12c49c4a1d8f72 0x14042848a8e9757 0x156c2ae81b9151f 0x6a41ac84c48373)) (q (w 0x14fc2a087a90eda 0x10b42f64bad8f72 0x2ec61a987a8975f 0x139427083a10375) (w 0x156c28388088377 0x76c39d4bb38812 0x28b417181710406 0x210c136823507ea))) (q (q (w 0x2ecc15885550a66 0x25d44af818f0106 0x1ea435184bf084a 0xc541d284c70956) (w 0x139427083a30742 0x115439287ab0f06 0x1ee43db84930f62 0x186c2b588bd1212)) (w 0x20644f988cd10ce 0xc2423c886f1172 0x838f66 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(5,10847005300604660940839),(40,96217938968721),(57,1094503917570736158),(61,95663820357678),(65,64682032832374837971763248),(71,116560246309013),(129,1058466322915647630),(134,815237854552817804),(138,87421510402193),(154,194621209395299),(156,14905419600110310195234),(167,13208413748962376736809),(172,125356742205612),(173,10847144912192706764806),(180,1035927981665935528),(188,127243279689435022388150280),(193,12416573609),(202,1342104577880981547),(203,1342130966160048171),(204,1342130966965354539),(220,4237311749177460235879042199871934613751660578),(221,4103490941441475316388018822223659590756925474),(222,124523344187269095199424524),(227,842269349196808334),(242,12550848575),(268,516155),(269,11289920815357093109778),(283,14905496164052754554914),(285,127243722429311588778786836),(290,102816753819802),(293,66498705311953524133896332),(294,16443408573),(298,126452159619177),(301,114852565094406983399596124),(309,8929260061856581927062),(327,133055269249141),(328,2434149150677748454006948261855266),(329,114852565098913881226182741),(334,130870721258093759498108954),(337,103916399476766),(338,10603716638),(359,113813078007967),(360,109412288162616967747461162),(361,128104380170377),(365,8412557571359201697937),(376,14794739153262386675778),(386,1468216364308684806),(387,1468229558448218118),(388,95),(394,8671005666817297006673),(397,1058459725644046478),(399,284383374490721734512147088713562060227569061898690594),(404,128107534688406),(409,1094503917571219657),(417,8966104026902922125513),(418,32039412254177977467813894),(419,1486246157188956235),(420,103916332564659),(443,15906209933),(447,100949253964441708053258310),(452,8523422703179806687439),(459,13577366650333038239821),(463,8929151952371149840465),(470,14027440272),(471,13577348635934797389872),(474,106389641581192068337434673),(475,1522266157712302098),(476,1522279351851835410),(486,68915708536079875420086417),(492,977391082450165909),(495,1909594969401442363),(496,8412692696942356586638),(501,972895731106103367),(515,517286691759710440200607293248786412306458),(516,37783396492988639789695036),(522,309519165923766777377276010522),(541,14832844956),(542,129207784276138),(543,279805883901564223847603159054),(546,2535581007247054731934273276076046),(548,12765709898993713274909),(556,194620672491619),(557,194621209362531),(558,1089997561312190569),(560,15705358563),(561,16242229475),(562,16242262243),(564,16443482301),(573,129207382007995),(575,108203325499062034197397574),(578,529874910805164761902245044271),(588,1026942225236975816),(591,118207567044679),(592,98967590600824),(594,15638249672),(595,15638003880),(598,117654388564011),(603,55501394696090505583584128617675096094),(609,1040455773099507878),(613,114852565098911132379742253),(617,15906717868),(618,15906472108),(629,40378910950396946238214569407233359898),(633,129207382007965),(641,972895731106570441),(645,102265185591326),(646,16443654356),(647,16443654324),(648,16443408564),(656,827042477460491789297842208840),(688,8523422700980582056135),(690,13356465093558519021610),(693,1909593320134000702),(694,1751936541212688390),(695,1058472370632253582),(696,1769950939722170374),(697,14315123789751604543522),(698,2312442300355490579888528234397714),(699,1823994135250616326),(700,1842008533760098310),(701,15089887040847405711394),(702,13960339627),(703,2941239),(704,3514655),(705,3547451),(706,2535581007247571375893920432644156),(708,3285261),(709,13892837530),(710,3547423),(711,12349472829),(712,4929066278124627217336800972865562),(713,14794739135668052885538),(714,14499591248083033849922),(715,1945622117152964670),(716,11745353882),(717,3186983),(718,1094504467595583690),(720,3350823),(721,3187043),(722,3186987),(724,3350827),(725,3252551),(726,3383599),(729,1364657765222170686),(731,8412701699742960402574),(733,129206576603278),(734,2535600817311215543840439949131810),(735,98967925784622),(736,3350835),(737,14647165200672710262850),(738,3383607),(739,2474746143630839399212046044315670),(740,11474154062865580212238),(742,3547447),(744,125357010673832),(747,3350841),(748,3383611),(749,2474607494346439414101610206642190),(751,302093036365578558460349792278),(752,247606446115881701997610811420),(754,3318087),(755,15906611372),(756,2474753588801790799518925116874774),(757,11745353885),(758,14942313105852063088706),(759,133055538471123),(760,133056746512539),(761,2842959),(762,15052993570294320398402),(764,94905288935628472513347613),(765,2454431560583041301546289728946210),(767,3187019),(769,113810125013137),(770,71032730596354845093445680),(771,2535603293493525560509543353925680),(772,2941263),(773,3481935),(774,3514703),(775,103366643761309),(777,1044962121573015718),(778,1855534729697886288),(779,3416411),(781,3514715),(782,896305464665092210984210620443),(785,102816619602098),(786,129207784562858),(787,1616854393935183942),(788,100067236364351),(789,133605831188693),(792,302093036365713685692436430874),(793,2535600816706752625042968336105510),(794,102816283861146),(795,1040450275608510671),(796,133606502392039),(797,1058472918575866025),(798,968375087236792473),(799,15237560103419438186538),(800,3416427),(801,391226835589217649929698639902),(802,3481963),(805,133605830852786),(809,8560329705974331457736),(810,896342341883292443312474710090),(811,1094498966815842487),(813,1026942225639629000),(814,3416435),(815,3449203),(817,10671472667),(820,8412710711340798935190),(821,10670530575),(824,1634873742864400446),(825,1040456873416532166),(827,13208413754460270772294),(828,100617260703910),(833,1067482319471370412),(834,133604756594787),(835,309521886338996906153726410832),(836,106390084339086880857063504),(837,34760565381074805980643366),(838,8523413693231168815209),(839,990878240020267151),(844,73450877442072918235619495),(910,73450877460089516103991465),(924,73450729886136926427553966),(927,124806986391724),(929,16242221173),(930,1089970077414260853),(931,124806650757288),(933,8412557571359201657000),(934,133049028092016),(1021,1094495120471548102),(1022,1504264403250921542),(1023,1612353544764842051),(1024,1612353544764842019),(1025,125359158403281),(1026,113813011112078),(1027,118761685925959),(1028,34458075586179676921987090),(1029,91276186993368266130579473),(1030,3383655),(1031,14832607381),(1032,126454038577241),(1033,8486186887577791701081),(1034,10201464921),(1035,1067478470241165512),(1036,3449209),(1037,3088753),(1038,20106926480521241346459497879342301232),(1039,1094503917638443206),(1040,1026940026482163865),(1041,13872496542763753201752),(1042,1860053724232925246),(1043,1035946125889749142),(1044,1026919682832416934),(1045,309522188754919247798531194960),(1046,309520677413186298723403530290),(1047,302093943945630200243102924856),(1048,13208620922791976034402),(1049,10671579286),(1050,118208171548814),(1051,126453501706321),(1052,86871082934302),(1053,3481959),(1054,981884784928833599),(1055,302093943945630205741063716920),(1056,14352080331592878678034),(1057,302093943871829718097587798078),(1058,556766426453118132607658779828558844256298),(1059,13614228608335196471334),(1060,1040456873416392902),(1061,819723859510845494),(1062,12617998514),(1063,1094495670428688586),(1064,1026940026280878283),(1065,8412692695292820635790),(1066,6899906535768877908119),(1067,1661895340628623422),(1068,302093943761104212710314721328),(1069,1040449725382910150),(1070,1026937277300465809),(1071,584376615431939793531317059724),(1072,91277699689437103546294314),(1073,3023151),(1074,119857237327965),(1075,1927607718643482686),(1076,8412670174545569169553),(1077,100615985504401),(1078,1040455773166624934),(1079,15436791927),(1080,14362787959),(1081,15436529783),(1082,1040451924875935951),(1083,8412701700842472407194),(1084,91277847263391892245962766),(1085,747772005199160331514836926478),(1086,133605830893746),(1087,14020088512500382261301),(1088,13577348635934796931113),(1089,118211527385238),(1090,8966135553749580988598),(1091,309520677413091714334665982012),(1092,129758144053391),(1093,129758144102575),(1094,102266998014131),(1095,7490080713748104462364),(1096,1044962122311065775),(1097,125356742115481),(1098,118208171557017),(1099,133051511119902),(1100,87421510426678),(1101,113811198828698),(1102,87420771991598),(1103,133605361377451),(1104,3514721),(1105,6287839149721816348717595582750742),(1106,2744623),(1107,3449143),(1108,101166680875153),(1109,3383643),(1110,119859250683962),(1111,3416379),(1112,86322065391674),(1113,3121499),(1114,2028448957264014187371642338213922),(1115,1040449725382910154),(1116,1891578921624518718),(1117,8523413693780991590574),(1118,3481903),(1119,94907281323600021660590106),(1120,2028466290842674116885172300431366),(1121,113261912449102),(1122,8966176092744169619654),(1123,302093036365578554061766311950),(1124,3547439),(1125,96768768712846),(1126,3416445),(1127,125356406612143),(1128,117659825176744),(1129,134706080940236),(1130,14315123807345938333762),(1131,98967590600828),(1132,100066162303006),(1133,16309330098),(1134,129758144315567),(1135,10671538319),(1136,12282224793),(1137,14429905055),(1138,827009236169668783868652159055),(1139,3383631),(1140,120956950651028),(1141,13960339654),(1142,113643491687329515422146616),(1143,10671595662),(1144,1040432130981437511),(1145,108203325499062034197168166),(1146,1094498968359354550),(1147,1035927981598662798),(1148,8633787858466026315806),(1149,1094501713648107550),(1150,8523422700980246069390),(1151,1058470170803527855),(1152,8080597228530393317516),(1153,16309330130),(1154,113812004274351),(1155,102816619602090),(1156,3481969),(1157,104576695564619044209549341),(1158,129206173802669),(1159,15906513068),(1160,14295900304),(1161,3383659),(1162,1094478076094898346),(1163,1585381974108504152),(1164,101717040799896),(1165,15638077608),(1166,96768500048008),(1167,1040418382992457758),(1168,3383667),(1169,1400991),(1170,1058449279075877039),(1171,15200662117169748443192),(1172,2028404386284037923462673126932486),(1173,247607957051759260403119570950),(1174,108203214751035348977377327),(1175,86869271273502),(1176,1040418383730794526),(1177,10671570967),(1178,14020376745076497219692),(1179,119308287082633),(1180,120407194837134),(1181,20771641892938202267211529747220021296),(1182,916113412504594915006008148018),(1183,837765196256469035),(1184,103366643802266),(1185,6862837375892594237487),(1186,100065759191064),(1187,3121467),(1188,1099011914909573335),(1189,129207784317098),(1190,15772434587),(1191,1058466322848465038),(1192,15772434575),(1193,916112505662633731795905372215),(1194,968388282986971311),(1195,1657386792259026961),(1196,11142603614676092059695),(1197,129204361674911),(1198,916112505662629218849355423799),(1199,1558314196654440474),(1200,810742502202212376),(1201,86871888756766),(1202,12507342870528068485154),(1203,13893157023),(1204,15385147569556775780426),(1205,1040455772025569454),(1206,96218677321870),(1207,109412288167125514036142127),(1208,302093036365578560659641483306),(1209,30226244894692669781499910),(1210,4612217493216700219454),(1211,121510062260368),(1212,120410617757883),(1213,927808051544481870),(1214,1657421977235587152),(1215,7416487435123968778406),(1216,14020088508102268911676),(1217,1094495120404332698),(1218,13577366650333239574576),(1219,3449191),(1220,1040449725315760270),(1221,13960339611),(1222,11812593823),(1223,1026942225639637192),(1224,990912328102273181),(1225,111612242813070),(1226,10671595665),(1227,14698143886),(1228,1094495120403980442),(1229,129207784571087),(1230,114363102093454),(1231,13624402062),(1232,91277847263391892245962790),(1233,129204361674894),(1234,833245655187161224),(1235,8633787863964255625246),(1236,95118293155988),(1237,10671571089),(1238,1094503914618151066),(1239,102815948423322),(1240,1094503917571096746),(1241,119311374598343),(1242,1094495120471548054),(1243,1058470169863979178),(1244,8486475169637500305608),(1245,1058466322915647686),(1246,96218677125262),(1247,8966144560948835467414),(1248,1094498968359362743),(1249,5829819707764255350814),(1250,37783396492988639521259576),(1251,1053941280395296874),(1252,35667259696244533498601534),(1253,15772434541),(1254,127007620407462),(1255,14765744338),(1256,13356005721448725102666),(1257,7674741834561635860620),(1258,1094473677444317352),(1259,134702725243050),(1260,62871522110316104501043340),(1261,1040449725517127830),(1262,129207783759947),(1263,1099011914909311159),(1264,1657386792527913033),(1265,12214329375),(1266,36876591353218939564212250),(1267,122105197404643204859756578),(1268,133604757151925),(1269,95667175669791),(1270,1657386792527921231),(1271,129207784677578),(1272,95667712540703),(1273,1873564523115036734),(1274,309521886412797393246775394364),(1275,8965950886371300622508),(1276,309521886412797393246775640126),(1277,12215107647),(1278,1094503917571113162),(1279,1058470171944542412),(1280,126035018231867612016033842),(1281,12765561280205473407007),(1282,118209782210702),(1283,1058448728716075162),(1284,1058466873409659034),(1285,2535600816102142132265419658395682),(1286,302093036365578560109281624090),(1287,1058466323519676623),(1288,564557484327566339439937699856),(1289,8486331036855090659496),(1290,130870573684138420438614038),(1291,15237528575472394813499),(1292,102816485294234),(1293,819754099772031030),(1294,8486520205082205995131),(1295,2535603293493636268002731140563004),(1296,113812742299790),(1297,133605831114962),(1298,12215058486),(1299,12550660246),(1300,8486475169637231820950),(1301,12416393279),(1302,2535581007851665260734022372622370),(1303,15839617250),(1304,309520677302469803284835729470),(1305,13577366650333239771216),(1306,13355929156955920621615),(1307,1049465721938387110),(1308,7708226811039982191973114514636845),(1309,133602609111139),(1310,127558852821031),(1311,127008760471591),(1312,36876591438804926616690750),(1313,972895731106177177),(1314,930968692939112474409955991640),(1315,8929206035155875692742),(1316,1094495120404332701),(1317,931042135182654066981213962281),(1318,127008761258150),(1319,111834013685666696307564594),(1320,104579868620789547803574363),(1321,1026924630433398941),(1322,14020088512500852293692),(1323,9039940540592490430638),(1324,129205234262173),(1325,1089973926376063130),(1326,127008760471623),(1327,52177148344206597112451215731802472507),(1328,129205167038618),(1329,13577366650333038248013),(1330,8929264583050610270409),(1331,127006881423459),(1332,1094477526137757862),(1333,120406858768467),(1334,1026942225773822109),(1335,8560329705972183711912),(1336,6774859662702258768415708425093199),(1337,302093036365578554061766344742),(1338,302093037177474011576182390846),(1339,1094503917571219669),(1340,7969822195092963901585),(1341,37783101309060160976257103),(1342,130306826453197),(1343,282281160255261593010564563010),(1344,93696104969681552993083430),(1345,13577366650333239771215),(1346,282282369181081207639739269186),(1347,6494033123002691993736),(1348,9003105606939157643476),(1349,73450729886136926427529384),(1350,10201727005),(1351,2535600817310957248905853299654690),(1352,113810125045905),(1353,1044962122311327951),(1354,12214255633),(1355,113813011087535),(1356,113813011087505),(1357,125908511481958),(1358,127008023118031),(1359,8412701696994047139994),(1360,130307765969102),(1361,8597223195222067519686),(1362,1035927981598785678),(1363,1044962121573064870),(1364,100065759117343),(1365,12214255646),(1366,851280396406726710),(1367,8597119583838369095820),(1368,940872213290302515005761486937),(1369,1040428282691272873),(1370,101716369547318),(1371,13060772240176380764199),(1372,6368986137433000385474047752159274),(1373,1058470169796755610),(1374,113643639274794003626524728),(1375,1040450275608436886),(1376,128108541436054),(1377,120410080493661),(1378,11142585555746422120490),(1379,11585118260682304167978),(1380,133053592060083),(1381,916112505662633731796509712434),(1382,129207784546474),(1383,927828394320977935),(1384,13577312602188029493265),(1385,102266796490815),(1386,7674768869354344947848),(1387,117658080100382),(1388,7600896314770914394139),(1389,1504264403250921486),(1390,1089970077414260850),(1391,837768498281513018),(1392,96768768688283),(1393,10469998623),(1394,102264245534749),(1395,846779546095444138),(1396,133055739748507),(1397,465521978694990563564387024926),(1398,810742502202261534),(1399,20771662187728113116816957907787022386),(1400,8486322025807343861928),(1401,129207314825403),(1402,927840490828922958),(1403,1094503917638443174),(1404,129758144053403),(1405,7969898747490334834833),(1406,114910240571529),(1407,121510666354899),(1408,13825089553),(1409,14631010397),(1410,102265051611194),(1411,85772108242972),(1412,119856968712281),(1413,6863008549519725232191),(1414,837755298839748666),(1415,282281160255261575416230772770),(1416,12550660238),(1417,12550791327),(1418,8929070911222122463386),(1419,981884786002575423),(1420,1089984367642452046),(1421,1089950282781990928),(1422,8929205985121787617370),(1423,12617998495),(1424,117659959410751),(1425,1094495120403939471),(1426,1058472370967756987),(1427,7969961829223346978968),(1428,69823878640316744065187990),(1429,102816686669981),(1430,302093036882290077599810437162),(1431,102816149790865),(1432,86871619387409),(1433,86871888822302),(1434,8486430115490425069607),(1435,856691383371008017142481805338),(1436,990912328639144093),(1437,15638143144),(1438,102266259095598),(1439,981871588574732318),(1440,8523233530552564129959),(1441,117657945710681),(1442,851272699154243614),(1443,14362542169),(1444,1053910488633172043),(1445,1855545176132223056),(1446,11812593830),(1447,8929061902373466046630),(1448,86867391528985),(1449,86871619870750),(1450,1058472916629209118),(1451,128104850071694),(1452,8634098642579275219111),(1453,981870484633411611),(1454,819754100107386934),(1455,1058460825156141226),(1456,7969822201690302128264),(1457,7600878243190485016591),(1458,73450914556265487358607560),(1459,108203214805083494590242854),(1460,8597119597583875055758),(1461,11812593819),(1462,127008760987814),(1463,102266795712559),(1464,247605237042488134778759692312),(1465,8523413693231168676009),(1466,128655343706227),(1467,8633913996085943459883),(1468,711654509138894875),(1469,69518842685763405895426071),(1470,12987052815129657344025),(1471,1035926881885814886),(1472,1906744597028558015456429025345550),(1473,13356357007167529508906),(1474,8966176069101918019757),(1475,8966176068552027988146),(1476,11142603570144931602470),(1477,129205167079599),(1478,284371957100153918979504478566359971143860868287365154),(1479,6369414464686187078001509626396716),(1480,16443654361),(1481,65894279435247594815783057),(1482,10603716655),(1483,6125867125761139547940346212507662),(1484,109412398870107956040917039),(1485,56826413437437686773571754),(1486,133603213631661),(1487,113261912113215),(1488,127008760987687),(1489,7896143309036735004688),(1490,846763051944345693),(1491,73450877653767391904522287),(1492,227057339383870),(1493,120407194837137),(1494,1058470171608735867),(1495,122408351372410726455509058),(1496,1058463574069436506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a120b8c3a114c5 0x14cc1fa83f90a02 0xa643b644ab8a6e 0x28b4171822f058e) (w 0x12fc421818f07f2 0xc5426f84c70aa6 0x10c421687a90dd2 0x115439281b9084a)) (q (w 0x23342cb85830f62 0x5cc13681f313e6 0x15ac48481710956 0x1ee418488b91032) (w 0x21bc3db87b30926 0x20c3c187ab08f2 0xfd41fc85ec8aab 0x6dc09c8a8f1086))) (q (q (w 0x12ac0b98555046a 0x242440c808302e2 0x1eac3c1856b1172 0x124c23c886f0e4a) (w 0x1ee418487b70f66 0x10f40d881988107 0x1cec50e8845031e 0x168c2f285a9175a)) (q (w 0x1ed409a862d0c5e 0x1ee4041853b0a82 0x1ecc3d8847908aa 0x252c0e58ae68107) (w 0x15560d484bf087a 0xa3a2f2c9cb09c1 0x2c7a422c4ff13be 0x26413381190542)))) (q (q (q (w 0x14cc411826d168e 0x1edc249847910de 0x1ea45d586e894c7 0x155a542c4250862) (w 0x21ac5a18a85076a 0x22842f281f90d46 0x19b433788cd1212 0x2e544228a630cce)) (q (w 0x1ee42aa873b1642 0x15a42b187b70926 0x1ecc04182190eda 0x1db2041c4550f62) (w 0x9643aa43b58446 0x4e4141816f0ccf 0xac40db820b05c6 0x14242f6898109f2))) (q (q (w 0x2d1c1fa844b09fe 0x1eac3c185370a66 0xe841d187b70e4a 0x14de0f983091462) (w 0xe3c336c18f1705 0xe42337c05503da 0x120c17f886b809e 0x1cec24284b303a6)) (q (w 0x1a8c27081f30cde 0x242441d86450f2a 0x15ac1ca839b074a 0x14f426483091462) (w 0x20c23c886f0f72 0x12163d987b70926 0x2a3e299884503c9 0x88c32581a713ad))))) (q (q (q (q (w 0x8643b681e513be 0x1db454787b69707 0x19bc3514a8f8432 0x2e0c39d4bab8f2a) (w 0x115c3da8485174e 0x11e422a80830952 0x6660cc81da8107 0x17d2242c95f1761)) (q (w 0x10f25c1c42f085a 0xa645d3c1b1031e 0x11545174b8f971e 0x2ece0d6843c9763) (w 0x6b44eb4bb58362 0x275e4ef82230c96 0x23425d7c42f175d 0x58c5a64bb7843e))) (q (q (w 0x2eee04187af1773 0x29fa5dec62d08b5 0xc841b283cb0a02 0x26144c0855909c2) (w 0x2c3a190c53d0992 0x28da1b2c5010a12 0xf2e5dc889102c6 0x76c0ee800502b5)) (q (w 0x56e5d78bbc800b 0x2eea448ca3f03b5 0x11540b18b6d0402 0x139a51bc0830f5e) (w 0x1c2251fc4ab0742 0x15402e86a3024e 0x122c5ab8b6c94ff 0x1ee42a08ba8961f)))) (q (q (q (w 0x28fc26684aa96af 0x2ac65588452947f 0xadc2bd4bbf975e 0x82c10687b5171a) (w 0x122c0a482591502 0x28fc3178491093a 0x1ebc22a872508b2 0x199433a85970b9a)) (q (w 0x1ecc3db8b570c9a 0x15043c187ab0106 0x19ba5e0c3090f72 0x1e54351866f8406) (w 0xe541cd8bc3874a 0x1d545e084c9130a 0x19341ef8645146e 0xc243d9854116ae))) (q (q (w 0x131c4fc4bc58f72 0x63c0c884bf06ca 0x12745d785a1000a 0x2f04316862f0936) (w 0x1c943d88459147e 0x19941ef88bd08aa 0x1edc2a08b570c9a 0x1ecc3c187ab0106)) (q (w 0x2f1439d87b90612 0x64c44884e09783 0x2f1439d8bc10992 0x1ebc22a83df117a) (w 0x1ee43d983090106 0x139a448cb570c9a 0x15645d7852b0746 0x150415b84cf0aba)))))) (q (q (q (q (q (w 0x9c4137857a89cf 0x58c4a88b0e9783 0x122c24885e4961f 0x21fc440857a978b) (w 0x76c0c784bf098e 0x2c3c39d8bc50292 0x2f043aa83df117a 0x1164316862f09ce)) (q (w 0x1c943d587830f62 0xc2404187af08aa 0x19343db87b30f72 0x139e4488b570cea) (w 0x4e45e3cbaf13f1 0xe8c15b849d0a56 0x2614190887f09c2 0x19d444884e70992))) (q (q (w 0x1e0c2a08b570c9a 0xc2404187250f56 0x139e3db87b30f72 0x2eca448c0490e11) (w 0x2f265b68bb38276 0x2f2e22a80830f5e 0x97409b807d0435 0x2f2c0a4819904b2)) (q (w 0x14ec3da89d70eaa 0xc242d685c5104a 0x18bc2e085a90f72 0x155439d808308b2) (w 0x1154273876d0f62 0x27e426685ec8437 0x1ed429a853b07ea 0x2ebc3db89d7108a)))) (q (q (q (w 0x17063c187ab0f72 0x14ec105864b0f69 0x22f4453856b04b2 0x10f40c781db0b62) (w 0x1d54537813d0276 0x126c24581490b82 0x19343328a3f0922 0x1554316873b0436)) (q (w 0x1eac3c187b108b2 0xc2404187af08aa 0x1db43db87b30f72 0x2674155421b89ce) (w 0x76c0ef818f007a 0x122c0a4866f0e76 0xac424887950d46 0x13841ca839b074a))) (q (q (w 0x232432289850642 0x165c2b5864d0cea 0x1e0c29e84c9104a 0x20c3d784550f56) (w 0x1edc3d987b90612 0x76a190c4e70eda 0x1d540a48bc1174e 0x14ec3da89d71796)) (q (w 0x1c943d585ad104a 0x86c3db87b90612 0x1cec04184590c5e 0x1db419087b10aaa) (w 0x2f122e0c45509ce 0x1ecc04187af08aa 0x76c5d38198933b 0x1d545da8bc0947f))))) (q (q (q (q (w 0x15ac29d87b513ae 0x26740a48a3f117a 0x1cec2d485c10c9a 0x116410d85550c5e) (w 0x139c3b683210f62 0x20c22a87250f56 0x86e3db87b90612 0x2eec0c780050e75)) (q (w 0x4ec0b68187087a 0x1ebc22a848b16da 0x18bc2d0851710e2 0x1edc10d851308b6) (w 0x47c44843218106 0x98c1ab80290f2a 0x131421e81410c96 0x76c0ef818f007a))) (q (q (w 0xc840a481630e76 0x21c404187af08aa 0x1edc10d85130f6a 0xfd42838538823f) (w 0x13940b883a30bda 0x114c26b85568643 0x126c292851f175e 0x2064450864d0642)) (q (w 0x16c42da85ad119a 0x1eac3c1811f0b5e 0x157c3d987b90612 0x86c289845b0c5a) (w 0x12190c0830f6e 0x2eec3b6873b0326 0x5b40c381890e3a 0x11542458b6d027a)))) (q (q (q (w 0x1ed428b88710f5e 0x144c22d862f0b42 0x1ec404187b70436 0x241c1e8851089cf) (w 0x1db41e8c9df1382 0x1cec0ed818f0326 0x1154273814902c6 0x1ed443880830f5e)) (q (w 0x1ec43db821b0a26 0x14965d7855689cf 0x261427083a30a3e 0x16bc2d688cd0c9a) (w 0x1e0c3d884c909ce 0x157c3d987b90f56 0x86c289845b0c5a 0x1792273c0830f6e))) (q (q (w 0xc842d685270c9a 0x115410d84e7023e 0x27f208fc7b70f66 0x5245e4421b86ae) (w 0x8b4325820b04b2 0x1d540fb81f50af6 0x155431789d70e76 0x1db43d884590f6a)) (q (w 0x20945ab853d0a76 0x1ebc22a87250f56 0x1ecc3dc83090106 0x1e52190c5c5023e) (w 0x75456d87b10c4a 0xa640c784ad0326 0x82c111876d056a 0x7d42bd822d0c96))))))) (q (q (q (q (q (q (w 0x2eec317873b03ee 0x21c428987b508b6 0x115439287ab0abe 0x1edc3d987b90106) (w 0x239c2ec811f03e6 0x1d540fa8bc083ab 0x15544eb862f0e76 0x1db43d884590f6a)) (q (w 0x2d5c190853d0a76 0x1c943d581d5104a 0x1ee4184808308aa 0x75608f87b70f66) (w 0x27f2190c1710955 0x14fc3da87a906b2 0x17b44fc835d0a76 0x2ebc22983f50a52))) (q (q (w 0xc8424d84d909ba 0x1e0c3d884590c5a 0xc2404187af0f56 0x47c3db87b30f72) (w 0x754332864d0c3e 0x126c27f8bc68643 0x82c29b862d09f2 0x2a0412c87b508b6)) (q (w 0x1e0c3b68b4d0292 0x1edc04184550f56 0x132433a811f03e6 0x14f42cb85cd0f66) (w 0x1d5418487b90642 0x12ae0ea8665146e 0x1ee429b828f0a65 0x2132256c7b70f66)))) (q (q (q (w 0x57c12c85d10416 0x1eb451b87550956 0x12b4248848b0292 0x1ee429e85970b9a) (w 0x199433a83210612 0x1ebc22a811f03aa 0xa0c33344ab8106 0xac409c82e30462)) (q (w 0x27e42ac8b47175e 0x1cec0fa8365105e 0x127424581490956 0x173425684910936) (w 0xc8429e84c90b2e 0x115439287ab0f06 0x1ee418480830f5e 0x47c0f987b70f66))) (q (q (w 0xc860ea86750cca 0x156c29c83f9175d 0x1db443f82b509b2 0x15ec116864b0446) (w 0x1cec0fb81f506ca 0x116c5dd862d0c5e 0x157c43885130f6a 0x1c943d587830642)) (q (w 0x1ecc3dc808308aa 0x199408f81f30f6e 0xa3a190c1d50cea 0x15641058215171a) (w 0x2f040db84cf171e 0x165c3aa858304de 0x15545d68b0f0eda 0x115439287ab03a2))))) (q (q (q (q (w 0x1ecc3dc83090f5e 0x5cc0ea86750f6e 0x16a43d8811f0642 0x12ae04184590c5e) (w 0x12b65d783f90a61 0x150443f81b909b2 0x131c29d85588373 0x1db44eb8a2f0f6a)) (q (w 0x15ec3aa82350372 0x1cec0fa8bc106ca 0x1164316862f0956 0x1c943d587830f62) (w 0x1ecc3dc808308aa 0x75433a86650f6e 0x6e608f832102e6 0x28c454183951785))) (q (q (w 0x15ac32287b30992 0x12ae18487b90a7a 0x15645d781b713cd 0x5cc24d852b13f2) (w 0x27e4225853089cf 0x12ac39d81f506ca 0x14f426484e71462 0x1c943d587830372)) (q (w 0x1ecc3dc83090106 0x19d4332864d0f6e 0x47c190817303aa 0x132451787b08373) (w 0x15ec11a8559098e 0x2eec317873b03ea 0x21c4289852308b6 0xc840b981b90abe)))) (q (q (q (w 0x47c0f981d50cea 0x1eac3dc87b30f6e 0x47e04184550e4a 0x1154547881b0bc9) (w 0x17b20b9c11f0ace 0x138c29a83a107ea 0x19f433d89091032 0x5cc24d8baf0aae)) (q (w 0x1edc4228bb1098e 0x1eac3c185551642 0x1db42b3856308aa 0x18b43d8811f0432) (w 0x99a0b9c08308b2 0x26ac0dccb1f0542 0x14d45a38a2b0132 0x2a142ab867b1032))) (q (q (w 0x158c0b981f90d46 0x131c5ca87b90ace 0x1cec3db88451762 0x1db43d885551642) (w 0x5ce22a811f0432 0x233440c84ad0aad 0x1e0c2f2864f0ca2 0x1ee42b385630f56)) (q (w 0x131c04184590c5a 0x2c843db88451762 0x8643b687b10aaa 0x1e520eac455023e) (w 0x138c1ca839b1336 0x155c33e89090543 0x1e0c0ea849b175e 0x18b43dc85630f56)))))) (q (q (q (q (q (w 0x2ec4263808308b2 0x155459087b7108a 0x47c10c876d0f62 0xb1459441d588aa) (w 0x9d436382e30132 0x7cc0fb81f50af6 0x1edc0b9826d03aa 0x18bc39d8b21172a)) (q (w 0x1eac3d884590aaa 0x1ebc22a87250f5a 0x47c10c876d0106 0x8640f2876c82e7) (w 0x2640dc889883ab 0x94c10c876d1456 0x1ba406c8a908133 0x138c1cd81290f2a))) (q (q (w 0x2a142ab867d1212 0x264363812d0d46 0xf2c422873b172a 0x20c3d7845503aa) (w 0x47c10c876d0ac6 0x1ee40b984c90f6e 0x114c26e85308373 0x19fc33d88a11032)) (q (w 0x1a8c5a18a850aae 0x1cec5ca81f90132 0x6e40ea83cb108a 0x1ebc22a81730992) (w 0x15a42b385630106 0x1ee408f82190eda 0x1eba041c7b30f6e 0x524248847d0916)))) (q (q (q (w 0x5ce0148aba823f 0x4ec0a48b890879 0x3ea0dcca6f0916 0x38450443218062) (w 0x1db40c783d086cb 0x14f40418b990962 0x131c15043d18992 0x15cc2cd80048543)) (q (w 0x1ea41b286e88897 0xd9620f84250862 0xe4423ec0550d45 0x254a256c395074a) (w 0x1ee42a087b5051e 0x1a8c02a81028a47 0xe541cd83a50f2a 0x14de07086e88a4f))) (q (q (w 0x1a8c29cc04f0205 0xe541cd83a50f2a 0x13044ac838e8b63 0xaac06484848b83) (w 0x1ed2242c33b0976 0x1edc437851308be 0x77c01e83908977 0x7b22f2c149090e)) (q (w 0x2c24046258356 0x1892005c49308fe 0x154188466792a2 0xc460f78a4d091e) (w 0x232a31fc63f0cc9 0x19bc3ca467f809a 0x19144c283950736 0x1ec426483df1212))))) (q (q (q (q (w 0x1ee418485410cce 0x1c7632284b08cdf 0x14f4264818f1659 0x15542e887b115ce) (w 0xc440af866f0eda 0x1ee418480830f5a 0xbfc25687948623 0x20ec272847f0736)) (q (w 0x12b624980831212 0x1ee429e8bad0f61 0xc24256856a8cdf 0x199c3d8481b8f6e) (w 0xc4435183a50c0e 0x206c3d787b90612 0x181c3d843118cde 0x1a8c0f183a51296))) (q (q (w 0xc44100820316da 0xc24337881b0f5e 0x2ee43aa43118f72 0xc244f9865d0a46) (w 0x1ed43dc853b0f6e 0x1744573466f8106 0x19ba2e8c1a90c76 0x17443b6831108be)) (q (w 0x29fc0f7466f8f5a 0x226602d81ec9123 0xe6c1d286451755 0x1324303856b072a) (w 0xc2433787b10a7a 0xd5c1c9466f8f72 0xfd421684529197 0x228427284e31416)))) (q (q (q (w 0x14ec2b588671212 0x1c943c1845f0f6a 0xc443db87b90612 0x8b410186a3074a) (w 0x19bc10081fd11a2 0x256629e860692a7 0x1a8c1d289530f62 0x1ee4184866f0406)) (q (w 0xa9c11088d08cdf 0x7a416f820103fa 0x193440684810292 0x1ea40d4852709ca) (w 0x206c1ef853f0eda 0x11842318493095a 0x20c188866f0f5e 0xc463db87b90612))) (q (q (w 0xe6c1d2847d0f29 0x12c4489864d130a 0x20c0f481ef031e 0x2edc132447d8992) (w 0x11f4170820103fa 0xf2c3da84bb0f62 0x21c4437851302c6 0x1edc3dc83110abe)) (q (w 0xc440f986668623 0x7a40cf815888fb 0x1d54105816304ca 0x27cc32e852309da) (w 0x11f422f87b5051e 0x1eb42e8876d0a82 0x1edc3dc83090106 0xc1a0acc31103e6)))))))) (q (q (q (q (q (q (q (w 0xe0c00485790bfa 0x97403e8a7f0f2a 0x58c01e875504b2 0x63c0f481ed0292) (w 0x12c426e84e70936 0x182c32288cd0956 0x15ac4f985cd1212 0x1ec429e84c90b2e)) (q (w 0x1c943d5878302b2 0x1edc3dc83090106 0x2623c831103e6 0xe6c54188f10705) (w 0x18343268a7f0f2a 0x132425886471226 0x12ec0c7803d0f62 0x58c1e581e903de))) (q (q (w 0x20c004855f10e2 0xc440f987b90612 0x12040a488908013 0x124c184856b1076) (w 0x1ebc43780830f6e 0x56618881f30012 0x17d413785a10015 0x210c29983f5145a)) (q (w 0x1e544f683010b7a 0x11fc240816f02b2 0x242441d881902e2 0x1eac3c1856b1172) (w 0x1ee418480830e4a 0x124c437831103a2 0x2e3db80090f5e 0x2b8415784f515e5)))) (q (q (q (w 0x15043d4876d0352 0x11f4231800b0a7e 0x2418881f30f72 0x14f442b84aa8017) (w 0x21bc249800b0f62 0x1ee418480090f5e 0xe945d140098f6e 0x131c0e684e3072a)) (q (w 0x63c01e84bf087a 0x2f140a481db03be 0x15ac48485971192 0x2e18480090e76) (w 0x9b41418b430a69 0xfd4229415984ca 0x138c525849b145a 0x12142e0431189ca))) (q (q (w 0x155c1588395098e 0x1e0c1b2855b0622 0x165c46487b90e4a 0x233430b856b1212) (w 0x219c45088b91032 0x1ed414784ed041e 0x27cc32e85230eda 0x1edc004873b0612)) (q (w 0x10b4505447d8106 0xe6c27284e30622 0x1e0c107847d0f2a 0x15ac48487b90e4a) (w 0x219c45088b91032 0x27cc32e87b509da 0x20c3db828f0612 0x156c118831088fb))))) (q (q (q (q (w 0x253c1ca87a9084a 0x1ee439287830bca 0x2284466856b1212 0x77c01e848710ce) (w 0x11f43aa81590292 0x19743da84ed0416 0x117c147808313e6 0x23243db88b91032)) (q (w 0x2439d83090b2e 0x121657c811a8623 0x1242718709098e 0xf418887950736) (w 0x5240ed81df031e 0x82c23e875502b2 0x117c3da828f09da 0x23243db80830016))) (q (q (w 0x19742b589090b2e 0x1cec45c881913e6 0x1da005c3090012 0x1de25e838b070e) (w 0x1dc487837700f1 0x4ec245818b091e 0x27743fe407796da 0xbfc03b879513da)) (q (w 0x1de245848f0922 0xf4064810b15ad 0x63c3d481e112be 0x12f425f833b06a6) (w 0x185c2cb88c90f72 0x2439d830913e6 0x1db443f857a870f 0x126c55883651706)))) (q (q (q (w 0x1e0c1c384c709be 0x1edc3dc87250f56 0x27cc466856b1212 0xd9618488671142) (w 0x7dc1b283951335 0xd96004873b03ea 0x12244248aa316d1 0x2b6c3fe803d05fe)) (q (w 0xbcc34643878f5a 0x71426384d509be 0xe1c19d84c5097a 0x5241b287950736) (w 0x15ac305890900ee 0x2c0fc86a30612 0x28b203bc0090e76 0x14c411783f507f2))) (q (q (w 0xeda1b2c4d90a66 0x1094216823112ca 0x2141b289f90ab2 0x1ed41478a7509da) (w 0x7dc0fa807708be 0x197446688190016 0x1eac3c189f31172 0x1ee418480830e4a)) (q (w 0x2e004873b0f6e 0x1de1a989ef08f5 0xc1a118c45f0985 0x169c18b86050b56) (w 0x604253818f008e 0x6e40ed81df147e 0x131c27186591192 0x1cec1188149145e)))))) (q (q (q (q (q (w 0x275c23c84a90012 0x1e541cd845f0eda 0x1ea403b84c2808f 0x1ed43b6845f0a7e) (w 0x1ee400585410a76 0x1ed422f89ca8373 0x28ba118c7b90a76 0xbcc09d830789aa)) (q (w 0xe2e22f8b6514de 0x27f4473833b070d 0x129c4f682f30c9a 0x8c41c584910302) (w 0x11c0fc86a30372 0x117c4eb80770f2a 0x15043da87a90eda 0x1ee4005853b0a7e))) (q (q (w 0x210a005c0090e76 0xe8c2de897307ea 0x124c0b884e509c2 0xfd41fc89728373) (w 0x82c55c89e08463 0x211427c89730eda 0x210c27f828f0a0e 0x1e0c0dc81d30462)) (q (w 0x5c418487250f56 0x5543dc87b70926 0x1cec0a98755029a 0xcec56d438b8012) (w 0x139426381d7097a 0x12041c5839b13da 0x2424305883b08fe 0x20c2cb856b0b06)))) (q (q (q (w 0x124c004873b0612 0x2f042fa41d78f6e 0x14cc1fa83f90717 0x7d42a8854f1056) (w 0x19940b884e509be 0x54c240880d0c9a 0x28743d48755062a 0x1eac3c181d70a7e)) (q (w 0x1cec3dc80830e4a 0x1edc3d784930012 0x13941cd81b883af 0x1a244f041b98926) (w 0x210c28389730746 0x8d414c42318462 0xfd41118a2d0eda 0x210c299815906ca))) (q (q (w 0x8c44f683010b7a 0x5343aa81b903a6 0x12040a4815302aa 0x2064450817108fe) (w 0x219c2c189091076 0x1e0c2cb856b1172 0xc2404187250f56 0x124c004873b0f72)) (q (w 0xd4c59241558f6e 0x15043b6853f0f52 0x9b453487548373 0x1204299814902a6) (w 0x1934328880d1032 0x6e43ca839b09ca 0x1ebc24980830a9e 0x6e62a0876d08c6))))) (q (q (q (q (w 0x1d541118b8714d1 0x1382118c14902a6 0x6e63d784930372 0x1d540918a630e11) (w 0x17d41638bc10dd2 0xfd41fc826d05c6 0x15442a7882b0a66 0x1c943d5878309b6)) (q (w 0x15043b687b70926 0x16c426f43018f72 0x5c40dc81f50602 0x1204406864d0cca) (w 0x15043d4876d0462 0x75c23181550a7e 0x20c00587af0926 0x2439d87b70f72))) (q (q (w 0x260421886e88017 0x1e52180c2b1058e 0xc561ca839b1316 0x109421885370f51) (w 0xc545188ab106cb 0x1db40c783010556 0x23344508b990962 0x15ac4f988670c8a)) (q (w 0xc24041853d0992 0x2439d87b70f72 0x1e54188899a862b 0x2c0f983950736) (w 0x2b121dbc3150f62 0x7cc4a58bc5031e 0x232418a87b10016 0x1cec2b589090b2e)))) (q (q (q (w 0x1c2223dc3090012 0xf4024818f090a 0x5640a481df03b6 0x1e5427687550416) (w 0x117c18887b508fa 0x126c26385bd08f6 0xedc27284e3093a 0x1ee404187250f06)) (q (w 0x1ec400581f30f6e 0x24242cb88c9062a 0x20644f9865d0ad6 0xc24004873b1172) (w 0x75c0aa84628623 0xc543d883110f5e 0x117c03b804682ab 0xc543d8800b03e6))) (q (q (w 0x14fc3d4853b0f6a 0x1ee40aa85410eda 0x8c442381b8808f 0x11c3d781d70926) (w 0x14ec2a087b50eda 0x1ec400581f302aa 0x1edc3dc8083062a 0x28ba005c0090e76)) (q (w 0x134410d40478542 0x252c1c340778d06 0x63c35184c50676 0x5240ef81db0086) (w 0x18e403b87950986 0x196432688c911ce 0x21bc004873b008e 0x12ec3db85130f6a))))))) (q (q (q (q (q (q (w 0x1dc51740478016 0x13540e6807880ef 0x2d9417983250656 0x194a0aac491103e) (w 0x27f417981b9894e 0x193447383870676 0x28bc263815513da 0x1dc3ca84c302c2)) (q (w 0x11c0f981f90d46 0x21c4004873b0976 0x2c28987b510de 0x24543b640478f6e) (w 0x76c158818f0326 0x138428f811f0ab2 0x192446484c90abe 0xf4448986750c9a))) (q (q (w 0x1ed443880470f62 0x1cec3db800b0a26 0xa4a03bc7b90012 0x5c41d185ed175e) (w 0x47e33a864d09be 0x47c26e849b177d 0xed4325411f8cea 0x47c09c822d10fe)) (q (w 0x19d4440807703ea 0x191c48988a10c9a 0x1c943d5878307a2 0x157c004873b0612) (w 0x2c28987b510e2 0x11c3d884c90f6e 0x2ebc2cf40778f72 0x232433a80050aae)))) (q (q (q (w 0x2e640c986491226 0x70c4ec41558992 0xb844fb830b122a 0x123433c82dd0506) (w 0x25a20e1c22314d2 0x17941c685af0676 0x88c31181c3090e 0x1e5435181550eda)) (q (w 0xe6c1d284910a3e 0x261427083950746 0x20c3d587831102 0x21c42af80090e76) (w 0x1ed428a851710de 0x13243db800b0a26 0x1dc3dc80470f62 0x63c180891480ef))) (q (q (w 0x23345cc84b10eda 0x20c326864f1226 0x4e20aac7b90992 0x19d408f81c390fe) (w 0x2e6432389131142 0x213208fc1f50992 0x75e1118a6905ba 0x75c0b08b9d11a1)) (q (w 0x47c3b682230c46 0x13240aa888100ee 0x144c3da80470f62 0x2c2af887110de) (w 0x1ee43db80090e76 0x1c943d587830612 0xd6459240098106 0x2600487b28017))))) (q (q (q (q (w 0x1d1a023c2231715 0x174431d807783fa 0x794483804708c6 0x2c7a023c1a90aaa) (w 0x4a43748155858e 0x75e5ca80990d8e 0x1eb4023873b1642 0x86e00482190eda)) (q (w 0xb7c1628b5903d1 0x88c48389150c96 0x15741b282a883d3 0x12c448986750602) (w 0x20c11181e9031e 0x132410c876d0ac6 0x1ecc10d87b103aa 0x5240ac41e98012))) (q (q (w 0x19ec10586331032 0xf2c2ac882d0f5e 0x7a43da8465051e 0x13242b385630106) (w 0x1edc10d87b103aa 0x1cea0acc0090f66 0x1db40ea815903ae 0x220acc0090432)) (q (w 0x21343b641d583aa 0x56415880090432 0x63c38e41d78f72 0x233c2768ae70cc2) (w 0x88c10e87b5051e 0x1ec426481d70416 0x1eb402387b30f6e 0x1db42b385630106)))) (q (q (q (w 0x56415880090432 0xf32023c1d50f72 0x4b429a86a304da 0xa3c27689210cca) (w 0x75c10582230f6a 0x2643638b470f6e 0x754023873b172a 0x1db43dc81590562)) (q (w 0x2410c85630ace 0xf7a023c7ad0106 0x20e2a084c90e3a 0x101a04cc29d0b2d) (w 0x4e20acc8cd0c2e 0x25c2b641d5975e 0x7a61d284e283af 0x86e4028977071d))) (q (q (w 0x25404b82711255 0x784088825e8463 0x28d451d85588223 0x3442b6428f8a82) (w 0x5440a585730527 0xa645638111056e 0x160c2e688c9141a 0xa7610c85410b2e)) (q (w 0x24a20ebc09503ad 0xa860c881510296 0x25c2180c3f908a5 0x16f2185c2190326) (w 0x82c185431183ee 0x116428284ec862b 0x15da1b2c62d0272 0xc2c3d84387808a)))))) (q (q (q (q (q (w 0x10940698158876b 0x9c2db41598a82 0x5621dbc4c512a2 0x150410c80d3117e) (w 0xf361a08a0282b3 0xf460df81c90981 0x1ed2203c1930531 0xd044b7447b8a26)) (q (w 0x140437d447d8a9a 0x14fc3e044858dee 0x14ec3e244ab8a7a 0x1fe421287c6895b) (w 0x130e0d3860e8977 0x156a26dc2ff0919 0x130226ec4250a7e 0x14fc25644e189a2))) (q (q (w 0x14f429d87e8895b 0xcde19b801489cf 0x2c04350839b0d5d 0x1f242a287f68a0b) (w 0x109444344ad895a 0x149e5b187008a47 0x14d628e8153118d 0x165a29bc9030fa9)) (q (w 0x1a922a7c5130a8a 0x1c6a2a8c6b5084a 0x3343e14563967e 0x27243c545678dea) (w 0x27922b6c2e90f0a 0x15043e4459f8416 0x16ae0b08b4e8b4f 0x11be237846b0a61)))) (q (q (q (w 0x16c637085170df1 0x4022e0c20b0c79 0x3c03745d1806e 0x18160bf82688bcb) (w 0x1faa2d3c54d0b4d 0x144c3d14633927e 0xa161428a788c77 0x193e13f821f0c79)) (q (w 0x51c13f80890185 0x29ca13fc7d9050a 0x282c2724285831e 0x17262e4825e8ca3) (w 0x1182329c03100e1 0x8544f24659890e 0x11ec3db46618a36 0xc061cc830088f7))) (q (q (w 0xe663f9853d0fcd 0x12ac3e485490fd9 0x19be11082a88957 0x1f0a33dc16b0319) (w 0x1e82344c7f30a7e 0x1d52346c79f0992 0x1c42351c7af0a3a 0x45238ec7190a2a)) (q (w 0x1e1445a411581ae 0x1f02392c7bb0e4e 0x31239dc7ed084a 0x2f042ef46058c0a) (w 0xbcc46247958416 0x1eae0df81468f53 0x1eb628d85190eb9 0x1fb23d7c15316cd))))) (q (q (q (q (w 0x48c38145438a86 0x48c37947b78dc6 0x1d5a40fc7131037 0x122a415c7c70a2e) (w 0x1faa422c18702f6 0x1c0a423c77d0a96 0x1a4a42bc7130a96 0x1f1a443c123024e)) (q (w 0x1a92448c7eb0a92 0x5945b648b5824e 0x23164e18714917f 0x1a72463c5410eed) (w 0x14f43bf48f1824e 0x2b8c38d49078a96 0x1de40c987e6922b 0x1d9c28b87f89257))) (q (q (w 0x1c4c29e871a927f 0x4f40a0820892a7 0x258e443896292cb 0x25a63b580490e05) (w 0x1c524b7c9850e35 0x25c6381871b088a 0x1de22edc1930bb5 0x7e435049439286)) (q (w 0x2dbc59e49778f42 0x151c330499d83ca 0x169e2d388ac8cc3 0x235a456c475028d) (w 0x1fda4d5cadf0a82 0x1dea4e0c5470a82 0x27064e0877f0a76 0x270e38381270d41)))) (q (q (q (w 0x27663a785170ef9 0x1aa24eec53f0d49 0x277435a49e7824e 0x12440a4848c93bb) (w 0x280c093855093fb 0x15343bd4a098c36 0x151c3e245458a8a 0x1b022a2c5450ede)) (q (w 0x1fc250ec6c90a9a 0x1b3a515c7610a2e 0x1d3a51bc6bf0a3a 0x258251dc7570a9a) (w 0x49c0928691040a 0x49409186b6947f 0x51a531cb33149b 0x152459b4a798fa6))) (q (q (w 0x2a163de814694ff 0x2a3435b812d0d25 0x26c40e2859c951b 0x1b641fe87f8951f) (w 0x2a8e21886f89523 0x1fe255cc20514f1 0x49c5984aa39546 0x1a5409286909577)) (q (w 0x10c3524ac59576 0x7e40ef40438f2e 0x10e3e186a50086 0x2902563c26116d9) (w 0x4a43734ad7884a 0x109436c4ae78d8a 0x154409686c915f3 0x1b4c09486f49603))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c346855c961f 0x4041ee808c9643 0x8141714b2581f6 0x2cc61648adc965b) (w 0x12463c907118d 0x26843894b338322 0x284c13280730292 0x26865ca81d1043e)) (q (w 0x20644fc84d70a61 0xb245424b379172 0x117c4eb4b3f8596 0x139c2a187f693af) (w 0x150e16d8a1289cf 0x2d0e0b080a304d1 0x231e48388c70fd9 0xfc1d281f90889))) (q (q (w 0xb2c0198104920f 0x2d661b4802c96af 0x13e41f387a911a5 0x11d422f83bd04ce) (w 0x9a424383f08f53 0x13d41f3848e890f 0x22264878888891f 0xef427d83d70c6d)) (q (w 0xe441b383a905fa 0x2a6c187804f1312 0x2cec31b43a988f2 0xea4131848f091a) (w 0x19cc1f74263861e 0xc3c54d84f50753 0x1df2469c47913b6 0x1dba59dc7750a2a)))) (q (q (q (w 0x19e25b1c77f084a 0x27da33cc13d0d32 0x32c20a469984fa 0x14543f040cb8862) (w 0xb2c52944158a26 0x2d9628c87f493ef 0x1fba20bc0df082d 0xea25b4c7f3138a)) (q (w 0x1fc21d4c30f1536 0x1fe435987eb120e 0x64c3f64b878efa 0x13cc3e34b898efe) (w 0x1fe420f84251546 0x2a661ab8a989547 0x212448d887514c9 0xc3c54d8a930ce6))) (q (q (w 0x11e41d4487588f2 0x16ae09e85aa8753 0x105620a8b650fc5 0x122248dc21d0c45) (w 0x2da43f84b6588e6 0x1f2c29d88429717 0x1d2c56e88d70e8a 0x2e3610e8a790942)) (q (w 0x2e3e3f785130fe1 0x130231dc63b0f49 0xc3c1f74ba3921e 0x2eae0d684c4974f) (w 0x1e942edc0490bb5 0x211e3be88470fd6 0xed63b6886f0769 0x1dd43ee85db0f39))))) (q (q (q (q (w 0x249e4128926975b 0x2ec63b5854d0f2d 0xfb41f883270809 0x2ede2498926976b) (w 0x214a5ddc1f309c9 0x2c343b74bbf861e 0x150e1038542961b 0x2904041849b02b5)) (q (w 0x56e1cd85411462 0x7cc4d088631309 0x218e5a28aed05c6 0x19d4541851f0ab1) (w 0x101c2ee85d91212 0x19e4171820b0562 0x64c0ad8863040e 0x11e403987130992))) (q (q (w 0x15043868705172a 0x1c6438a839b0e36 0x2d2a0adc8a909d2 0x210c52088250aa6) (w 0x218e1cd85150926 0x1c64431815b0e21 0x1c6c38185410e2a 0x21f20adc125172a)) (q (w 0x220408f487d958e 0x28d4489864d130a 0x56c140887d08aa 0x1c1403987130992) (w 0x1c441cd870d0dfa 0x150438a871910c6 0x4945ca871b0e06 0x282c4be82e282b7)))) (q (q (q (w 0x19942d58531168a 0x9b413a842d0c9a 0x144c4e28a41104a 0x1c440ad8717125e) (w 0x1c541cd871910c6 0x2e545318abb0d2a 0x150437e87050152 0x49438387030e36)) (q (w 0xe220adc12516a2 0x234c13343898782 0x147c0dd497d84c6 0x21fc1d1811f0a0e) (w 0x114c44089810aae 0x244c450864d0cea 0x13242a08a350c8e 0xea40b082628377))) (q (q (w 0x158c0dd845510da 0x1c1438787090712 0x1c6438d870d0dfa 0x6ee03987130e2a) (w 0x16842bd81f50009 0x116c440887f0c5e 0x20c464864d0cea 0x64c0dd8597104a)) (q (w 0x13a403987130992 0x1c3437e8b9504a6 0x1c5438c871b0a82 0x2cdc229400588f2) (w 0x138a0ddc8671142 0x6ec216844f145a 0x2d1424d82e303e6 0x193433285ab0a62)))))) (q (q (q (q (q (w 0x2094136827704ea 0x1c5c4978513138a 0x1bf43828b95000a 0x1c641fe871b0a82) (w 0x298c55d86950e2a 0x2a4092870302b6 0x284c10f8aec800b 0xe442b1891684c7)) (q (w 0x115423f82ff129e 0x1c5418d84d5145e 0xc5433c42758a2a 0xb8c15882750e26) (w 0x22a40278263040e 0x22844c3826d0e2e 0x219c45c8927125e 0x1c4428a84931086))) (q (q (w 0x298c55d8695000a 0x56c38c83fd0e2a 0x2e540e8871b0a82 0x1609287030152) (w 0x56e11182a31099 0x284213ac2db1099 0x2a45318abb058e 0x2a600281250e1e)) (q (w 0x2e544e28b9d0e2d 0x9f4576826d0e36 0x1c641fe80050502 0x195a002c1250152) (w 0x26ca054cb8508c2 0xb24531427787ca 0x1ea405142db92c2 0x28bc10f826709fa)))) (q (q (q (w 0x1b12051c45f12c2 0x1b1c4c2897d0736 0x5240ed85ad0c9a 0x1b440f982650326) (w 0x258405182e3043e 0x1b0436c8b9505b6 0x298c45480050da6 0x745508aae85b7)) (q (w 0x10f4436848b145e 0xc560b0845f1686 0x2e642ac848f0d09 0x176432286750d8e) (w 0x1b4426484070bba 0xb8c10582b1062a 0x584103826904ca 0x298c34888a905b6))) (q (q (w 0x1b643698541024e 0xb6e0028b950d82 0xb8a18dc1c90411 0x193c0dc438993ee) (w 0x13540a3899b05e6 0x6e623a845f121e 0x271c0a389070d51 0x11fe53c8adf11ae)) (q (w 0x1fc43f580cb0df1 0x72c0e482e2891f 0x6e622f8a2f0372 0x20c53984551741) (w 0x2b3c22244d58326 0x27431e88d30a0a 0x1aa41c481f30012 0x1ab435a869d0d5e))))) (q (q (q (q (w 0x6e40938b95110e 0x147e327804689fb 0x190423e455794f2 0x25240f08a850b5e) (w 0x11dc0c984c90092 0x1d1c4e38af50292 0x193c4be8269028e 0x22a42ab8047013a)) (q (w 0x193c3b645578372 0x155e454855715be 0x155c46b864f0f71 0x82c14745579152) (w 0x27cc18586750c82 0x5242ed428f904a 0x25f4134820b0dce 0xac4004809d0c7a))) (q (q (w 0x147c0a3820505c6 0x155c37986e30dde 0x48c0dc88c709fa 0x2dca004c2db172a) (w 0x4ec22f8a2f0d06 0x147e16682e289fb 0x9a42abc09d008d 0x2616d800902c2)) (q (w 0x21fc10884c906c9 0x2ebc2ea8279026e 0x1974298849b093a 0x27cc0dd86650cea) (w 0x144c28089c5104a 0x1b6436986d50dae 0x1b2c35d86c30d82 0xdcc26042db9382)))) (q (q (q (w 0x3ec0828351004e 0x9fc05f882100d2 0x2243ec847b013a 0x121a13fc5ab0942) (w 0x3ec08289ef15d2 0x2fc410806906a2 0x1f5456e82410186 0x11ec289809d0c7a)) (q (w 0x1d1c4568a2e890f 0x16be16482cb0b43 0x15440ef8353159d 0xf7c0a481bb117a) (w 0xf445a785130a02 0x1ac435986b50d3a 0x74410489650d5e 0x17660f989c1172a))) (q (q (w 0x280c19d88b7008d 0xe543d285390f8e 0x186c55184531482 0x9fc41288670c3e) (w 0xb8c4e0877d0fe2 0x9fe45485ab0b5e 0x174c2cd8b330b25 0x14c40bb82790b9e)) (q (w 0x1de43968b690e9a 0x199423785971192 0x1e8a29cc9c1104a 0x29040dd85011316) (w 0x209430f8453072a 0x166c4c587a68b37 0x107c2298a41072a 0x14e4018810501f6))))))) (q (q (q (q (q (q (w 0x9fc24388250c3e 0x7cc4e0822d0112 0xb8c09385d91152 0x1423c82db0b5e) (w 0x242d58253172a 0x144c142894a84ff 0x2b743a384a10292 0x1764454827f169e)) (q (w 0x16bc17181f31382 0x49c5ca80090b56 0xa1632884e284ff 0x2094227842d0c9a) (w 0x51c28981bb045a 0x1bdc36e86e5090a 0x245437a86f90dde 0xb8c0f982050246))) (q (q (w 0x9fc4b185ab1382 0xd92243cb950012 0x282c5d785398422 0x292c2ac849b099e) (w 0x199433a865d0a62 0x10b441289f30c9a 0x12142048513089e 0x1b8c36e86ed0dca)) (q (w 0x245437a86f90dee 0x270424382b10246 0x12a45ca84790012 0x48c37a427f84fe) (w 0xe0c52e84e4890f 0x16d42d6860d0c9a 0x18ec024839b03be 0x11ec5c7809d0752)))) (q (q (q (w 0x1a7426a86ac8753 0xc408245ad8d6a 0x166c19045b5883e 0x2b7a2cdc0890b6a) (w 0x2e242cd89c709aa 0x24ac31985ad1152 0xb8c0f983a914e6 0x2db40a481d11382)) (q (w 0xea609385ab08ca 0x235c264851313e9 0x2b742508a790e8a 0xac416482cb138e) (w 0xb6c2d589c10752 0x2e5400284790012 0xb8a16dc27f04a6 0x20940f98675126a))) (q (q (w 0x121428984c909aa 0x1be437986f70dc6 0xb6c09189150dea 0x244e085ab04fe) (w 0x49c348427f972a 0x81c18a42db800a 0x1416d88a90146 0x7cc22882848147)) (q (w 0x258411682c905c6 0x193409386911152 0x1b5c1fa8513104a 0x2e5405185ab0daa) (w 0x150436186bb04fe 0x1436986c10db2 0x27413440a3949a 0x6e60dc816109fa))))) (q (q (q (q (w 0x18f406180890451 0x6e4114c047013a 0xf4c04741b987e6 0x27431e83ed0186) (w 0x28c0dc8047011f 0x1df2051c27f07e6 0x1db20dcc7f9091e 0x1ecc37487b90196)) (q (w 0x70a047c08f0f62 0x7dc0fa8675175e 0x140426a882513f2 0x1b5426483f90a26) (w 0x1b6436986d10dae 0x1b2c35d86c30d82 0xb8a0e1c8c7172a 0xfcc114431583e6))) (q (q (w 0x242d581c3011e 0x1413f83f30146 0xe940fc84e48013 0x274135408f8926) (w 0x2740b382688147 0xd4c50486a48387 0xf440a342298676 0x284c2d7821f05c6)) (q (w 0x7d426781bc84d7 0x164c0178191056e 0x5b413c85d30b12 0x1a840b8822904d6) (w 0x210c43189090a12 0x249c1ef882510ce 0x1a7424985150a82 0x1a5c35486b30d6a)))) (q (q (q (w 0x49c35586af0d4e 0x7440028b9504a6 0x11a017c00901d6 0x70e0e881bd8386) (w 0xfcc0e185570c09 0x258c00482db005e 0x8240df894a805f 0x1a820e1c5af05c6)) (q (w 0x49c0f085bb0092 0x5240c78023121e 0x4ec5a7843d145e 0x118c4b181c3027a) (w 0x2e544e085971192 0x744004802f082a 0x284c10f8960805f 0xbc426789e08453))) (q (q (w 0x142413c85d30b26 0x199441189270a0e 0x2094326849302e2 0xd64524426b8a2a) (w 0x9ac3648b4704ff 0x81c17182b102b2 0x94c454822902da 0x27cc36186bb0d96)) (q (w 0x1b3c28a85970b06 0xbc636985410dae 0x14cc1fa89cb063d 0x1b5424985011086) (w 0x293417886d308c6 0x209432686650cea 0x1b5c36785410a2a 0x1aec36186c10db2)))))) (q (q (q (q (q (w 0x145ca81d10d96 0x1682178c02f0012 0x1ba18fca13043e 0x247401880791112) (w 0x22a418f800f040e 0x81c28f431f83a2 0x24321d4c13d0276 0xea40de448f86b2)) (q (w 0xbc400481d1063e 0x59c5a741bd805e 0x7401380fa82cf 0x13f61648089087a) (w 0x3c103891d0879 0x118c45484fd02ce 0x25a456c829e8a3f 0x160c0ee85bb0092))) (q (q (w 0x63c011890f1192 0x7cc4a58a2f0b2e 0x82c0a0823f05c6 0x147c1d48a1302ce) (w 0x6f44e08463082a 0x245ca81d105e2 0x163c147402f805e 0x14540b3c4c9040e)) (q (w 0x22a436b86d30452 0x231c5ca81d105b6 0xbc36886d90d82 0x6f600480050d9e) (w 0x146422b80830da5 0x64c52681bd0daa 0x1b0436c86d10d9e 0x6f6004802f000a)))) (q (q (q (w 0x1f943ee89070d55 0xeba114c7df0eea 0x1ad435686af0992 0x1934147c127047f) (w 0x7cc1148515104a 0x11fc5c382cb05c6 0x231c0e88a13043e 0x1a7418586ac853f)) (q (w 0x19340f9828e85b7 0xb6a147c515104a 0xa3c17182b1024e 0x19e45c3820b0a2a) (w 0x8a6463829f0452 0x19341588315075d 0x132428a88250616 0x271c56f88d70f96))) (q (q (w 0x87c250814714f2 0x231c0e88a130416 0x2eb428a8846851f 0x21bc04e82690292) (w 0x1dd418587dc853f 0x1df418587ea85b7 0xbfc3fd83b485e3 0x9ac1c187c107e6)) (q (w 0x1cac3e6879f01a6 0xa6c3f6878b0fce 0x160c433860d0616 0x231c17882db0b2e) (w 0x1ddc2498a3084d7 0xbc4135877f0ef2 0x13c1ca829f05b6 0xac40378079007a))))) (q (q (q (q (w 0x19e4171820b0062 0xa3c0b6800f040e 0x2e5412982291152 0xbc4638009000a) (w 0x9ae4b18229837a 0x1f943ee80cb0de1 0x1b8a065c7df0eea 0x145409186f30616)) (q (w 0x81417182b10196 0x284c105828f0372 0x744114826b0752 0xbc4638009172a) (w 0x28e0518046805f 0x1fbc3f3874d1595 0x28e0e880a28197 0x2601781bd0012))) (q (q (w 0x2b3c384809d11f9 0x1a541d28971007a 0x1c543878b95118a 0x9a40b08146805f) (w 0x22a4384809d0c9e 0x1435c870f005e 0xbe00480730e26 0x160c20385c10e11)) (q (w 0xae438a89810d02 0x1c4c01786db0862 0x1435c8b9500e6 0x24381871b0a82) (w 0x1c2c14b895e805f 0x52419d835314e6 0x11545a783d109da 0x259418d8209096e)))) (q (q (q (w 0x22f449781d10386 0x219c30d83df0c16 0x135438989f30cba 0x1c5438b87190a26) (w 0x7cc381871b0a82 0xbc2d58b4505c6 0x17c2039c009172a 0xc407d81050bce)) (q (w 0x22a4576808909fa 0x1c5426a871300e6 0x1c64171851303e6 0x1435c8b95168a) (w 0x1c5c381871b0a82 0x1ce01785ab0012 0x1b6c21882b90c85 0x2e54017871700e6))) (q (q (w 0xbe00487030e36 0xc7c13181670e25 0x1c5404786951152 0x1c6428a88250c9a) (w 0x1435c8b9503a2 0x1c44381871b0a82 0x1c2a039c009005e 0x82c17185f9091e)) (q (w 0xea41318a13040a 0x23c4c086950e26 0x165c32686750b06 0x1c5438c8515104a) (w 0x1cc36d84310572 0x1c6c2a08b9503a2 0x2401787110e06 0x1405186b880e7)))))))) (q (q (q (q (w 0x26004802f00e6 0x220443f811f0895 0x244c464864d0cea 0x64c2648b990c92) (w 0x21f422a845f0da2 0x1b2c5ca825308f2 0x6c436b86c30d76 0x1504140827d12c2)) (q (w 0xa0c36986c10db2 0x32017c0050012 0x7dc0bc81df0006 0x14242c38139029a) (w 0x5c429985950bda 0x23241fa83f9011e 0x22e4493864d0cca 0x145424988250b2e))) (q (q (w 0x2e54369802f0d9e 0x1b0c35d86cb04da 0x9f44b081b10dae 0x1b0436c85410502) (w 0xe00280090506 0x15645d785391459 0x209433a85010812 0x150428989f30cba)) (q (w 0x4e45168524801b 0x21fc264800c805f 0x124c24e802f056a 0xfe433286750a66) (w 0x1b4c4e2882507ea 0xc36a85130a02 0x1aec365826d172a 0x25840d886d70d86)))) (q (q (w 0x1b642a0828104fa 0x1400482830d82 0x2626489f88007 0x3616382751655) (w 0xa0c3ec86f90d66 0x1ce2a18b2a805f 0x48c093802f0dad 0x2132017c003000a)) (q (w 0x1cc34840a38446 0x14ec412864d011e 0x74416380a30daa 0x14543668003172a) (w 0x1ce00286d30d9e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(1,837770146608824367),(2,824245599536013337),(4,2535603293493636268002731140808766),(5,129208053096635),(6,8412557571909225783441),(23,6752219965695826714655),(33,747781677786245809525953519654),(35,214),(40,96217938968721),(57,38219037295317215994628672758534094895),(59,1022416083339305128),(61,95663820357678),(65,309520677302469799986300674090),(71,13577348635934461386769),(76,302093036365578560659641417754),(81,133603280773303),(84,73450729890642175456633005),(101,7505090787056794178923759617761330),(129,1058466322915647630),(134,815237854552817804),(136,422000315732282429689130034912578196725787),(138,87421711728785),(154,194621209395299),(156,14905419600110310195234),(167,13208413748962376736809),(170,12550660253),(172,8458542304514273436594186966491167),(173,1094477526070444062),(180,1035927981665935528),(184,1657393389933232205),(185,1058470170870636714),(193,12416573609),(202,1342104577880981547),(203,1342130966160048171),(204,6126025544605040431963892701560870),(221,20771662187728113116807948509509255230),(227,842269349196808334),(234,2535548816574497813501294384840738),(235,14351864157160289329175),(242,12550848575),(244,1657386792527462417),(268,516155),(269,995409330659524750),(280,20106601840632532152688240744504483863),(283,14905496164052754554914),(285,127243722429311588778786836),(287,111229809129357253850562576),(290,102816753819802),(293,66498705311953524133896332),(294,16443408573),(298,126452159619177),(301,114852565094406983399596124),(315,119310837670039),(319,1094503916765896861),(322,61147023406922231373257586619848196130),(328,2434149150677748454006948261855266),(329,117570471193471488694116358),(334,1393957204802607286540847644049235681617395743),(336,2028404386284037923464322595741730),(337,103916399476766),(338,10603716638),(359,113813078007967),(360,109412288162616967747461162),(361,128104380170377),(384,12987052815129657335881),(386,1468216364308684806),(387,129207784538284),(388,95),(389,302093036845338021764165681199),(392,20771641895413477735140884063891873826),(397,1067450430144184464),(400,846763051944411281),(404,128107534688406),(409,1094503917571219657),(411,128104380104841),(417,8966104026902922125513),(418,32039412254177977467813894),(419,1486246157188956235),(420,103916332564659),(434,36907042146544928874387534636901618156846339915810),(443,15906209933),(447,100949253964441708053258310),(451,122406174417886809864421391),(452,1026921881922764957),(453,20106601885204116591857456178595725346),(459,13577366650333038239821),(460,15704481904),(463,8929151952371149840465),(470,14027440272),(471,13577348635934797389872),(475,8670996659618042208458),(476,1522279351851835410),(485,127008761110703),(486,104576031414278396255363103),(488,129206173704365),(492,977391082450165909),(495,1909594969401442363),(496,8412692696942356586638),(501,972895731106103367),(516,37783396492988639789695036),(522,16242229367),(523,990912328639266973),(541,14832844956),(542,129207784276138),(543,279805883901564223847603159054),(546,2535581007247054731934273276076046),(548,12765709898993713274909),(556,194620672491619),(557,194621209362531),(558,1089997561312190569),(560,15705358563),(561,16242229475),(562,16242262243),(564,16443482301),(567,1693419988264460376),(573,16242098295),(574,109411771653779054783848495),(578,1089956879851757596),(579,10469900319),(588,1026942225236975816),(591,118207567044679),(592,98967590600824),(594,15638249672),(595,15638003880),(597,15705260155),(598,16242131067),(605,14630715485),(609,103366643802269),(613,114852565098911132379742253),(617,15906717868),(621,127558852329543),(622,1711436585662898236),(624,1058458625931321514),(627,16242262139),(629,40378910950396946238214569407233359898),(633,129207382007965),(641,972895731106570441),(642,13825605713),(645,102265185591326),(646,16443654356),(647,16443654324),(648,16443408564),(656,827042477460491789297842208840),(657,37783285817027797092646972),(659,7600878300365559554063),(666,302088502893755003050719043598),(667,15369650290),(674,133055538217083),(679,15938531878468192002110),(680,119856431865872),(682,129207784399023),(683,12282175639),(688,8523422700980582056135),(689,119857371389982),(690,13356465093558519021610),(691,981870488190181403),(693,1909593320134000702),(694,70730203759347282951561278),(695,1058472370632253582),(696,1769950939722170374),(697,14315123789751604543522),(698,2312442300355490579888528234397714),(699,1823994135250616326),(700,1842008533760098310),(701,15089887040847405711394),(702,13960339627),(703,2941239),(704,3514655),(705,3547451),(706,2535581007247571375893920432644156),(709,13892837530),(710,3547423),(712,4929066278124627217336800972865562),(714,14499591248083033849922),(715,1945622117152964670),(716,11745353882),(718,1094504467595583690),(719,54103931964785077801934874),(721,3187043),(722,3186987),(723,14631256187),(724,3350827),(728,100066028085276),(729,1364657765222170686),(731,8412701699742960402574),(733,129206576603278),(734,2535600817311215543840439949131810),(735,98967925784622),(737,14647165200672710262850),(738,3383607),(739,2474746143630839399212046044315670),(740,2393477854420343402980660031438862),(742,3547447),(744,8117414164280441520273),(747,3350841),(751,302093036365578558460349792278),(752,247606446115881701997610811420),(754,6494015106405159256204),(756,2474753588801790799518925116874774),(757,11745353885),(758,14942313105852063088706),(759,133055538471123),(760,133056746512539),(761,2842959),(762,15052993570294320398402),(765,2454431560583041301546289728946210),(767,3187019),(769,113810125013137),(771,2535603293493525560509543353925680),(772,2941263),(773,3481935),(774,3514703),(775,103366643761309),(777,1044962121573015718),(778,1855534729697886288),(779,3416411),(781,3514715),(782,896305464665092210984210620443),(785,102816619602098),(786,129204428857486),(787,1616854393935183942),(788,100067236364351),(789,133605831188693),(792,302093036365713685692436430874),(794,102816283861146),(795,1040450275608510671),(796,133606502392039),(798,968375087236792473),(799,13909394530112350470186),(800,3416427),(802,3481963),(805,133605830852786),(807,1094492919233421465),(809,936835043887792264),(810,896342341883292443312474710090),(812,128658095792295),(813,1026942225639629000),(814,3416435),(815,3449203),(816,4243174508307478405146),(817,10671472667),(819,129207784308911),(820,8412710711340798935190),(821,10670530575),(822,13356357034106503921771),(823,1094478076094881946),(824,1634873742864400446),(825,1040456873416532166),(827,13208413754460270772294),(828,1094503364593860777),(829,574473698252265859756737241224),(831,96768768712849),(835,309521886338996906153726410832),(836,14630740080),(837,34760565381074805980643366),(838,1053955570891857998),(839,990878240020267151),(844,1094476426558980268),(849,126458199982199),(910,126454441369630),(914,539769061058762446553242501160),(924,73450729886136926427553966),(925,128657491050589),(927,124806986391724),(929,16242221173),(930,1089970077414260853),(931,124806650757288),(933,8412557571359201657000),(934,133049028092016),(970,4560746055547409223849978961987116240069738518),(981,1026919682966642856),(982,126456051982451),(983,886400735683243987683269599279),(987,102265185861690),(1021,1094495120471548102),(1022,1504264403250921542),(1023,1612353544764842051),(1024,1612353544764842019),(1025,125359158403281),(1026,113813011112078),(1027,118761685925959),(1028,34458075586179676921987090),(1029,91276186993368266130579473),(1030,3383655),(1031,14832607381),(1032,126454038577241),(1033,8486186887577791701081),(1034,10201464921),(1035,1067478470241165512),(1036,3449209),(1037,128653330300959),(1038,20106926480521241346459497879342301232),(1039,128653464928362),(1040,1026940026482163865),(1041,13872496542763753201752),(1042,1860053724232925246),(1043,1035946125889749142),(1044,1026919682832416934),(1045,119858982215770),(1046,309520677413186298723403530290),(1047,302093943945630200243102924856),(1048,13208620922791976034402),(1049,10671579286),(1050,118208171548814),(1051,126453501706321),(1052,86871082934302),(1053,3481959),(1054,981884784928833599),(1055,302093943945630205741063716920),(1056,14352080331592878678034),(1057,302093943871829718097587798078),(1058,127008761061545),(1060,1040456873416392902),(1061,819723859510845494),(1062,12617998514),(1063,1094495670428688586),(1064,1026940026280878283),(1065,8412692695292820635790),(1066,6899906535768877908119),(1067,1053944577990287390),(1068,302093943761104212710314721328),(1069,1040449725382910150),(1070,1026937277300465809),(1071,584376615431939793531317059724),(1072,91277699689437103546294314),(1073,2535603294400219907206117262483518),(1074,119857237327965),(1075,1927607718643482686),(1076,8412670174545569169553),(1077,114363102445713),(1078,1040455773166624934),(1080,14362787959),(1081,15436529783),(1082,8929264587448589607080),(1083,8412701700842472407194),(1084,91277847263391892245962766),(1085,747772005199160331514836926478),(1087,14020088512500382261301),(1088,13577348635934796931113),(1089,118211527385238),(1090,8966135553749580988598),(1091,10470162463),(1093,129758144102575),(1094,102266998014131),(1095,7490080713748104462364),(1096,128657491189880),(1097,125356742115481),(1098,118208171557017),(1099,133051511119902),(1100,113811266068650),(1101,113811198828698),(1102,87420771991598),(1103,133605361377451),(1104,3514721),(1105,6287839149721816348717595582750742),(1106,2744623),(1107,3449143),(1108,101166680875153),(1109,3383643),(1111,3416379),(1112,86322065391674),(1113,3121499),(1114,119856431841311),(1115,1040449725382910154),(1116,1891578921624518718),(1117,8523413693780991590574),(1118,3481903),(1119,1040455770951762088),(1120,2028466290842674116885172300431366),(1121,113261912449102),(1122,711647909250457630),(1123,15704998011),(1124,3547439),(1125,129206509420686),(1126,3416445),(1127,125356406612143),(1128,117659825176744),(1130,14315123807345938333762),(1131,98967590600828),(1132,100066162303006),(1133,16309330098),(1134,129758144315567),(1135,10671538319),(1136,12282224793),(1137,14429905055),(1138,827009236169668783868652159055),(1139,3383631),(1140,120956950651028),(1141,13960339654),(1142,113643491687329515422146616),(1143,10671595662),(1144,102264245534751),(1145,108203325499062034197168166),(1146,1094498968359354550),(1147,1035927981598662798),(1148,8633787858466026315806),(1149,1094501713648107550),(1150,8523422700980246069390),(1151,1058470170803527855),(1152,8080597228530393317516),(1153,16309330130),(1154,113812004274351),(1156,3481969),(1157,104576695564619044209549341),(1158,129206173802669),(1159,15906513068),(1160,14295900304),(1161,3383659),(1162,10604478588),(1164,101717040799896),(1165,12550856885),(1166,96768500048008),(1167,1040418382992457758),(1168,3383667),(1169,1400991),(1170,1058449279075877039),(1171,302093943945576157047574478904),(1172,2028404386284037923462673126932486),(1173,1053944574902657067),(1174,108203214751035348977377327),(1175,86869271273502),(1176,1040418383730794526),(1177,10671570967),(1179,119308287082633),(1180,120407194837134),(1181,20771641892938202267211529747220021296),(1182,916113412504594915006008148018),(1183,12214829175),(1184,103366643802266),(1185,837748699420827695),(1186,100065759191064),(1187,3121467),(1188,1099011914909573335),(1189,129207784317098),(1190,15772434587),(1191,1058466322848465038),(1192,15772434575),(1193,128653464657950),(1194,968388282986971311),(1195,1657386792259026961),(1196,309520677302469797786337919024),(1197,129204361674911),(1198,916112505662629218849355423799),(1199,1558314196654440474),(1200,810742502202212376),(1201,10604478608),(1203,13893157023),(1205,1040455772025569454),(1206,96218677321870),(1207,111227005084638763425333278),(1209,30226244894692669781499910),(1210,4612217493216700219454),(1211,927820693310414895),(1212,120410617757883),(1213,927808051544481870),(1215,7416487435123968778406),(1216,14020088508102268911676),(1217,1094495120404332698),(1218,13577366650333239574576),(1219,3449191),(1220,1040449725315760270),(1221,13960339611),(1222,11812593823),(1223,1026942225639637192),(1224,990912328102273181),(1225,111612242813070),(1226,10671595665),(1227,14698143886),(1228,1094495120403980442),(1230,100067235840063),(1231,13624402062),(1233,129204361674894),(1234,833245655187161224),(1235,8633787863964255625246),(1236,95118293155988),(1237,837768498281513083),(1238,1094503914618151066),(1239,102815948423322),(1240,1094503917571096746),(1242,1094495120471548054),(1243,1058470169863979178),(1244,8486475169637500305608),(1245,1058466322915647686),(1246,96218677125262),(1247,8966144560948835467414),(1248,16241868923),(1249,113260302041166),(1250,37783396492988639521259576),(1251,1053941280395296874),(1252,35667259696244533498601534),(1254,127007620407462),(1255,14765744338),(1256,13356005721448725102666),(1257,7674741834561635860620),(1258,1094473677444317352),(1259,1094503917570973879),(1260,102266796171322),(1261,1040449725517127830),(1262,119856432111632),(1263,1099011914909311159),(1264,1657386792527913033),(1265,12214329375),(1266,36876591353218939564212250),(1267,15369109535),(1268,133604757151925),(1269,95667175669791),(1270,1657386792527921231),(1271,129207784677578),(1272,95667712540703),(1273,1873564523115036734),(1275,125357010518173),(1276,309521886412797393246775640126),(1277,12215107647),(1278,127006881423399),(1279,1058470171944542412),(1280,126035018231867612016033842),(1281,12765561280205473407007),(1282,118209782210702),(1283,1058448728716075162),(1285,2535600816102142132265419658395682),(1286,302093036365578560109281624090),(1287,1058466323519676623),(1289,8486331036855090659496),(1290,130870573684138420438614038),(1291,15237528575472394813499),(1292,102816485294234),(1293,819754099772031030),(1294,981886983549706264),(1295,2535603293493636268002731140563004),(1296,113812742299790),(1297,133605831114962),(1298,12215058486),(1299,12550660246),(1300,8486475169637231820950),(1301,12214788208),(1302,2535581007851665260734022372622370),(1303,15839617250),(1304,309520677302469803284835729470),(1305,13577366650333239771216),(1306,13355929156955920621615),(1307,1035927980054863896),(1308,7708226811039982191973114514636845),(1309,981886985562972214),(1310,127558852821031),(1311,810745250981281823),(1312,36876591438804926616690750),(1313,972895731106177177),(1314,930968692939112474409955991640),(1315,8929206035155875692742),(1317,931042135182654066981213962281),(1318,10470227999),(1319,111834013685666696307564594),(1320,104579868620789547803574363),(1321,1026924630433398941),(1322,14020088512500852293692),(1323,9039940540592490430638),(1324,129205234262173),(1325,1089973926376063130),(1327,52177148344206597112451215731802472507),(1328,129205167038618),(1329,10604478616),(1330,8929264583050610270409),(1331,127006881423459),(1332,1094477526137757862),(1333,120406858768467),(1334,1026942225773822109),(1335,8560329705972183711912),(1336,6774859662702258768415708425093199),(1337,302093036365578554061766344742),(1338,302093037177474011576182390846),(1339,1094503917571219669),(1340,98967590600816),(1341,37783101309060160976257103),(1342,130306826453197),(1343,104576031423286146071388186),(1344,93696104969681552993083430),(1345,13577366650333239771215),(1346,981883686357368922),(1347,6494033123002691993736),(1348,9003105606939157643476),(1349,73450729886136926427529384),(1350,10470228112),(1351,1094503917571096749),(1352,10201563225),(1353,1044962122311327951),(1354,12214255633),(1355,113813011087535),(1356,129206509420689),(1357,125908511481958),(1358,127008023118031),(1359,8412701696994047139994),(1362,1035927981598785678),(1363,1044962121573064870),(1364,100065759117343),(1365,12214255646),(1366,851280396406726710),(1368,63145469517485875874361892038515589200),(1369,1040428282691272873),(1370,101716369547318),(1371,13060772240176380764199),(1372,810745250981224560),(1373,10604445713),(1374,113643639274794003626524728),(1375,1040450275608436886),(1376,128108541436054),(1377,120410080493661),(1378,10604445840),(1380,133053592060083),(1382,129207784546474),(1383,927828394320977935),(1384,13577312602188029493265),(1385,102266796490815),(1386,7674768869354344947848),(1387,309521886412783873101641932862),(1389,1504264403250921486),(1390,1089970077414260850),(1391,837768498281513018),(1392,96768768688283),(1393,10469998623),(1394,102264245534749),(1395,113260167888974),(1396,133055739748507),(1397,465521978694990563564387024926),(1398,810742502202261534),(1399,20771662187728113116816957907787022386),(1400,8486322025807343861928),(1401,129207314825403),(1403,1094503917638443174),(1404,83569125580824),(1405,7969898747490334834833),(1406,114910240571529),(1407,121510666354899),(1408,119856969154653),(1409,14631010397),(1410,102265051611194),(1411,85772108242972),(1412,119856968712281),(1413,6863008549519725232191),(1414,981886983817895994),(1415,10470228080),(1416,12550660238),(1417,12550791327),(1418,8929070911222122463386),(1419,981884786002575423),(1420,1089984367642452046),(1421,1089950282781990928),(1422,8929205985121787617370),(1423,12617998495),(1424,114856586867424867289514044),(1425,1094495120403939471),(1426,6936786505969716887692),(1427,7969961829223346978968),(1428,69823878640316744065187990),(1429,102816686669981),(1430,103366442459281),(1431,102816149790865),(1432,8929075406574271570034),(1434,8486430115490425069607),(1436,990912328639144093),(1437,126456320417850),(1438,102266259095598),(1439,981888633891168346),(1440,8523233530552564129959),(1442,851272699154243614),(1444,1053910488633172043),(1446,11812593830),(1449,86871619870750),(1450,1058472916629209118),(1451,120957890175124),(1452,8154384211972057055372),(1453,981870484633411611),(1454,819754100107386934),(1455,1058460825156141226),(1456,7969822201690302128264),(1457,119859250438202),(1458,127008962789574),(1459,108203214805083494590242854),(1461,11812593819),(1462,127008760987814),(1463,102266795712559),(1464,247605237042488134778759692312),(1466,128655343706227),(1467,8633913996085943459883),(1468,711654509138894875),(1469,69518842685763405895426071),(1470,12987052815129657344025),(1471,1035926881885814886),(1472,1906744597028558015456429025345550),(1473,15053106169082238533698),(1477,8928728586516641071160),(1478,40213812289747434693226353427504365630),(1480,16443654361),(1481,65894279435247594815783057),(1482,10603716655),(1483,6125867125761139547940346212507662),(1484,109412398870107956040917039),(1485,56826413437437686773571754),(1486,133603213631661),(1487,113261912113215),(1489,1058460824954568874),(1490,846763051944345693),(1491,1040450275608486038),(1492,227057339383870),(1493,129207784521915),(1495,14942425704639981224002),(1496,981897980947685454),(1497,129207784399017),(1498,968390482211307670),(1499,2474753588802491960462753829208120),(1500,127005875372207),(1501,1657421977235554384),(1502,222109000056931),(1503,69823878775441777262977166),(1504,123617129618052973334986786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109413088b10551 0x1b44232800916da 0x14ec369828d14b2 0x140441f411f8daa) (w 0x53605486d50a76 0x59e52682c70145 0x144c0068281023d 0x1b340b386d50a02)) (q (w 0xb1c09386910db2 0x5344b0411f949a 0x1cc136827d0502 0x47c36785150926) (w 0x1b6452682c70da6 0xbc0018005172a 0x192c5ce874680e7 0x88c4eb86790c46))) (q (q (w 0x53606e89ae823f 0x27459481678342 0xa0c289847b0faa 0x3740188ba482f3) (w 0x1d1453c89c70012 0x6e6273820911ae 0x5860b081870915 0xb8c0dc81bf0299)) (q (w 0x5840e8891b058e 0xb8c0bc8a5908ca 0x235a0a6c283058e 0x5e656e81618a76) (w 0x8220dcc6ef028d 0x26120dec94b0346 0xb1459641c3906e 0x98e010806e8453)))) (q (q (q (w 0x2cac4d688870036 0x2a2c39c846102fe 0x29a448d811f0c96 0x6f208fc2830446) (w 0x118c355823f1766 0x7cc412864d029a 0x1ac459585130a76 0xa0c5ca89630d6a)) (q (w 0xbc039811f024e 0x2ca20dec1d10006 0x2e540a686ef0aae 0x744017811f0246) (w 0x1cc14181bd0452 0x19345dd414d8006 0x114441284931656 0x5e453c87cb0dde))) (q (q (w 0x284c10e874b171a 0x10540018229172a 0xac450f417983a2 0x1bcc48a84850dea) (w 0x2ecc59582e309ce 0x118c20a8179040e 0x48c08f81bd029a 0x74401780730506)) (q (w 0x1fc2017c003172a 0xaaa039c6b303d2 0x131c51781ad0be2 0x181c326871309c6) (w 0x1c641d28513104a 0x1a541518715118a 0x1c5c38d853b172a 0x47e017800302b6))))) (q (q (q (q (w 0xb8c103891b15d9 0x47c14182290546 0x14001802f0d72 0x1606b858a8007) (w 0x11a017c0d70231 0xc017811f813e 0x864582414d951a 0x5e6025899682b7)) (q (w 0x28120dec04b133d 0x290457341e98096 0x7a40234229961e 0xc470814d0006) (w 0x1d41988016829b 0x62c169401780de 0x7360e6837683d3 0x19fa11bc12f046d))) (q (q (w 0x81c55c41ff83fe 0x9d610c829a84d7 0x21e2147c2190531 0x1f2c46742998432) (w 0xa7e28d8a808537 0x285a169c44706fd 0x11ac14842db8432 0xbc610c84448523)) (q (w 0xa82185c54b0615 0xb5429a42a18266 0xc7e10c8a0c862b 0x24a2198c219172d) (w 0x86404c43778266 0xdfe16a85c88133 0x32a0b4c13b02d1 0x86452f40cb8a2a)))) (q (q (q (w 0x44616c81108753 0x56216cc51306c9 0x15a44ce41598882 0xc06221830086cb) (w 0x148a1dac44714fd 0xe6406544078882 0x51a065c7f10fbe 0x7e435641c5838a)) (q (w 0x952220c1931256 0x1bd212ac927138a 0x1282221c7150242 0xb8a222c2c50586) (w 0x72c21e44478592 0x1f4c49d87ca8897 0x1d2c3a187db0faa 0x11ae3a587cf0416))) (q (q (w 0x11ee26484570c7d 0x956493825508b9 0x117616281a90879 0x15742ac842b0909) (w 0x2e2a23fc559163a 0x20c4132425584aa 0x1216326820b101a 0x1aaa221c4430da5)) (q (w 0x11fa247c7df03f2 0x11fe26489811586 0xe7c28084571059 0xe7e264849309be) (w 0x13bc3df83b312f1 0x1e7437885011216 0x2484484839f0fc2 0x11fc33a867d1156)))))) (q (q (q (q (q (w 0x11fe09286d6873f 0x1d14299849316fd 0xeba24ec41514f2 0x124c264881d090a) (w 0x1ddc3ba850108ae 0x8643bf877b0ef2 0x12de2fe8304890b 0x14cc272831109bd)) (q (w 0xc4624987ff1002 0x2a4c436818110e9 0x1c44152884289ab 0x1c4a27ec7150e32) (w 0x15343df451990f6 0x344f5451f8eea 0x3647186ff0e82 0x1b7c006828313e1))) (q (q (w 0x53447186ff0246 0x81c171400d808e 0x340a68b3c8a47 0x1d2c23587d8801b) (w 0x11740d489b688d7 0x2d3457088548353 0x78c153445d834e 0x11ec24e41e384ca)) (q (w 0x29e44e38b7f11ae 0x63c0cd8add0942 0xb7449284e71736 0x9b413e82e10502) (w 0xb0c16289d488f7 0x88c534815d109a 0xb740548698893b 0x2562054c223093a)))) (q (q (q (w 0x1f6c3e987cf074a 0x6a43a586a908d6 0x7f4101820103c6 0x2a420a846303e6) (w 0x82c1cf41e385c6 0x111453c89c711ae 0x2b840ae8267004a 0x24145a6845d03da)) (q (w 0xb141518b2f034e 0xac416f82c70586 0x6a447184e703c6 0x2a4023841508c6) (w 0x2a423d41a9801a 0x233a054c00d0352 0x58c1328bb9043a 0x1cfc0cd8b9a8353))) (q (q (w 0x11c40d482e105ba 0x2a600680a90796 0x105410c84850ef9 0x1fac26480728337) (w 0x2aec34840738ff2 0x1cc3f841a9824a 0x2d4c44b84fc80e7 0x124c4ab823e83c7)) (q (w 0x1f940e187dc843b 0x24240658073043a 0x66c4f9856b0cba 0x252a039c4151382) (w 0x7cc10580730356 0x6a40f1407388c6 0x11c47180730c7a 0x3410180a91382))))) (q (q (q (q (w 0x1aa4484895680e7 0x29e40a3849307be 0x2b7c2df829b0942 0x7f40f981d1043e) (w 0x1282065c2010406 0x87c065829b0a2a 0x16ea065c20103fa 0x2b120cdc3571746)) (q (w 0x11c47180cb0c7a 0x2a4006820300e6 0x279c0a3407385c6 0x2c8a065c15d168a) (w 0x6a644f81ed15c2 0xb2404e80cb04d1 0x238c4b18ac50596 0x32e039800d008e))) (q (q (w 0x231c0e1c04d0c49 0x5c564863c83c7 0x57402681ed003a 0x26210ec2df169a) (w 0x2b7c542851501a6 0x193c2508b7f15da 0x7b40c7801d002e 0x78c0ff804d0352)) (q (w 0x238c5a6815d043a 0xac416f80cb008e 0x5e054800d00e6 0x6401080fb12c5) (w 0xb7c10189a312b6 0x233c10f84650482 0xf2c1328bb908e2 0x5e00b800d02c6)))) (q (q (q (w 0x199436a84931579 0xff44088a91102a 0x1ce20a8255104a 0x32e36081250e05) (w 0x2704039821911c6 0x5c141826d0152 0x7fc5624073808e 0x2d344c682610d32)) (q (w 0x5c14182e1001a 0x4b4359407380e6 0x12840ff82830dae 0xa0413e800d00e6) (w 0xb845dc4073802e 0x5e00b800d00e6 0x13041c781c9121d 0x6ac1ab805b03da))) (q (q (w 0x2a611a8a2c80e7 0xebc27283a30b79 0x124c3ff88011086 0x22e44c388250c9a) (w 0x6a61cd82d282bb 0x7260618937017d 0x78e3bc854d0f85 0xb4a0ffc01100e1)) (q (w 0x252c333421d8be6 0xc64241423f8356 0x986315843684ab 0x114c4af835f0bf5) (w 0x187c30b85090a0e 0x20944f9882f124e 0x1072132c4250a2a 0x2d94339426787ce))))))) (q (q (q (q (q (q (w 0x288c24c89ee84d3 0x26c028427d8c56 0xa061df89ce80a3 0x20d2141c5610ff5) (w 0x2a9214dc09b11be 0xc941f4435f834e 0x7360e684c0864b 0xed21cfc5170ebd)) (q (w 0xda41ad421d843a 0x1c1c4e4871286b7 0x34c20643bf8e16 0x27c51443cb8612) (w 0x876069821c813f 0x2cf401e897705e1 0x26542cc88ef0a0a 0xc243cf87a101ae))) (q (q (w 0x27cc4c08a2a85e3 0xc2445586170cea 0xed414a8980882b 0x191430d86750966) (w 0x8641ef8867104a 0xba222c3090992 0xe7c3f5402f8136 0x11761038078873f)) (q (w 0x11ae3e183cd0e29 0x22ac1a0861d0769 0x167c275447b9226 0x23d2242c3090432) (w 0x27cc1d986410aca 0xbcc17a8436893b 0x86424e897489d7 0x78224ec309051a)))) (q (q (q (w 0xc240a9851d0b66 0x117c1b9826089fb 0xd0422242618c72 0x14961848584888b) (w 0xfa447382ff05a5 0x14944c083b30cea 0x14d6515839f0736 0x23641cf84150799)) (q (w 0x33c24243cd8432 0xa3417840cf8572 0x80c44682e285e3 0x105614681270d42) (w 0x105410f81631051 0x28d40418b3d031e 0x13dc27d845508c2 0xbc438383cb0766))) (q (q (w 0x2c844fc82b109fe 0x1e6c34687a10f3e 0x23343208617051a 0x58e184821913e6) (w 0xa5c36980910bd1 0xecc24e8a4307da 0x27241da87f10ec2 0x27cc30b8341088a)) (q (w 0x2392178c3090432 0x2df436888350136 0xbc43f387eb0736 0x219c450860d002e) (w 0x11aa178c3090432 0x1240cb4415888a 0x1fc2d4831f0226 0xadc40485f5010a))))) (q (q (q (q (w 0xf2c0ac83f5067a 0x290418080d31406 0x1f343f387eb0e26 0x58c2b682f1082a) (w 0x16342c186171142 0x13a42cb89f310ce 0xc2414685a70432 0xc2400b88c280ff)) (q (w 0x2ac43988290810b 0x137c4c2832302ea 0x187c326867508a6 0xe6c23c84c908f6) (w 0x28ac1cf82b5056e 0xc2400b853510e6 0x107c21d807f010a 0x28c203fc28d0b4e))) (q (q (w 0xe6c52080090a52 0x5c41540858612 0x1f0c3e387c1010a 0x86420f807f0f2e) (w 0x1fe184828d0b4e 0x13020abc15711e5 0xecc205833b1246 0x8644f986171372)) (q (w 0xc0c0ab41638612 0x218c18083f51182 0x1c4438386fd0e02 0xdcc0b187150e1a) (w 0x1034205843701aa 0x26e41d983cf0796 0x185c275841f002e 0x261c43388a113e6)))) (q (q (q (w 0x169c03f82611172 0x55e1848219051a 0xfdc1fd83031181 0x26c01e86d70706) (w 0x32406a8a710236 0xf2c206840b0e32 0x1f5c39889b90766 0x290418487e30f4a)) (q (w 0x55c3d287f10736 0x27cc43386170c1a 0xa342d38219083e 0xc2403f826109d6) (w 0x35400b887281ab 0x356184807f04c2 0x28b42ad82350a65 0x4d4240816f0b7a))) (q (q (w 0x13941fa88d50b46 0xe6c43189ed0602 0x19343328987072e 0x209445c88cd1142) (w 0x13a420f89f310ce 0x12a414685a70432 0x1e5c39387bb0f0a 0x1fc13087bf0926)) (q (w 0xc2406a87c70f86 0x1f1c13087bf0a2a 0x299a03fc07f01aa 0xb4c2578a8305fe) (w 0x19f447389131212 0x2604264839b0cea 0x22cc1da40d58682 0x22bc0ac41359302)))))) (q (q (q (q (q (w 0x58e4d3871482af 0x5be3ef851d0ec1 0x1ad4017812d0db1 0x27449f4197932a) (w 0x185c36c83ef13e6 0x874501812505fe 0x1fb41a081970e36 0x107c21d82610736)) (q (w 0x1f2414685a70432 0xc2403f87a70fe6 0x13f40a988a2813b 0x46401e889d0122) (w 0x173420680c90236 0x14744f985970c2e 0x86420f809f0ece 0x1fe204fc3090fca))) (q (q (w 0xf2c30b89f30a2a 0x26e41d9809f0e36 0x107c04e87e509d6 0x1f2414685a70432) (w 0x1e5203fc30900fe 0x23542fa84fb03ae 0x13fc28383b30746 0xadc0dd83cb08a6)) (q (w 0x12143d086171142 0x1d4c06989f310ce 0x1c8c3d287071186 0x10dc1ae87990f02) (w 0xf54202802f002e 0x1fc1f9843b09d6 0x107c10c828d0b4e 0x10543f3409d8612)))) (q (q (q (w 0x8644f98a410c2e 0x11ec30a409f8612 0xe7c1e684c90736 0x5c04e809f1456) (w 0x13ac1ea8405005e 0x169c03f83f30876 0x276184841f051a 0x20ac04fca410f85)) (q (w 0x107c00b809d0f2e 0x1fc1f985a70432 0x11f204ec309051a 0x294408c41978992) (w 0x6ee184809b104e 0x114c3cb839b0f85 0x219c30b88a10376 0x1e820ddc30913e6))) (q (q (w 0x9c417181f302ba 0xac415b826504da 0x1c8c3c08219090a 0x1e743a9830901a6) (w 0x57643987a50e0e 0xdf413282310225 0x56450182b5056e 0x1e343ef876101a6)) (q (w 0x1c543f887d10e5a 0x185c457815d1482 0x2284229858113e6 0xc2410c887310ce) (w 0x56404f879682b3 0x101400b88730376 0xfcc14685a70432 0xf5427582610612))))) (q (q (q (q (w 0x27604e841f00fe 0x1fca04fc3b31391 0x107c00b893f1482 0xfcc14685a70432) (w 0xc2403f809d0f4e 0x2762a683ca80ff 0x566112888d16c1 0x1e6c481809f0f9d)) (q (w 0x277c1118a56813f 0x6ee04d8a2682bb 0x272432084ff0ca9 0x8761a089f30012) (w 0x872111c1ad0981 0x54c34d421d8612 0x36444a42318d56 0x19d45588a8281b3))) (q (q (w 0x191c48988a10c9a 0x996184839b0992 0x652148c39b0fcd 0x12c20cac62f0b52) (w 0xbc63d3879f0d1a 0xe141c183410521 0x22940ee42918612 0x20ac04242918522)) (q (w 0x2dbc28b821c8607 0x1de43be8b3d0e9e 0xc243b587770efe 0x116c0da8194843b) (w 0x35413289d10966 0x1de43be83410992 0x107c3b587770efe 0x3560e8847909d2)))) (q (q (q (w 0x3540cac2c70985 0x2cf40a6821c81ab 0x19c417841b58612 0xa4210ec3091186) (w 0x2cac0f98207159e 0x2c9c1f4828905fe 0x1ec16382ab031e 0xa42132c3090c52)) (q (w 0x81c1f88acf05fe 0x3ec59580af03e6 0x9941ea84050512 0xaa422a84f5043a) (w 0x1ec16382ab031e 0x2caa10ec3090c52 0x745928289108a 0x37415482210556))) (q (q (w 0xaac00e821d058e 0xb1c051815501ba 0x286c28b809e843b 0x18a410e81470942) (w 0x684051841f02aa 0x37415482210556 0x13ac06a81b5058e 0x10ec20f807f0956)) (q (w 0x53458b8302813f 0x1f0c3e381950e7a 0x1e5c3e4876f0f82 0x10ec03f841f013e) (w 0x2a0a04fc3090956 0x124c20586191212 0x1de43be87750682 0x107c3b587770efe)))))))) (q (q (q (q (q (q (q (w 0xa2459540a38612 0x2cd4088875281ab 0x1f7427e875e8223 0x82c08889c90092) (w 0x32415582a9031e 0x185c45388bd081a 0x1ec4f988b90ad6 0x57443989fb077e)) (q (w 0x28c1638155032a 0x12ac21d807f083e 0x11843158a230766 0x20f2051c309013e) (w 0x2c2427f80d913be 0x2141cd8a7b0d0e 0x1efc26484930a2a 0x1dbc3e087c30f8e))) (q (q (w 0x107c05187970f92 0x1184255843b00fe 0xbc360409f813e 0xbe4ca869d025a) (w 0x165426785b903f5 0xe5c26f84e5029e 0x19344c383f507f2 0x209445c8a41024e)) (q (w 0x1d3c017870313f6 0x7443bf87690ee2 0xc243bc84930736 0x1dd459d8455002e) (w 0x107c275826104fa 0x1dac3b9809f0876 0xc2403f877d0b4e 0xf3c1ea89b8805f)))) (q (q (q (w 0x4460fa838a8147 0x290442c831107ea 0x10dc1ae87790736 0x19944c383010146) (w 0x209445c88a10c9a 0x5343a78b6f10ce 0x13ac13087751676 0x169c3be802f167a)) (q (w 0x1dac3b887690efe 0x27c03f841f0e42 0xda4111402f8612 0xbc051843706e6) (w 0xbe04f826109d6 0x1fe3ef81530ec1 0x1b8204fc0ad01f5 0xc2431840a382a6))) (q (q (w 0x5e1848016829b 0x1fd20a7cb190f49 0x1d920aec5170a36 0x6860ae87630a26) (w 0x6d613a894714a9 0x103a089c3090225 0xc2420641fb8612 0x88e184840a843b)) (q (w 0x1042130c30908a5 0xc241c042658612 0xa46184838284fb 0x2712178c3090709) (w 0xc242ef43038612 0xc8e184882e8623 0x22e219ec3090b2d 0xc244f9437d8612))))) (q (q (q (q (w 0xe0e18488668703 0x14821c2c3090ad5 0xc2418f438b8612 0xb6e18482da863f) (w 0x28c203dc30900f5 0xc2434543bf8612 0xf361848a748797 0x2e021fbc3091085)) (q (w 0xc244fc43fb8612 0x102e1848b3c880b 0x2792204c3090811 0xc241ef440d8612) (w 0x20e184808287bf 0x2562185c3090615 0xc2414e440f8612 0x10461848ab0853b))) (q (q (w 0x153a20ac30914e5 0xc2418a44378612 0x2661848098862b 0xa21dc3090cc1) (w 0xc245db40038612 0x114e1848b8a888b 0x218a004c3090011 0xc2442c446b8612)) (q (w 0x36184800c88f7 0xfea184c61b0705 0xa421fdc3410326 0x124148447d89b6) (w 0x57400b8762890b 0x1bdc08a86b082bb 0x26c3da41158e2e 0x1ac4096849d8daa)))) (q (q (q (w 0x4a424e44af932a 0x105224ec4af0dee 0x64c241827b02ea 0xf241a283051046) (w 0xee417782ed078e 0x42ea85f70c22 0x84c10683870ae2 0x1f840a9825f04ba)) (q (w 0x12402287a31312 0x199441d811303f6 0xe142c0861b0b9a 0x5341c1833d1752) (w 0x1e3c0018763014e 0x1c5c048815d0e5e 0x1ac2000c2190192 0x81c56e4003937a))) (q (q (w 0x2b4044806f1152 0x107c082427b8156 0x1fbc56e80010592 0x1b5413d8205040e) (w 0x3c05883888003 0xc3a4800100de 0x9c3bd85450f8a 0x8406e80df0052)) (q (w 0x1ac436a87d50062 0xe1438adc8003 0xa176cad70f45 0x437b40038512) (w 0xbbe01886f68003 0xb2456e82070bc9 0xbbc13d80fb0596 0x200c063427b8dee)))))) (q (q (q (q (q (w 0x19140cb42ef81fa 0x106c1ef87e90f8a 0x243c3a487a30982 0x13c01180250fde) (w 0x1e4177880f009a 0x643fb815d0faa 0x1dec1648add001e 0x65e0018b2b05c6)) (q (w 0x2b74086c0890219 0x18e0cb8063040e 0xdc165809f1151 0x1bdc000827b00c6) (w 0x49c09186d50d62 0x624e8717024a 0xdbc17e88830f69 0x3ec1ee80b700f2))) (q (q (w 0xdc16588a90202 0x1f12031c7d5040a 0x21dc3f783a705da 0x21443fb89c105fa) (w 0x1e410c83f3065a 0x354007877b018a 0x22c0448add040e 0x18c001815d0faa)) (q (w 0x3ec0078b30813f 0x18c001809f017e 0x65e2918adc813f 0x9ee001808901ea) (w 0x3c034844715b9 0xc04f827b017e 0x48c35886f700c6 0x408c8717024e)))) (q (q (q (w 0xb8c03480be80c7 0x290204fc0f301da 0x3425687a313c6 0x107c536865b071e) (w 0x414101806500da 0xfcc56e82c905c6 0x2fc061800f0022 0xc3f7815d0faa)) (q (w 0x3bc0448196801b 0xe001809f001a 0x1e2006c0b704c5 0x1ed204fc0c11006) (w 0x2ba404f80bd07da 0xb2c454800d020a 0x1f540018205006e 0x49c09186b10dee))) (q (q (w 0x1c5a001c0630002 0x403180031066 0x4b409481148007 0x400186d5024a) (w 0xe03581048003 0x36089858d0679 0x1e2031c8cd0701 0x129a035c0fd0172)) (q (w 0x7408040ed827a 0xc7a079c0dd0556 0xc9c4dd41158326 0x7e44054197865a) (w 0x9f2131c107172a 0x25b40a3427b8be6 0x97a0e3c1a7038e 0xc543a742ed842a))))) (q (q (q (q (w 0xdf2182c3310eea 0x24241c243278cbe 0x33e21580ce865b 0xaaa198ca010701) (w 0x19141c24345858e 0x61c01e847c8773 0xf1e0af8ab303e2 0x9f420ac60d0705)) (q (w 0xf3c20983c28857 0x104e29e8ba88787 0x111e10c81e50e9d 0x77c0f084411285) (w 0x11f61e082268883 0x2ea224ec02b0725 0x1012253c2190a8e 0x12d2257c53b0a02))) (q (q (w 0x232419e43b98772 0x1f0c06987788963 0x12d600b81e48967 0xc7a261ca150679) (w 0xa9218fc51b042a 0xd4c1db42d785ae 0x128e2518338876f 0x2fc0618335131d)) (q (w 0x136e02482f0866b 0x103a290cadb0f4d 0x14ec36a45238736 0xd9c5af45298db2) (w 0x14e61a884c08a6b 0x11921d5c5350755 0x14d6436898906ae 0x137a2a1c33b13a1)))) (q (q (q (w 0x3218cc319063a 0x11a006c10705ae 0x9c55282d79312 0xa9402e82531136) (w 0x151612981e4863b 0x2e7c15282cf0639 0x79439a42a584a6 0x86412982d5054a)) (q (w 0x79400b844683cb 0x80c5b5889a83cb 0xb3e00b89fa854b 0xe420f2c1e5020e) (w 0x71218ec39306ce 0xa2417141c588ea 0x14f440d4475840e 0x2c7c0708953122a))) (q (q (w 0x153e46384ab0552 0x4ac4a981790d59 0x155e25586f30246 0x245409581790d69) (w 0xb1c2ab853d0df6 0x153e25588c70a9e 0x24f22abc2d510c1 0x152416845658a26)) (q (w 0x111628a844485a3 0xfea0dac5470369 0x144c25743fb8432 0x71e07181c6895f) (w 0x23ca067c53f019d 0x14ec2b245498a2a 0x13f616a84fc8acb 0x71a2b4c51d0f5d))))))) (q (q (q (q (q (q (w 0x152c3b441c780ae 0x2243d5454b8f16 0x201440b838e8ad7 0x132e15b84ca8adb) (w 0x21da13dc27b03f5 0x4122b8c021004a 0x3a607485858036 0x161e28b82730645)) (q (w 0x1c1c3cb80d30ed5 0x67e0cf8af08b13 0x1f222c5c33910bd 0x1e9c3f985211692) (w 0x10ae1a0842a8a43 0x206419188130a65 0x23b438c458f86fa 0xf5c28845938e22))) (q (q (w 0x166e00b8ad28b2f 0x1c0c47d819305a1 0x1e9a168c7070e16 0x11fc38c459f884a) (w 0x1c2c29f871a88ff 0x3a607480fe8b43 0x13122cfc59f0f2d 0x13720e2c4bd038a)) (q (w 0x2a61fa83f90152 0x12f614886090a91 0x137636c85410d81 0x1ad22d4c7710ae9) (w 0x213a2d5c69d0a82 0x150437d45ad86b2 0x15343e345af8dc6 0xc241da45b38efa)))) (q (q (q (w 0x16e61a0827c8b6b 0x16ee06282470181 0x16f60668b790dc5 0xba2dfcb5b0ede) (w 0x8842a745c19306 0xffc1f645c989ce 0x65c17e45cf877a 0x117c4a845d3941e)) (q (w 0x1766161866e8bab 0x2a5a19bc18b066d 0x177618785db86ae 0xcce53b833305f9) (w 0x13922efc0d304c9 0xdcc08045e5865a 0x1b6201dc03b039e 0x23722f3c6c90a7e))) (q (q (w 0x16c1af45e986ae 0x17c61df86f286bf 0x223a2f9c53d0705 0x2a2fcc53f0a7a) (w 0x1bdc37581ad1362 0x1bec29d853f0b5e 0x107c20d8b028bf7 0x14f42fd86f28bfb)) (q (w 0xd6437545fb8df6 0x181e00b85b08c0b 0x71a302c6050de5 0x69e0d380e31432) (w 0x14fc29e86050bf5 0x131c44586f2838f 0x13944f68a3303e6 0x2daa302c39b0df6))))) (q (q (q (q (w 0xd1c20d840f03e6 0x1814249838b0676 0x1bec00b85b10df2 0x27f4378438b8736) (w 0x7e40478ad103be 0x12c148869305fe 0x18261cd86f9007a 0xecc1f98a43160d)) (q (w 0x2c0c0a68a41008e 0x46c06480e50dd6 0x182c45e89090c12 0x182600b85b1070a) (w 0x16f40d681cd0059 0xcec36d86f3068e 0x13d452d41cd8192 0x25442de8023055e))) (q (q (w 0x1bcc1a381cd07d2 0x2904042804707e6 0x75c00680c90bfa 0x1be437286dd0bfe) (w 0x121417f86fb0dc2 0x12456d833b0736 0xe1430586090db6 0x29020e6c0170b62)) (q (w 0xc62157c42d07ea 0xc041fc849b148a 0x1bb40e688d48603 0x121418082af0dca) (w 0xe6c30586090db6 0xdf440c83831142 0x16c437d83851212 0xe5a0e6c6f9002e)))) (q (q (q (w 0x7341b083630822 0x182436d804915b6 0x23341cd86fb0df2 0xe1430589090702) (w 0x5c2d883831142 0x8b41e38076839b 0x282c0d5823f1116 0x21420886f3098e)) (q (w 0x23341cd86e50dba 0xe0c450860b0702 0x124c37886fb055e 0x24240e686df0c0a) (w 0x1be400b85b1070a 0x17dc300838a80ef 0x2c0c21785950b86 0x126c03b841f084a))) (q (q (w 0xabc0e686df0c0a 0x1bb41c289090c16 0x5c2d886f90dca 0x69c36f40778df6) (w 0x86416782d50dc6 0x69e00b86e10dde 0x1bec0d381c700ed 0x1bec2fc85fa80ef)) (q (w 0x262437441a780ee 0x13c02c8962838f 0x28a0e6c0770dce 0x20ec2a480a3802e) (w 0x8fe37c8515070a 0xbfc11f81c70de1 0x14542f841c78726 0xc3c37880730926)))))) (q (q (q (q (q (w 0xe540e386df0dd2 0x1bec0e6838f0726 0x1dc37381e50df2 0xefc37d4073834e) (w 0x7c4051807a838f 0xe4417f85490292 0xe1441d81c7072a 0x1be437884930a2a)) (q (w 0xe5454e86e88147 0x941ab86f30146 0x1b9c0d380730056 0x1042051c07703ca) (w 0x1be437d8b030992 0x187c33a80a3038e 0xd540d381e51752 0x1b9c03983570de6))) (q (q (w 0x1ce37a860700ee 0x2f0203bc3b30661 0xabc5c18a0b1472 0x1934137839b1482) (w 0x1994298849b0cea 0x135c25740a39752 0x14ec5d4861f04c2 0x112c25f41a78a26)) (q (w 0x155c1c38bbc838f 0x116a0e6c1930532 0x4e42d1838709fa 0x7340fa81f70ae6) (w 0x1c520e6c1931732 0x13ea11fc71b077e 0x266214cc34908d2 0x11c28d815d01ca)))) (q (q (q (w 0x25ac1f388f48603 0x146c2ea815c8663 0x16621a3c25310e6 0xd1c08e8331129a) (w 0x146c0ae887308be 0x2c420aec253008e 0x16c20aec15d068e 0x1b5c47782530252)) (q (w 0x145c023811d0136 0x1b5c06488948663 0x12ec1ce812d04f6 0x1e941a0803d0abe) (w 0x1fac023833100b2 0xc04415851702ba 0x12c359415d84a6 0x57628b833102ba))) (q (q (w 0x1c6213dc04b0661 0xbf20aec51702ba 0xc944dc4301863a 0xc961298872863b) (w 0xc061878a9b0601 0xd92198c637077a 0x1445724347802e 0x86416780eb02b6)) (q (w 0x14602384b5068e 0x14425a85eb0dc5 0x1461a382cf0432 0x18d20adc32d0509) (w 0x34c089428581c2 0xcb61e083a8859f 0x13ea1a3c2b90811 0xb4a1b0c3db079e))))) (q (q (q (q (w 0x108c46a42d3882a 0x64c14e43638842 0x83410981cc853b 0xa744648645042a) (w 0xb8a0e6c33d070a 0x83600b8a3f0516 0x93c109c0df01fd 0xf041eb8b26849f)) (q (w 0x93c2878511053b 0x143a127c995002e 0x93c164824d053a 0x1b42127c995002e) (w 0xa1426e800904fe 0x144428685170486 0x107c21986d30dae 0x251435f84ff049e))) (q (q (w 0x19a2121c6d9002e 0x1b341e0824f8142 0x2904362427f802e 0x2c9a0cbc3f3032e) (w 0x1b0410a807780ee 0x1b3453681970002 0x1afc36b8517083e 0xaa41058076853b)) (q (w 0x1b440cb829d01c2 0x429485010012 0x1b644ca894504fe 0x1afc36b85170da6) (w 0x1b34536841f002e 0x282c2084077886a 0x14cc228844d07ea 0x199430f85010606)))) (q (q (q (w 0x1b420cbcba90cea 0x1afc28b800909e6 0x56a13fc501002e 0x7cc13f844f085a) (w 0x1aec0cb826d05c6 0x1b4c36c89450d86 0x400b86bf0a2e 0x37c20c415b8a52)) (q (w 0x1b5c03b815b0782 0x2ce44464077845a 0x56c21a824e82b7 0x56e36683c109f6) (w 0x83c127ca4f0915 0xdf40cb858f0cbe 0x56c00085290a02 0xb8c136817d0312))) (q (q (w 0x1b5c1068517040e 0x1b0c35d86d300ee 0x1b6400b89450d7e 0x1de12189950d72) (w 0xac41e082990659 0x13bc0648a6a82b7 0x140410a843b0812 0x160c32f815b0002)) (q (w 0x1b5c28b833d06fa 0xac416386c109ba 0x251435f824300ee 0x1b5a03bc6d9002e) (w 0x197c20e83b30aca 0x146c360837d042a 0x1b64000852914b6 0x36c01180251306))))))))) (q (q (q (q (q (q (q (q (w 0x1afc03b8ac51272 0x2a3203bc017128a 0x1dc531815b82f2 0x7cc2f286d280ef) (w 0x7a4038806f072a 0x7a600b89450922 0xe541d582d30da1 0x123417f830d13a6)) (q (w 0x1afc000851b128a 0x1b62106c6c5002e 0x8340a485c70572 0x410a851b1312) (w 0x1b42106c0170d7e 0x146c21384c50b6a 0x1b42121c0170d7e 0xa9435e84c5022a))) (q (q (w 0x83423182430d8a 0x9c06481bd128a 0x1b0410a811d0122 0x428d81e901c6) (w 0x46c00d80170d7e 0x33c36c411d8096 0x38c00b8a370d82 0x9ec1c041e98236)) (q (w 0x1b1436883b50c2e 0x4740f489891362 0x109c00b89450d7e 0x9c06481bd0d92) (w 0x12c08d80e3143a 0x47603b86b714c6 0x5c35f85170dad 0x2441f5848483d3)))) (q (q (q (w 0x341d9860d07e6 0x7a40a683831482 0x5c35f80490736 0x8d42b941e98d72) (w 0xddc0eb840d04b2 0xc5427e81f70366 0x25c4ed86cf16f6 0x1b0c35d800d0122)) (q (w 0x83619e85cd0d96 0xe4c17f85490dad 0xf44c486cf02a6 0x186c0fd833b041a) (w 0x5341c189870766 0x5c4a286bf06fa 0x1b1403b86c901a6 0x34c00b894503d2))) (q (q (w 0x1b4c35c80770d92 0x5c35f86d70a2e 0x20f4c11d132a 0x7ee21d815782ae) (w 0x60c35e420d81a6 0x60c4f489608307 0x9b448c81970002 0x83415882b505c6)) (q (w 0x1b64212814d0766 0x1aec35e82030da6 0x265435c80d30d86 0x1dc364854d0702) (w 0x1afc08e86d70a2e 0x7a20c1c017128a 0x1b242a6818315f2 0x49c359418380ee))))) (q (q (q (q (w 0xa3a106c71903d3 0x84413a424386ee 0x124167427b8566 0x1f1c448842a84ff) (w 0x2bf45b0429d8fd6 0x4bc1bf42a9827a 0x1012097c1310266 0x105a099c429099a)) (q (w 0x130a159c35514da 0xc7c28d821503b2 0xf0400041d985aa 0x87e10f800085a7) (w 0x2110c2210001 0x13dc000432d89f2 0xe1e27d800086ff 0x14321c5c45f0001))) (q (q (w 0x13a4232439189d2 0xea627a8000872f 0xf12113c4e9044d 0xef400043ab89d2) (w 0x8ae274822a876b 0x118a1dec9830001 0x288c00043c189d2 0xf1e2748a46878b)) (q (w 0x29921ebc59d0001 0x1fec00043eb89d2 0x10365448000880b 0x21a1c3430001) (w 0x13a452d4411910a 0x10662748ae8882f 0x2c6a210c4e91629 0x192c000442389d2)))) (q (q (q (w 0x10a64a48000884f 0x1d32215c4e90e85 0x13a43a2443389d2 0x113647a80008897) (w 0x222fc89f0001 0x26fc00044638b22 0x11a64d8800088cb 0x114a245ca8f0001)) (q (w 0x13a426a445389d2 0x133627489c08987 0x20d0c4e90341 0xa04000402f805e) (w 0x135642780008503 0x2141c2830001 0x13a40a740cf819e 0x135e57b8000829f))) (q (q (w 0x17ba26ec4e91721 0x13a425644ef89d2 0x139e27484e6895b 0x2274c4e90a69) (w 0xb4400044f591b6 0x13de2d6800085a3 0x227cc5c10001 0xccc00044fb8bb2)) (q (w 0xa6614c80008667 0x2198c3310001 0x173c00044fd936a 0x61b080008a1b) (w 0x2a921b0cacf0881 0x1dd2287c0570356 0x138a294c7770796 0x2d9a29ac7151072)))))) (q (q (q (q (q (w 0x1d3a2abc5130926 0x157e3bb87750ad2 0x2aaa2b2c2150229 0x6ec35f458f8246) (w 0x1b8409181290e02 0xd1e21883468b23 0x16443a787650ece 0x164602384470dc2)) (q (w 0x4022cac53b0ecd 0x10d454f836d058e 0x3843ad88210802 0xdb60238aa90b22) (w 0x14c221ac4250ecd 0x1d9c42581a7834e 0x111c1f98761086a 0x2ea433281a10eca))) (q (q (w 0xdb43ab84470342 0x2dc21b6c7010b2a 0x14c40bb82b7056a 0x1d6442583030812) (w 0x6843b283f30e3e 0x2ea433281250ece 0x111c20f84358342 0xdb43a787010b2a)) (q (w 0x10d622384348b23 0x21fc10884c905b1 0x17b42eb8279026e 0x1d841fb849b0bea) (w 0x10b42988177024a 0x1d9c4258303085e 0x1d4438f8759086a 0x19d4332876507e6)))) (q (q (q (w 0x6841be865f1752 0x1d3c3808595088e 0x26c023413786da 0x5de2c786e08137) (w 0x84617b83dd0669 0x5da13cc65302ed 0xb245ae436d8062 0x1d6c06388030006)) (q (w 0x2245ae400382ee 0x9e41b6806f0006 0x11a4439400382ee 0x4d420484630ebe) (w 0x106c3ab842501a6 0xd243b28023004a 0xac407c80ef0e9e 0x12c38082e31656))) (q (q (w 0x22c42e87530ec2 0xc0338767088e 0xbba033c75b02ee 0x1d6c1b680670042) (w 0x13e2033c00302ee 0x8405380fd0b22 0x12c018804f004a 0xc0bb80c7017e)) (q (w 0xc45ae80788007 0x5dc001808900ce 0x2ab404f81048007 0x1d6c143828916ba) (w 0xdc05d80b502ee 0x12e0018177156a 0x2ab4037802101f5 0x5dc143828916ba))))) (q (q (q (q (w 0x19e1b68003015a 0xec17e8883008d 0x1e403780230042 0xa2455a8b5d155a) (w 0x19c06085bb0116 0x1d6c001804b06da 0x8c01d400382ee 0x1d6c07d808b05fa)) (q (w 0x12e0bb8aad02ee 0x5dc025810d1435 0x19400780110042 0x5da025c00300c2) (w 0x186001800f155a 0x35c08b80ab0641 0x184025800302ee 0x44c2c6843680cb))) (q (q (w 0x3240538527005e 0x80c07d87331316 0x2ac171806d00d2 0x1d9422380910162) (w 0x1d5c03080650e02 0x443ad817714da 0xfb43aa40678006 0x19c03285910832)) (q (w 0x196030817701f6 0xf6c1c380dd1119 0x81403a836f05fa 0x27e0bb875b156a) (w 0x27c06182110805 0x5dc07d875b0786 0x21741b4838e813f 0x27c017850d05fa)))) (q (q (q (w 0x29b4030804b00ca 0xc008875b02ee 0x2ad419a401180ce 0x1d6c0088039006e) (w 0xb8a008c06702ee 0x5dc04480b716ba 0x1a455a82e28097 0x12c0088105006e)) (q (w 0xe0bb800300c2 0xe0018a950d35 0x2892008c20b070d 0xd3426a40038006) (w 0x21c40d0802e8097 0x1961c5855480c3 0x15d201fc03f0629 0x96412e807d0466))) (q (q (w 0x1a62b0896a80cf 0x1baa03ec1d90019 0x146c03e409f8246 0x52c0fb81de80fb) (w 0x35e08781d70ae6 0x8d416081b703b9 0x8dc276410d852a 0xa3c185819108b2)) (q (w 0x15dc31685e3021a 0x42c068815302a2 0x85403e831104be 0xcf42c185cd1192) (w 0x151c28d837d0cbe 0x43655b84ec81a3 0x18b411a8239053e 0xc7c0c8857701ae))))))) (q (q (q (q (q (q (w 0x25408481150876 0x173432f80d1012e 0x146c19e837d1192 0x10a2068c2150a8e) (w 0x42084c45509fe 0x22ec3d6401189fe 0x3f42758014822b 0x6740a3808916c2)) (q (w 0x18c4c04117803a 0x4fc0a188d080c7 0x10a44684135828a 0x51411284f482ef) (w 0x1e6c17f81a883ef 0x11c43e58a9b0912 0x11f446841a988e6 0x14fc27a85370f7a))) (q (q (w 0x178c15f416182c2 0xcfc06681b70bda 0x53457683af13c2 0xecc58981a912ea) (w 0x14242838537081a 0x1094004806304b6 0xbec23b84710f7a 0x1f64146878708ce)) (q (w 0x182c5d486750c9a 0x4fc46b84c9070a 0x5da066c1450286 0x235c23b847104b6) (w 0x1f640a28143027e 0xaaa0bbcba90cea 0xb1c07089910cda 0x5dc20f84310dde)))) (q (q (q (w 0x235c26483810c82 0x3860a28143027e 0x82c0b8811104b1 0x124c0a983af13c2) (w 0x96c5bf850709ea 0x109403d8a6f0012 0x132407087bd019a 0x1ca4239846708e2)) (q (w 0x235c00b875b0f0e 0x1f640a28143027e 0x17345d486750c9a 0x11c418340cd867a) (w 0x3343e7814305f2 0x235c00b81610fa6 0x3360a28143027e 0x5c3ad85170fb1))) (q (q (w 0x38425a80cc81c3 0x115c22584ec819b 0x1d6c0fb82151536 0x26ac1be865f0ee6) (w 0x50c0668b0b01c2 0x44609f8145002e 0x21fc24d84cb03a9 0x119c3ec842b010a)) (q (w 0x19d44d587870e52 0x27b4585852302ea 0x193409a81110f36 0x7dc0708773094e) (w 0x235c2648017019a 0x1f4c0a28143027e 0x14cc13880a88223 0xfdc25786650cea))))) (q (q (q (q (w 0x1ca454d82db0926 0x1f4c070875b0f0e 0x1f644d58b0b0ee6 0x5c06681f70856) (w 0x1f3c4ff87bd084a 0x235c23882f90222 0x23440a28143027e 0x44609f81450286)) (q (w 0x1ca423380a30605 0x38446b875b0f0e 0x5140a189ab1616 0x7dc21587d9027e) (w 0x4443cd8017019a 0x28b44f640a38fa6 0x1e1c394826f0a5e 0x235c4d582af0eb6))) (q (q (w 0x4fc0a281431616 0x129c32686651496 0x3340fb842b0ee6 0x4443cd839b002e) (w 0x28c1fc87d301c2 0x28f43e540a38fb2 0x173405188ed053e 0x10ac253833d0cca)) (q (w 0x2c2c4d581f70fb2 0x1f4c07080cd0ee6 0x50c09f8471028a 0x28e00b875b08e6) (w 0xcc201fc1f9007d 0x33623c84e9139a 0x38600f802901f9 0x1ab2088c0a310d1)))) (q (q (q (w 0x4d634d86ab0ad2 0x1a5438a83a5047d 0x2174435413f8e26 0x28c02383b507ce) (w 0x231416789428287 0x77c271807e828b 0x23140a288b482c3 0x19342c088c902c2)) (q (w 0x169c5d48383067a 0x1304263890d055a 0x54c249843e82c3 0xe540b0890e82e3) (w 0xe3426083a900f6 0x254402d80210046 0xdec0f2887306ae 0xe2c4b54161807a))) (q (q (w 0x2440b041758bba 0x11c1f381750286 0x11c1f388cb002e 0xe4c010868e8287) (w 0xf3c1e9896306ae 0xf8c1f38143078e 0x11c1f38a99008e 0x59409d890e8287)) (q (w 0x15c41e084c1139a 0xd4c1db85db0046 0xb4c05189bb129e 0x11c1f380170286) (w 0x1c4404787188287 0x1aca047c6950e2a 0x261c01f86ad0aae 0x5860a984e706fa)))))) (q (q (q (q (q (w 0x1aaa0bac1270d5d 0x5840014177824e 0x1934047817502ee 0x1ec45d81151752) (w 0xdec0f28111152e 0x139c1dd83e7002e 0x50c02382d3072e 0x2438d411586aa)) (q (w 0x1c4428e87150ac6 0xdec0f287130e02 0x6a624e81f082c3 0x97c0a4815300f6) (w 0x12ac0b041b78416 0x58600b8143022a 0xdec0f281b70659 0x13fc380851d0122))) (q (q (w 0x173423083e702c2 0x1c04388851d067a 0x50c08a84ab002e 0x586023837b03ca) (w 0x13c03d88c50629 0xdec0f2803d00b6 0x54c2ab8718836f 0x854381835f00f6)) (q (w 0x6dc0b088f909e2 0x261c38983b30e2a 0x1c4428e837d0cbe 0x45425580170e02) (w 0x5861bd81e50286 0xd8c11782971081 0x88c12e825f0102 0xee430d85cd04ca)))) (q (q (q (w 0x11540ae8383067a 0xcec18b832f1526 0x3344c483010292 0x1c341d9837b03ca) (w 0xed423c870b0e0a 0x22f40ae8384819b 0x6de03d814903be 0x1234248815d0bc9)) (q (w 0x16c03d88c5036e 0x217438a80cd007a 0x2441bd81e5076a 0x5c38081150956) (w 0x216c1ca81430e26 0x11c0b083e707c6 0xe5c26140cd8146 0x50c0238161019a))) (q (q (w 0x58645d816a819b 0xac0b082031131 0x23ac488804f0726 0xf1c0a18397002e) (w 0x45402383e307ce 0x6a602d81a882c3 0x3f407080190725 0x8740ec8b0c836f)) (q (w 0x6dc2df809f0226 0x44e1bd81e50006 0x186c08980211441 0x6a403d83830b02) (w 0xecc048837b03ca 0xf3c1e980cd0956 0x4541f183e7078e 0x11c0b0886d0f5a))))) (q (q (q (q (w 0x44e00b8143072e 0x1ca0d4c0dd036d 0x6a404f8ae30892 0xdec0f283830c36) (w 0x58443687ad0226 0xf1c1cb83d3079e 0xf9c1f180170766 0x50c02381150956)) (q (w 0x8c24e409f819a 0xc40ff84988227 0x28c42e804f0222 0x1ab40e686b482c3) (w 0x1a7434f86a70d2e 0x6de0ba81270353 0x38444c8089119d 0x28c02d8a97093a))) (q (q (w 0x3840db807a81c3 0xdec0f2885d12c6 0x3340a181150956 0x11c1f3809f076a) (w 0x28c00b80030142 0x7c0ff82fc81c3 0x6de02781110696 0x11c1f380e111d5)) (q (w 0x5841a5843881c3 0x27435241618222 0x186c093809d8d3a 0x38420f81610706) (w 0x12ac1d9837b03ca 0xed40668143022a 0x28402383e7013e 0x44c1a240cd802e)))) (q (q (q (w 0x6da070c96301ba 0x832089c0a310ba 0x38406681158a2e 0x5c05080030226) (w 0x11c04f83b507ce 0x3361f38966813f 0x292070c11f013d 0x26c04f80e1019a)) (q (w 0xbb45bb409b813e 0x54c3d6852903b6 0x27e46287110e02 0x54c01f83cb0d59) (w 0x27c0bb81750006 0xcf4464837d114e 0xaa42be403f8f5a 0x21341558421044e))) (q (q (w 0x27e16380dd0142 0x24404f8807007d 0x79404d8637095a 0xa01fc00506f6) (w 0x524294828f042a 0x45c1588201169a 0x86c44982ff0202 0x74015819d093a)) (q (w 0x28455288f7031e 0x1ec2f5805b013e 0x79419e8583007e 0x18dc3d684ad06f6) (w 0xe2201fc0a30136 0x80c5a6806f02fe 0x28c0ce8893003a 0x29401f844c814b)))))))) (q (q (q (q (q (q (w 0xd7c55281ab08c2 0x16c04d80170c6e 0xf941ff8852807f 0xacc01f40a58146) (w 0x18dc552802b100a 0x26c00b805b014a 0x37c20e403f8146 0x26c28140cd86aa)) (q (w 0x44e04d83e881c3 0x5c07e829901f5 0x1f24167877e822f 0x160433a85590e36) (w 0x47e2d383831752 0x23c20a1c1770e21 0xc0a9825f042a 0x1eb41be88a702ee))) (q (q (w 0x54c1764161895a 0x58438887010e06 0x1eb4256837d114e 0x1dd4069807c82c3) (w 0x12b4388875d0f7e 0x1de42a4877c82eb 0xc0a9825f042a 0xdf44c388a702ea)) (q (w 0x5de00b87ad095a 0xc4155856b01f5 0x37423a842105c6 0x2440bb82c7013e) (w 0xbfc1bd81e500f6 0x26c0668637007e 0x28c00b80a70142 0xf141ed8100813f)))) (q (q (q (w 0xaac230801d06fe 0x5de16380dd14b2 0x2242888159070d 0x40407d83dd0156) (w 0x7400c819a82b3 0x2c454341b78066 0xf4427083890762 0x262c013819b0276)) (q (w 0x51a0cdc0a30042 0xb7416f80ab031a 0x56408b82c9121a 0x113423081b70336) (w 0x18dc0b584a502ee 0x26c00b80e1007e 0x22c08b40e18146 0xd241c382c90a22))) (q (q (w 0x27c0704177802e 0x5c05380a10226 0x113404f83e881c3 0x11840158029068a) (w 0x26c31b80e106ae 0xa6204fc017014e 0xbbc16388b702c2 0x1ec00b80fb01fa)) (q (w 0xd2c066837b03ca 0x292066c0a3006a 0xd2c08880cd0042 0x2d4059882107fe) (w 0xfc04f83e5015e 0x28405380910136 0xe1a01fc0a3002e 0xbc0748349049a))))) (q (q (q (q (w 0x294c074409f802e 0x1c4037836f040e 0x37c01080351152 0x134a052c0a301ba) (w 0x33607483790596 0x1314066841f04c1 0x21cc1e083831142 0x14141d6859b002e)) (q (w 0xe5c13440e1895a 0x44601383730a72 0x2b3c21d800d0e05 0x1ec0af89a28227) (w 0xb2c0e387470226 0x3a406682b10592 0x12b407081a10222 0xfcc00b809f026e))) (q (q (w 0xa401080c9006a 0x3742cd802701be 0x20841ff80a5075a 0x2284130409f8146) (w 0xfcc282859b0706 0x3f400b8061083e 0x3ec16389010b4e 0x11740518821006a)) (q (w 0xbbc16482cb028e 0x208401a809f01f6 0xf8c05780b50166 0x284053809104ee) (w 0x186051803f002e 0xe0c2c4860d0521 0x146c2cd8acf0226 0x27c5a6807a813f)))) (q (q (q (w 0x2962cd83e905fe 0x5fc0c285050006 0x51c1d580c7001e 0xb2c01785a71126) (w 0x3f415882c9058e 0xbdc01a890101f6 0x1ea057c0a3002e 0x7400c816103ce)) (q (w 0xf9c1e7848d01fa 0x2942cd8091002e 0xa444e140a58122 0x169c2cd83830c1a) (w 0x7ac03d8acf022a 0xfa400e801905fe 0xc05283b5022e 0x24405380af05fa))) (q (q (w 0x284030859b007e 0x29605185a7002e 0x2941dd8a6d139d 0x2cac17182b10a0a) (w 0x62c0bf818505fa 0x1840578013001e 0x2c404880a7007e 0x29605180170142)) (q (w 0x942057c0a313ed 0x2ce202822b0722 0x2ca05ac3ab005d 0x13e42758017082e) (w 0x5417a832b003e 0x51c01880ff01f6 0x2bc07d8033003a 0x28405380b1014a)))))) (q (q (q (q (w 0x28c030803f002e 0x31c4d48892814b 0x18400b80a1014a 0xc5400140a58146) (w 0x2984059c3eb02ea 0x5c017835b095a 0x12c418240cd959e 0x1ec1cb80690f5a)) (q (w 0xa0c23040698146 0xd1446380690822 0xda417e80cd06b2 0x17c0808acf005a) (w 0x6fc454836500f6 0x7cc00b81fd0066 0x562066c0a305c6 0xef422f8345003e))) (q (q (w 0x1a2070c01705a6 0x5c1b2834f06b2 0x3dc20d4069899a 0xeb413383388223) (w 0x1a4088810114da 0x2ac0708227050a 0x61c23a81f30116 0xb8c04481470402)) (q (w 0x1a60518017015a 0x402070c0170341 0xbf2088c03516b2 0x63c15581110166) (w 0x38419e88c903ba 0x28c0488017095a 0xa4459a81de8167 0xe0c19e860d1192)))) (q (q (q (w 0x2ec40a984bc8223 0x28ec28f81e30b66 0xbfc18688730222 0x141415582fd0672) (w 0x40400e8035075a 0x2b3c03480b3005e 0x8041b2807b00be 0x3340a38475030e)) (q (w 0x29c04882e303e6 0x2ac0568061007e 0x284052808b0112 0x169a00ec0a3002e) (w 0x98a034c54f09e6 0x4d4059c07f03a6 0x10141b08305027e 0xdf44c38acf09e6))) (q (w 0x3362cd833d1192 0xc540a981450085 0x232406680030286 0x21cc1c1833d0b02) (w 0xb7c4bf818d0922 0x2bc048801702d6 0xb1c2cd807b159e 0x19b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510330515570),(1,1490998),(2,13892837533),(4,309521886412797395996427124798),(5,129208053096635),(6,36876591177562608963338254),(8,115456573587507),(11,183),(14,846763601901600919),(23,995415378846400626),(29,61964385023750113577902234),(31,113810057961623),(33,747781677786245809525953519654),(35,214),(37,8670960626972464095346),(40,63),(48,119307616100503),(49,309521886412783881898003251260),(50,1058472918575865970),(51,28317910126524048593295362654833362307201632616482),(52,990894184549556347),(53,4462667441651053929332178511077516),(57,1277980),(59,120410952892440),(61,11677450286),(62,302092128379910232181995421718),(63,1035927977369919527),(65,37783285803524145505853482),(66,2535603294400404419689997725720638),(71,13577839553035607859230),(76,4501537011730468913178),(77,14161666199),(78,856720400505489511869548060688),(79,19915257038585337077772827984977279135548111708182),(81,229),(82,711655063123320980),(84,4237311749011205341691789795334883080027832354),(87,12684951709),(89,747785303677833072269775331345),(90,8154442783510117376206),(101,102265185828922),(102,1410060540873716417096488195853721466285850756053065597050),(103,4612217505861687795741),(104,1382802750975056111317535269870034035266543644),(106,842269898684211353),(107,3367566349224661098423857846117962797184966679),(108,968376734893449369),(112,974963),(116,66498963705999737104867476),(118,15638003893),(121,120958897053853),(129,1058466322915647630),(132,986406523746795619),(134,503676723856548569011037551300874898628647),(137,2297229951784817247623047203514750121990635542),(142,968359691993358360),(143,36225235804549956753317442959414837262),(151,4353679325215831801870),(153,309521886412797395995353260094),(156,14905419600110310195234),(161,126454441574502),(166,36876591344228784283303962),(167,113257550340174),(170,12550660253),(171,126035128894303908177338399),(173,120407194828952),(174,7986405406),(177,1053929182612791326),(179,12550774941),(180,1035927981665935533),(183,126456051982448),(184,2454451367623522230621656072970254),(185,1058470170870636714),(187,519991945107732451920251551858),(188,14698143889),(193,968357492499636248),(202,12550791325),(203,170161456641868702350659133168958136811554),(204,6126025544605040431963892701560870),(207,71032878224385271357874344),(208,12214788211),(211,62476251402708659584185184512174129214),(212,318535202909869477058670741951401769033744),(218,309521584070553912365539541018),(220,810742502202245148),(221,118210050646169),(222,13624402065),(225,129204428857489),(226,1058470170803470504),(228,6789158507985220305040),(235,14351864157160289329175),(236,302092128379910232181659844623),(241,119859250684016),(242,639039),(244,9664659487),(253,1032479775053447776259644055578),(262,10604380280),(265,990912327162503316),(268,516155),(269,995409330659524750),(271,100617462112370),(272,102816485367922),(276,510078449900901346235856388158),(277,102266796662899),(280,8486322008206566809616),(285,127243722429311588778786836),(289,427414925608038816663477260325288889614342),(290,102816753819802),(293,66498705311953524133896332),(295,7505066027350937424589376090693682),(298,108203214755541698122162214),(301,114852565094406983399596124),(304,193520221225040),(306,12765696388194831515674),(308,127008761389254),(309,98967925956720),(314,11585104750433446281242),(317,94905178363248771642662938),(318,1504246261309063182),(319,708129208448498569317777137686),(320,120960977641586),(328,1504246261309030414),(329,117570471193471488694116358),(333,14429708441),(334,579421829270477012374900949006),(336,247607957310063223079140941863),(337,103916399476766),(338,113811198828689),(360,60152252585690010455801581391065767966),(361,120410953375858),(363,127007486197902),(364,4505254168279410255556399132841752717999538210),(376,1504245711217672206),(385,4612231017210124419128),(386,6125867125761287662359525789655054),(388,190773455667262),(392,36876591209101552196665366),(394,4501469454986541129742),(396,1657386792527667271),(397,1067450430144184464),(398,8486475169637500330190),(401,36876702141800561150246968),(402,15436013623),(403,203967595200574),(404,128107534688406),(406,134155586650226),(409,8671010171516301705330),(410,68916926097749931902288020),(411,15637545097),(414,237502699847742),(417,8080646800015688802418),(418,102815746990234),(419,4612231017208379564061),(420,103916332564659),(431,1035941726299537583),(443,247607957310063223078939590662),(446,230905630081086),(448,228706606825534),(449,235303676592190),(450,233104653336638),(451,134154512908402),(453,129208120270962),(456,16443408499),(459,15705333875),(460,15704481904),(463,128655075237994),(469,119860996235379),(470,14027440272),(474,118211795902578),(475,1058471271926030543),(476,36876591411786626447687722),(478,986406529451376754),(479,37783285803524145908678718),(480,15436898419),(483,8043753311868605218931),(485,4243233078742872473638),(486,36876591452328370553634878),(488,129206173704365),(491,1062978720179503218),(492,977391082450165909),(495,233104854663227),(496,8412692696942356586638),(501,8523377665534265466995),(509,264946674421302480245042307086),(514,986407080079966322),(515,4612217506961199448124),(516,4612231017210392854588),(517,12483674158),(519,37783285803524144297918512),(520,8338914727845095194738),(521,1860055373500473406),(522,184176385900606),(523,842273197286178931),(529,648584874647511056),(531,124256894992498),(537,66528306159728),(541,517946946456313882),(542,129207784276138),(544,747786512751654489700100784142),(545,86871888822384),(546,36876702119275416187813944),(550,1017928976990388338),(553,517975535704850488),(557,194621209362531),(559,120410953048178),(560,15705358563),(561,3610578430127336631192899599958042),(562,8412701704137785655410),(564,1058472919582457970),(565,309521886523464344140969009214),(567,1693419988264460376),(570,103365435662481),(573,36876702119275415650943024),(575,10604445816),(578,12322785372643577421855),(579,10469900319),(581,1058472919582482546),(583,1035907085977919535),(590,113812742430862),(591,118207567044679),(592,98967590600824),(593,69823436013043914066174088),(597,15705260155),(598,14630740083),(599,4612231017211466842174),(601,981886980864598043),(603,1837511533753065478),(605,14630715485),(614,12483256435),(617,15906717868),(618,990912328974811250),(619,1058473471284396146),(621,12322780866295170981919),(622,16443449459),(627,15704481907),(629,14832845001),(631,119861331779699),(633,129207382007965),(635,1058466873409724530),(637,102816485163122),(638,986407080079573106),(642,13825605713),(645,102265185591326),(646,968391028141899890),(647,1058472368484507807),(648,16443408564),(652,747786512751789650465547075598),(655,1035947773545898086),(656,12323479003411378044942),(657,37783285803524144230809648),(658,309519165923766794971811274812),(660,579425458482892557694504747046),(666,13577515286163439878174),(668,129758144340138),(673,13356357008817132494946),(674,12549873719),(676,13208413754460270542886),(677,128655343706179),(680,119856431865872),(687,7261682063565781206096727329161263),(689,119857371389982),(690,302093037140544473188650049562),(691,981870488190181403),(694,8744783628215493673102),(695,1058472370632253582),(697,14315123789751604543522),(700,1842008533760098310),(701,15089887040847405711394),(702,13960339627),(703,2941239),(704,3514655),(705,3547451),(706,990895282651881620),(707,36876702132777966987829273),(708,8043708259925788049435),(709,321265106610177820609422879338280969666696),(713,931000428606936423729193222174),(715,16443449524),(717,12483543103),(719,119860592615502),(720,119857371635742),(722,3186987),(723,14631256187),(724,3772810454139510841060427502469138),(725,102264246067216),(727,102265051373596),(729,119859250684024),(731,8412701699742960402574),(732,12322906976431257542670),(738,3383607),(740,128655411290235),(742,3547447),(744,8117414164280441520273),(745,8670996655769617293516),(751,104576584812092059776671775),(752,247606446115881701997610811420),(754,36876591438811523149447216),(755,119856968982552),(756,129758144356527),(758,14942313105852063088706),(761,1927609367911030846),(769,113810125013137),(773,3481935),(774,3514703),(775,103366643761309),(777,1044962121573015718),(779,3416411),(781,3514715),(786,129204428857486),(787,1616854393935183942),(794,102816283861146),(795,1040450275608510671),(800,3416427),(802,3481963),(812,128658095792295),(813,1026942225639629000),(815,3449203),(817,10671472667),(821,10670530575),(827,13208413754460270772294),(829,574473698252265859756737241224),(836,14630740080),(838,1053955570891857998),(849,126458199982199),(910,126454441369630),(914,539769061058762446553242501160),(925,128657491050589),(931,124806650757288),(982,126456051982451),(987,102265185861690),(1022,1504264403250921542),(1025,125359158403281),(1031,14832607381),(1039,128653464928362),(1040,1026940026482163865),(1041,13872496542763753201752),(1043,1035946125889749142),(1045,119858982215770),(1052,86871082934302),(1053,3481959),(1060,1040456873416392902),(1062,12617998514),(1067,1053944577990287390),(1070,1026937277300465809),(1074,119857237327965),(1081,15436529783),(1083,8412701700842472407194),(1087,14020088512500382261301),(1088,13577348635934796931113),(1089,118211527385238),(1094,102266998014131),(1097,125356742115481),(1098,118208171557017),(1100,113811266068650),(1104,3514721),(1107,3449143),(1108,101166680875153),(1115,1040449725382910154),(1117,8523413693780991590574),(1119,1040455770951762088),(1121,113261912449102),(1122,711647909250457630),(1123,15704998011),(1124,3547439),(1127,125356406612143),(1131,98967590600828),(1132,100066162303006),(1140,120956950651028),(1142,113643491687329515422146616),(1143,10671595662),(1144,102264245534751),(1147,1035927981598662798),(1150,8523422700980246069390),(1151,1058470170803527855),(1159,15906513068),(1162,10604478588),(1164,101717040799896),(1166,96768500048008),(1167,1040418382992457758),(1174,108203214751035348977377327),(1175,86869271273502),(1176,1040418383730794526),(1177,10671570967),(1180,120407194837134),(1183,12214829175),(1184,103366643802266),(1185,837748699420827695),(1193,128653464657950),(1194,968388282986971311),(1198,916112505662629218849355423799),(1200,810742502202212376),(1201,10604478608),(1207,111227005084638763425333278),(1209,30226244894692669781499910),(1211,927820693310414895),(1212,120410617757883),(1213,927808051544481870),(1219,3449191),(1220,1040449725315760270),(1221,13960339611),(1225,111612242813070),(1226,10671595665),(1234,833245655187161224),(1249,113260302041166),(1256,13356005721448725102666),(1260,102266796171322),(1262,119856432111632),(1283,1058448728716075162),(1294,981886983549706264),(1301,12214788208),(1302,2535581007851665260734022372622370),(1312,36876591438804926616690750),(1324,129205234262173),(1329,10604478616),(1334,1026942225773822109),(1335,8560329705972183711912),(1342,130306826453197),(1346,981883686357368922),(1347,6494033123002691993736),(1350,10470228112),(1358,127008023118031),(1359,8412701696994047139994),(1362,1035927981598785678),(1363,1044962121573064870),(1375,1040450275608436886),(1376,128108541436054),(1378,10604445840),(1382,129207784546474),(1383,927828394320977935),(1386,7674768869354344947848),(1389,1504264403250921486),(1391,837768498281513018),(1397,465521978694990563564387024926),(1398,810742502202261534),(1399,20771662187728113116816957907787022386),(1401,129207314825403),(1405,7969898747490334834833),(1407,121510666354899),(1408,119856969154653),(1409,14631010397),(1411,85772108242972),(1417,12550791327),(1424,114856586867424867289514044),(1427,7969961829223346978968),(1429,102816686669981),(1431,102816149790865),(1439,981888633891168346),(1440,8523233530552564129959),(1442,851272699154243614),(1446,11812593830),(1449,86871619870750),(1450,1058472916629209118),(1451,120957890175124),(1456,7969822201690302128264),(1457,119859250438202),(1461,11812593819),(1466,128655343706227),(1481,65894279435247594815783057),(1491,1040450275608486038),(1492,227057339383870),(1493,129207784521915),(1495,14942425704639981224002),(1498,968390482211307670),(1503,69823878775441777262977166),(1504,123617129618052973334986786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2bc066830d0945 0x6bc01640cd875a 0x7a2088c4f3069e 0x270a08ac8d90a2e) (w 0x4541c1860d04fa 0x17c0d7802d0676 0x14142cd807b159e 0x212417f809e822f)) (q (w 0xb41bc84b9084e 0x166c03d811706a2 0x141400183ad00be 0x10a016c0a3002e) (w 0x25dc2c088c904fe 0xe0c19e88c51286 0x50c192831502a6 0xbf40888003005a))) (q (q (w 0x17c5678069019a 0xac4048801700f6 0x28c163859b0596 0x85417f8528805b) (w 0x118426984270b16 0x10e05181ab0056 0x1dfc203852d08d5 0x1dac3b787790efa)) (q (w 0x47c295820c80bf 0x11542c58481098e 0x8540bb842707ce 0x7b401e802500be) (w 0x50c12e825f0086 0xb2c15880910006 0x229c0c08149075a 0x57c439837d130e)))) (q (q (q (w 0xb41008069169a 0x2ac044808b01ea 0x2bc053803f00c2 0x29407c80a1015a) (w 0xb1c2cd80170692 0x264a021c0a3003a 0x804021841b004a 0x18401f80a7005a)) (q (w 0x22c04480ab015a 0x5c16383490142 0x7407a80f9015e 0xeac213402d814a) (w 0x16a2021c31d08c2 0x9bc04081b3052e 0x97412f81e103be 0x90c3bb405f825e))) (q (q (w 0xefc0e981f508da 0x63424884e509be 0xb9c02f814902a2 0x1624259829d04fa) (w 0x190429082d1001a 0x229c32688c90b06 0x2ea419e83810c1a 0x5b42cd838306fa)) (q (w 0x24fc25d852480bf 0xe7c461882b1456 0xecc22a805f0a2e 0xd241588177084e) (w 0x17e00b82c70006 0x19d4148859f1641 0xe0c5d482ff0c1a 0x10c02f81a1078e))))) (q (q (q (q (w 0x5c1a482b10982 0x1bc01e82c70b36 0x81c03c890f072a 0x13420d807b0596) (w 0x24740378069004a 0x3d42cd802d040e 0xb1c1a480af01f2 0x2ac044808b003a)) (q (w 0x29c04880a5015a 0x18401f80170142 0x344628518803b 0xcf4464807b159e) (w 0xc2d381150b36 0x1c6c2b18462805b 0x166c089800d0e16 0xc92021cacf0b4e))) (q (q (w 0xb4021851b09ae 0x61400181e700f6 0x31c007818b02fe 0xd2405780ef1126) (w 0x32400b82b10596 0x166c01380df0042 0xe7a021c0a301ba 0x20ac4ec846907f6)) (q (w 0x5c07088731186 0x1a600b802c80bf 0x20600683150e21 0x16cc28f817103c5) (w 0x1c1a040c59b0102 0xe0c006860d0522 0x11a424684ad05fe 0x5c001808100d2)))) (q (q (q (w 0x1ec567850500be 0x17e17181f30b36 0xb8c0c3820102f6 0x27e064828908ea) (w 0x3418882150e05 0x2d5c052c02f095a 0x324048826d015a 0x17c06e859b01be)) (q (w 0x27c0b280c90412 0xa406f80dd004e 0x3a202fc0170122 0x24413680ad014a) (w 0x13ac07440a58b36 0x51c5b08089002a 0xb8c02f81fd015b 0x10c04f80c9014a))) (q (q (w 0xa406f80dd004e 0x28401f8061003a 0x28c0488017014e 0x2b202fc0170006) (w 0x28c0f681fd1126 0xfac2458068815b 0x2041d6837905fa 0x2d84078808b028e)) (q (w 0x6c02f8337018e 0x294171831b03e6 0x166c03d8acf0006 0xa404f80ad0192) (w 0x24401f8043014e 0x8406f80dd004e 0x5c0508061003a 0x17e01f85050146)))))) (q (q (q (q (q (w 0x8ac12883db0721 0x2ac0a380e9005e 0x1d4038820505c2 0x10c04f801b0042) (w 0xa406f80dd004e 0x28401f8061003a 0x28c0488017014e 0x1b45b0814680d3)) (q (w 0x1b605182e31152 0x1a403680b11349 0x10c04f801b0042 0xa406f80dd004e) (w 0x28401f8061003a 0x17c00dc091002e 0x2b4234802c80bf 0x17c00d88730342))) (q (q (w 0x3740138043013e 0x324010802901be 0x2840488061003a 0xbf200dc03f002e) (w 0x28c41040298146 0xfe0518146805b 0x29b2021c0a31005 0x28c47e405f8146)) (q (w 0x1a6051887680c3 0x233a036c0a30b6d 0x28c1f040718146 0x27e051865a8103) (w 0x2efa052c0a308c9 0x28c54f40a78146 0x2b605183348157 0xeda058c0a310b9)))) (q (q (q (w 0x28c2b640c78146 0x3860518332819b 0x224a078c0a30ba5 0x64c1dc40a38146) (w 0x152c17582e70816 0x3e63b482190952 0x26e31b809b174d 0x2572088c1230dc9)) (q (w 0x44e17482eb0a8e 0x177a08ac41509b5 0x45208bc2e905ce 0xf3208ac2e705ca) (w 0x45a08fc53b0a02 0xb9449641178a9a 0xbac08f412f85d6 0xb4c4bc411f85d2))) (q (q (w 0x14fc3c5878506a6 0xe2a09ac53d0a76 0xc3c1348791023e 0x27443c4878b0136) (w 0xe144c38645025e 0xb5417582e706fa 0x4d63c981350f1a 0x4d409bc5170f21)) (q (w 0x99209ac7370f06 0x186c38282f10cd6 0xe141c181150c16 0xb9c172853f022b) (w 0x4fe3c2879305d2 0x18342f98af30f15 0x1e4c08f82d30ffa 0xb9c172813f0f22))))) (q (q (q (q (w 0x1e0c09b878d05aa 0x47e39b81350f02 0xb943c2854d0229 0x4ba08ac2e905ce) (w 0x10441c587890c4e 0x94c17382e5022a 0x1da43c6873705aa 0x47c09b80f90f16)) (q (w 0x44c2a38326822b 0xb5409b81150227 0x45608f87690e6e 0x1da439b82d50225) (w 0x4543c14135823e 0x4fe1c588ba822b 0x4bc41d83df0f25 0x1e2c3c1813f0f12))) (q (q (w 0x1e0409b80f9026a 0x1cdc08f8769022a 0x17c08840f984a6 0x45a088c34309ee) (w 0x1e1408ac54d0612 0xdec0f287690222 0x44607c825306be 0x47e07c825306bd)) (q (w 0xe0c3c2861b022d 0x4be3b4854b0822 0x94c0888461023e 0x4ba088c37b03ca) (w 0x3e4129846106be 0x17a2097c37b03ca 0x1e1407882d314fa 0x4bc08f8769022a)))) (q (q (q (w 0xdec0f280f90222 0xee4287878a81e3 0x63c22f87850a9a 0x1745898aa50ed2) (w 0xbac17380f10e0a 0xdec0f280f904a6 0xd4c47f405d8f06 0x1e42078c4e7095a)) (q (w 0x3c41be89870cee 0x1e3407c82eb05ca 0x1da2078c37b03ca 0x1741e080f10226) (w 0x1763c4837b03ca 0x19da078c2190225 0xb9c17287910c4e 0x1e043c6878905d6))) (q (q (w 0x14ec3c9405d80ba 0x1e1420887828223 0x1943b4854d0227 0x45607c82530716) (w 0x1e4a08fc35500d9 0x44408a878b0a7a 0x15143b4411180ba 0x4441c181158432)) (q (w 0x9940738784825f 0xba41738a070192 0x19144e88792826b 0x4d40a1c78b070a) (w 0x4543c682eb05ce 0x3e4097861b0222 0x82c19384f0826b 0x45417482eb026a))))))) (q (q (q (q (q (q (w 0x26243c141358222 0x3e402e805b06ae 0x4d40788768828b 0x994331870481e3) (w 0x44c17482e7022e 0xe2c097861b0222 0x17407880650ed2 0xbc401e825301f2)) (q (w 0xb9c17281450f02 0x4440a1812f0c1a 0x4543c682eb05ce 0x10c45b405d826e) (w 0x5c3a840658136 0x87c537405d80ba 0x71204dc38b027a 0xe2c26b809b1682))) (q (q (w 0x5c07384168137 0x13340d684ad099a 0x144bd40f189ce 0x12b42c384331482) (w 0xa07cc3fd0a26 0x69a07cc0f9002e 0xc0cb82710152 0x10242578017056a)) (q (w 0x1b6435d86d30a02 0x19d407c86c10d92 0x12b42898ba90cca 0x265435940a980ba) (w 0x2a436b812d01f3 0xfb41ea8bb48153 0x44e09d819e8223 0x1bea08ac38b084d)))) (q (q (q (w 0x5542d341178252 0x4d6092871a825f 0x231a08bc117025e 0x4be25580a501ce) (w 0x4de01480e1157d 0x26e11280ed0135 0x26c213813d117d 0xbcc566836b0356)) (q (w 0xe2c22683b5026e 0x4dc1da83ec8137 0x2eac04d40e181c2 0x5c070838b06d6) (w 0x384566802b07ae 0x1044023402b8716 0x184a070c4610137 0x9ac03c40ed8652))) (q (q (w 0x3ea09bc3d90172 0xb1c01c813701ba 0x6ec38a81230dea 0x1fcc2128261072a) (w 0xb420083f30f86 0x1c5406c86f4826f 0x36635781270256 0x1441c188a1026e)) (q (w 0x4ae34480171456 0x5ca09bc1270e29 0x50e0d684690716 0x51637a81230e29) (w 0x7720a3c05103bd 0x1440f0415980a2 0x5ae028825c82c3 0x97a0b8c05104b1))))) (q (q (q (q (w 0x144181417380a2 0x5de028831082eb 0xc8a0c0c0511751 0x144520418b80a2) (w 0x66e028833c8327 0xe020cfc05106f9 0x1441c141a180a2 0x6ae0288384834f)) (q (w 0x17b20d6c05d0af1 0x17451641af80ba 0x1ee028807a836f 0x6620ddc0510795) (w 0x1745d7419980a2 0x7160288408837f 0x103a0e3c05108c5 0x1740eb41cd80a2))) (q (q (w 0x75602e837683a7 0xa820ebc05d0525 0x14422241db80ba 0x77e028845283bb) (w 0x11aa004c0510011 0x14411441e180a2 0x796028847a83c7 0x2120a6c0510299)) (q (w 0x144220408580a2 0x7a602884ae83cf 0x161a0f5c0510825 0x1442f241f180a2) (w 0x7e6028852283ef 0x65a099c0510265 0xd1a0cbc05d00a2 0x14403141ff80a2)))) (q (q (q (w 0x19e028806680c7 0x35e02e805101ad 0x17602e805101a1 0x2a2068c0510351) (w 0x9cc3f8405180a2 0xe6449981768153 0x1d8405480e30286 0x65403d40a9802e)) (q (w 0x183413284db0ace 0x6840d383410c2e 0xfb409787c30766 0x1f9c3d082ff09fa) (w 0x740a2412f861e 0x2cba00ec0e7014a 0x10403d86af00e2 0x1f0c1a082f109b6))) (q (q (w 0x8840d3860d003a 0x1f9c38a87a105fe 0x1b4a00ec399061e 0x7407180a9112a) (w 0x82c00b8a2b0286 0x225409486d2803b 0x1060aa80e30dea 0x1c54083801b090d)) (q (w 0x39c05240418082 0x159c432814c80e3 0x9ac48e40a58f86 0xcac05280d9068a) (w 0x4ac1d983ef0626 0x5bc0388689104e 0x29602084fb002e 0x3641a280b10af9)))))) (q (q (q (q (q (w 0x10428680a5090e 0x1ec03f8172814b 0xb1c31a89410416 0x1b4c04981210dea) (w 0x66c2e68761014a 0x5bc02080710d12 0x374243407f802e 0xed405a407f80fe)) (q (w 0x8c1f8806101e6 0xb1c31a8345003a 0x121c020807100fe 0x7408c8714803b) (w 0x28ac097401d8082 0x50c221812b07de 0x374071871500fe 0x5c0208071003a))) (q (q (w 0x62c0088176803b 0x10628a88ec8023 0x105a038c0b515fd 0x146c2b2407f802e) (w 0x29638e85928127 0x79a054c3950399 0x23da05ac03d009e 0x16c1aa8989002e)) (q (w 0x11c02d835500da 0x1abc068869480b7 0x231441c896e80db 0x34609387150e26) (w 0x3662d581270a15 0x19445d84f3072d 0x46602d801706aa 0x1934068c0d100d9)))) (q (q (q (w 0x4641e080c70302 0x1ec4b1807f099a 0x164011804f00b6 0x11c1de851b023e) (w 0x1fe00b800306aa 0x2d446280b30461 0x243a02cc059009e 0x135400082250282)) (q (w 0x40c2b783c1019a 0x5c1aa80c70982 0x1fc0738021004e 0x1eb420886a28003) (w 0x125425b81ba804f 0x1c842af8153035a 0x2dd404987790eea 0x215c049809a8167))) (q (q (w 0x118438087130e06 0x39c00080e08127 0x5ca04dc01700fe 0x1140a980b3042e) (w 0x1f400687750eee 0x67c4c3819b0b9a 0x9ec06b404596ea 0x1f343bb86f303ea)) (q (w 0x43c05983050e56 0x261c0228095012e 0x66c0cf88c90b06 0xc0a2809b16ea) (w 0x423080270126 0x16c03d801706f6 0x39407380df0192 0x1fc01082d700fe))))) (q (q (q (q (w 0x125c12a400186aa 0x18340d340278a2a 0x1522022c4ab0a42 0x5aa02dc1dd093e) (w 0xbfc04885490afe 0x1fe28a840509fa 0x1b4a049c1930fe1 0xc36b85170326)) (q (w 0x1b6436484250bce 0x15c0e18ac4812b 0x4dc35740578c4a 0x2ce00d81c88137) (w 0x7a205ac0c90299 0x5d409a40c7884a 0x33600b800304e6 0x2445da81110501))) (q (q (w 0x158c00182d30022 0x2d4c383815d0326 0x1c54001847f04e6 0x29644a94011824a) (w 0x33453180110a16 0x5c092847f16a6 0xb1c285801081c3 0x11fc5a980cd01c2)) (q (w 0x4600b812514c6 0x3365838b0303c5 0x38613089950a09 0x3e2072c9950aa1) (w 0x33407280e107fa 0x187c0088129025a 0xc092815d0302 0x9420e40cd802e)))) (q (q (q (w 0x56c16980db1272 0x14fc0aa86ea804b 0x9406681170b4e 0x7c2012c0110252) (w 0x2654359842307fa 0x4b400b800301e2 0x1bea008c0250022 0x2c1c37c827302ea)) (q (w 0xc09480250022 0x54c0b54011802e 0x26240cd86f10b9a 0xa940de854d00f6) (w 0x24437580e30dc6 0x180c0bc82730236 0x298c54686f900a6 0xc092815d0252))) (q (q (w 0x1c52012c011002e 0x438885a103ba 0x2d4c562804f00c2 0x1423f8273024a) (w 0x5c0018011004a 0x400b80a08003 0x60088025000a 0x10ec46482b501ad)) (q (w 0x146c02e807d0336 0x10ea008c0170006 0xc02e8011056e 0x22a2008c0d3002e) (w 0x682012c0171232 0x287415886d902ae 0x81c59582e30d82 0xf240a640538d92)))))))) (q (q (q (q (q (q (q (w 0x1c4b9810b1046 0x1144227839b0742 0x7942418315004e 0x60433281530926) (w 0x1e28b819f130e 0x1b4436c80a91539 0x9e3698017027e 0xcec26383d70da1)) (q (w 0xe6c56d84e30b72 0x1b3c01386c50092 0x69c326860d000e 0x7cc36486cb0302) (w 0x1b4c171820300f6 0x145c02989610592 0x1ae400b80030dae 0x298c562802500ee))) (q (q (w 0x403b85e70002 0x403b85e6804f 0x92411e83868093 0x1760c186c080a7) (w 0x19a030c001158a 0x54c003804103ea 0x6240be8aa70d9e 0x1b2435d86cb02da)) (q (w 0x1e136851700ee 0x91403ec3b30169 0x74003828b00a6 0x19942e68061051a) (w 0x1ae403d81810336 0x5c00186d70a2e 0x1b642128049004e 0x1e00080770d92)))) (q (q (q (w 0x15c19686590939 0x5f41458249047a 0x80c02a81ed03de 0x9c5628017000e) (w 0x14c03e80fe800f 0x3245c9401d848e 0xecc1da808d029a 0x2541f9801d164e)) (q (w 0x145c00386c5005e 0x298c00b80030dae 0x10940248027158a 0x403b86c90db2) (w 0x1c163805c800f 0x1e5628a630002 0x34c10a84250369 0xac416386c10db2))) (q (q (w 0x40c18ac4803b 0x1040d782d8804f 0x133c10783f907ea 0x4cc0ba86650cbe) (w 0x6040cf80c7032e 0x1b6421285010012 0x1aec365826d0da6 0x1b5c00384ad0a2e)) (q (w 0x5c00180770d92 0x298c012896102da 0x81c1718ac50002 0x74562802512c2) (w 0x298c35c86d7000e 0xc00080770d92 0x133c2f04025802e 0x65c0e280c704e2))))) (q (q (q (q (w 0x1aec36586d9084a 0x298c369851701d6 0x1ec00880170006 0x1b2c17182030da6) (w 0x740758ac50d76 0x5c0018a630d72 0x1ae400e884c8023 0x4411e80170006)) (q (w 0x1b5c00384ad045a 0x32c01280770d92 0x1e0008a63004e 0x142008c11d1519) (w 0x265403b8b0102aa 0x7600380010022 0x84474824b07d1 0x183414882ff0032))) (q (q (w 0x179c04a81a707e6 0x1b14017839d02ba 0x23bc01e801d000a 0x41c00889950d22) (w 0xc0008077000e 0x6440ea4001802e 0x66c2c182750132 0x3ec120884c800b)) (q (w 0x1e06e82c90062 0x18342ac84850d19 0x69c28085630cea 0x14e402281c50302) (w 0xbfc026891d00f6 0xd9c03484ef07e2 0xf41ca83a706e2 0xb401c806f00f2)))) (q (q (q (w 0x1e92008c00f0802 0x133400884bb0126 0x1882008c3f30a36 0x1f1c3be826102ae) (w 0x6638c84bb0ff2 0x1ea00ec1d30019 0x340268097000a 0x1c92002c03d01a6)) (q (w 0x20c0d9887f0632 0xf5c39d81f90992 0x1f0c21681e10f7e 0x19d432680050f92) (w 0x145c0c0866508de 0x158c2cf829116c6 0x69c30f860d04c2 0x115400c85170302))) (q (q (w 0x442cb85a7065a 0xd9c034835d007a 0x1bc1ca83a706e2 0x1ac1f98401005a) (w 0x3bc062880f01ea 0xac4112801b017e 0x11d4007828901aa 0x409e816d040e)) (q (w 0x28a002c0170006 0xb8c07480b7150e 0xa1c01b88d6801b 0x235a007c2e30202) (w 0x32008c2c90596 0x4400780198042 0x402007c001000a 0xa1c54280370032)))))) (q (q (q (q (q (w 0x3c2128b3f05c6 0x37c20f80050002 0x3c0188100801f 0x3e00280af083e) (w 0xb8a00cc005015d 0x9600080190146 0x17c05b888300f1 0x6c06f810101f6)) (q (w 0xb8c0008025006e 0x8403a40198032 0xa405880391726 0xfb457d83cf00e2) (w 0x10c56a402581d2 0x3a4012802d017a 0x1c40588078804b 0x17443a3402781ee))) (q (q (w 0x9c00684270042 0x2ec05b83ed0756 0xa1c44680250116 0x400d801705c6) (w 0x1282006c019000a 0x109c0698215036a 0xd240088adf0e8e 0xb241658b45167e)) (q (w 0x3c00c800d0562 0x3600280170006 0x2cac1438167007d 0x360028001001a) (w 0x140038205007d 0x262c0174007801a 0x1374128400f8086 0x41406f800f0456)))) (q (q (q (w 0x6c01880c301f6 0xfc00b82870112 0x8140028001000e 0x1600280af001a) (w 0x1e0dc812315d9 0x36091800500e5 0x18c389891f0225 0x1edc28582b903fe)) (q (w 0x3e36d843115d6 0x77438583f300fd 0x1682008c541019e 0x66c24080a50212) (w 0x17142e6883b0cca 0xa9c10581710b96 0x124c00887030346 0x5745aa871102a6))) (q (q (w 0xaec0e240198e32 0x8621880f1032e 0x116c38885431311 0x19c3178153009e) (w 0x173432288810af6 0x142432687070572 0x214031819b0356 0x254c0b1800903d6)) (q (w 0x1ec0108019103e 0x1c5448a8431001e 0x1bf4386826d0362 0x5c001815d0db6) (w 0x3410282e30e32 0x140008475000e 0x1c440a98010800f 0xae42a08063123e))))) (q (q (q (q (w 0x2637e84310042 0x54c02d809102d5 0x1c644978aee801b 0x115425f8712801f) (w 0x85438a800f00c6 0xd24213400f8a36 0x13fc1a483868023 0x19d4385855b05a6)) (q (w 0x661588181019e 0x1edc218800f02ba 0x7040e589150a16 0xac400b8003058a) (w 0x3e00286db000e 0xb32010cac10cf5 0x3c00380050546 0x1c0918072800f))) (q (q (w 0xe8c0db4007800a 0x141c00481e504e2 0x247c2ae855b0e22 0x60403181ff0cea) (w 0xae437e815d0e32 0x7fc38c40098862 0x80c004807a801f 0x3c00c82e303e6)) (q (w 0xc381815d0862 0x1c143822d002e 0x245403981450002 0x140398123000a) (w 0x16bc091850a8013 0x2a004c0050012 0x2e2e485a11262 0x3e16182211099)))) (q (q (q (w 0x16940cc82570219 0x9c45e085730c5e 0x7140cb825b057a 0x232432f800f0a02) (w 0x6040cd819f0cea 0x57438c84310016 0x5c001870d0dfa 0x7cc48a828d045a)) (q (w 0xb8c101807b00e6 0xa1c00481450586 0x48c0028001000e 0x72002c00500e6) (w 0x52c0a8857303ae 0x23240ac81470322 0x4f405940078336 0x258c0008089050e))) (q (q (w 0x5fc5a64009800a 0x2e0e480bf0402 0x3e002801b12c5 0x1a7435280d30131) (w 0x2c0004019824e 0x3fa005c00f000a 0x6e00289630b0a 0x71421d88f10ac5)) (q (w 0x1c6c3858563038e 0x145c4b182c70562 0x1a9200ec0170006 0x49c34e86b503f6) (w 0x3f406481a1003a 0xb410680350a2e 0xc1a480a30186 0xb1c2d382b1002e))))))) (q (q (q (q (q (q (w 0x258c00d82cb001e 0x258a00dc001000a 0x7c055401d81be 0x2fc009801d01fa) (w 0x400782dd0392 0x84c00d800512c6 0x4e00289630036 0x3c060832b07dd)) (q (w 0x258c000805f0802 0x98200dc013000a 0xc1200ec41f0a0a 0xf401184c100b2) (w 0x232400e821b00ca 0x145c0c0819b0c3e 0x1ec2d38373041a 0x2cac05683f3013e))) (q (q (w 0xa240c280c30016 0x5c00184eb002a 0x4c00289630002 0x262a005c00f0036) (w 0xb41ba80fb0086 0xb744b180130182 0x14007800b017e 0x64c0a7401d8002)) (q (w 0xbc256818b03be 0x9b400d841f003a 0xc106851707e6 0x2fc00980c1002e) (w 0x4002800f0016 0x1ad4093871a8017 0x6e2a8809c8027 0x6a00ec34f0155)))) (q (q (q (w 0x18c48f401b824e 0x19dc00d85630e22 0x69c0cf861b130e 0x5c00185170136) (w 0xeac008845501b2 0xb8c15880ef003a 0xa400a818501aa 0xfbc1d982ff0656)) (q (w 0x834045800907da 0x2c00780c5002e 0x4600289630002 0x5628482b50475) (w 0x1934068835107a1 0x258c0b380d90302 0x1ec00b80030a2e 0xfc16582e303fa))) (q (q (w 0xb410689630012 0x7e00280010022 0x42c1c381d90d39 0x23c0408127021e) (w 0x8e01e8acf154e 0x1c0ed826f0029 0x51c0cf86950d3a 0x66c46481590262)) (q (w 0x154c12740078a2e 0x14d413081db16aa 0x49c1d287030e22 0xc540ac8147000e) (w 0x11bc04d80d10046 0x193433288c90cbe 0x6040cd819f0c3e 0x145c0f9818702f6))))) (q (q (q (q (w 0x5606c83f3041a 0xe940c6849103ed 0x11bc0a380070292 0x6040cd86651192) (w 0x5c00185170136 0x140408a400781b2 0x8e2488ac10a62 0x1204280802b091d)) (q (w 0x6fc09c40258a62 0x126c26c887f0aba 0x63c21e8455004a 0x8c0c6814902c2) (w 0x199433a88c9130e 0x7d4353869700da 0x49c0c0819b033e 0x29c01040238136))) (q (q (w 0x860e8803d159e 0x1c46280231285 0x5417182b10042 0x145c043822501b2) (w 0x3c00b8003041a 0x244b1808b0a22 0x4405c800507e6 0x5b409d800b0002)) (q (w 0x49c0474007803e 0x63c30740158d56 0x145c0cd88c902b2 0xb1c00b8003041a) (w 0x12a010c00512c6 0x254c2d0802380be 0x8c356402581e2 0x14f4012812713ba)))) (q (q (q (w 0x86c079402381e2 0x258c01e8acf0696 0x10040118020804b 0x2cac163802503e6) (w 0x4008802d000e 0x158a003c00512c6 0x209c13083b30036 0x642b1401b8a0a)) (q (w 0x22641ca818f04c2 0x57c00e801b12aa 0x187c100800f12c6 0x3640d3861b0302) (w 0xc002820d0a2e 0xac40778b4d002e 0x1ec10082e31656 0x1004016801f000e))) (q (q (w 0x4005801107e6 0x52003c00512c6 0x73c268802901da 0x261c068800d034a) (w 0x66c0cf864d0b9a 0xcc0b380d90302 0x145c0458b4d00f6 0x3c00b8003041a)) (q (w 0xa2401f82dd04da 0x244b180010016 0x1c17080050136 0xc3401d80288007) (w 0x5940b48b6b033a 0x5c17083ef0006 0x2ec16e800f0116 0x2c0038289007e)))))) (q (w 0x1400489630002 0x414d80050026 0x8e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h16 h43 h48 h55 h67 h69 h95 h96 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u96 Z1213 96),Z2258,Z3665⟩,⟨(R u1 Z423 1),(R u96 Z1425 96),(R Z2616 u55 55),Z3879⟩,⟨(R Z721 u80 80),Z1752,Z2966,Z3964⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),Z3337,Z4079⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1268,(R u48 Z2330 48),Z3759⟩,⟨(R (R Z559 u67 67) u73 73),Z1479,Z2671,Z3906⟩,⟨(R u16 Z778 16),(R u34 Z1811 34),Z3074,Z3985⟩,⟨(R u69 Z1057 69),(R u48 Z2025 48),Z3506,(R Z4110 u120 120)⟩⟩,⟨⟨Z309,(R u82 Z1322 82),(R u63 (R u48 Z2385 48) 63),Z3803⟩,⟨(R Z613 u80 80),(R Z1526 u32 32),(R (R Z2750 u119 119) u125 125),Z3924⟩,⟨(R u82 Z910 82),Z1866,(R u63 Z3128 63),Z4027⟩,⟨(R u82 Z1107 82),Z2102,Z3561,Z4128⟩⟩,⟨⟨Z380,Z1369,(R (R Z2537 u81 81) u97 97),Z3839⟩,⟨Z654,(R u128 (R u96 Z1650 96) 128),(R (R Z2881 u55 55) u64 64),Z3944⟩,⟨Z952,(R u34 Z1910 34),(R u63 Z3239 63),(R Z4046 u120 120)⟩,⟨(R Z1155 u55 55),Z2198,Z3601,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1231 u120 120),Z2287,Z3683⟩,⟨Z497,(R u96 Z1437 96),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R u16 Z725 16),Z1777,Z2978,(R Z3970 u43 43)⟩,⟨(R u82 Z1011 82),Z1991,Z3376,Z4091⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1286 u73 73) u81 81),Z2337,Z3763⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),Z2700,Z3911⟩,⟨(R u48 (R u16 Z790 16) 48),(R u98 Z1828 98),Z3085,Z4002⟩,⟨Z1064,Z2044,Z3525,(R Z4114 u43 43)⟩⟩,⟨⟨Z320,(R u82 Z1329 82),(R u63 Z2398 63),Z3809⟩,⟨Z618,(R u96 Z1538 96),Z2755,Z3930⟩,⟨Z917,Z1881,(R u63 Z3138 63),Z4031⟩,⟨(R u82 Z1115 82),(R u34 Z2125 34),Z3575,(R Z4132 u126 126)⟩⟩,⟨⟨Z391,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨(R Z667 u73 73),(R u34 (R u1 Z1668 1) 34),Z2912,(R Z3950 u43 43)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1936 98),(R u63 Z3246 63),Z4051⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3620,Z4159⟩⟩⟩,⟨⟨⟨Z185,Z1242,Z2302,Z3703⟩,⟨Z512,Z1449,Z2647,Z3895⟩,⟨Z735,(R (R Z1794 u67 67) u97 97),(R (R Z3017 u124 124) u126 126),Z3975⟩,⟨Z1025,(R (R Z2009 u111 111) u119 119),Z3489,(R Z4099 u124 124)⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1293 18),(R u48 Z2345 48),Z3784⟩,⟨Z599,Z1500,(R Z2722 u55 55),Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R Z3092 u64 64),(R Z4013 u124 124)⟩,⟨Z1076,(R (R Z2063 u112 112) u120 120),Z3539,(R Z4119 u43 43)⟩⟩,⟨⟨Z334,Z1337,(R u48 (R u16 Z2453 16) 48),Z3828⟩,⟨Z630,(R u63 Z1568 63),Z2789,Z3935⟩,⟨Z934,(R u69 Z1888 69),Z3185,Z4036⟩,⟨Z1129,(R u98 Z2151 98),Z3582,(R Z4145 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z1403,(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z704,(R u34 (R Z1729 u2 2) 34),Z2938,Z3955⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z3319,Z4057⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3637,(R (R Z4163 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1256,(R (R Z2325 u111 111) u125 125),Z3738⟩,⟨Z544,Z1469,Z2656,Z3900⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 Z1800 34),(R u63 Z3029 63),(R Z3979 u124 124)⟩,⟨(R Z1048 u5 5),(R u48 Z2016 48),Z3496,Z4106⟩⟩,⟨⟨Z288,(R u18 Z1306 18),(R Z2377 u112 112),Z3791⟩,⟨Z606,Z1510,Z2733,Z3919⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,(R Z3097 u64 64),Z4022⟩,⟨(R u18 Z1089 18),(R Z2088 u43 43),Z3546,(R (R Z4123 u43 43) u126 126)⟩⟩,⟨⟨(R u69 Z341 69),Z1363,Z2511,Z3832⟩,⟨Z647,(R u63 Z1573 63),Z2872,(R Z3939 u126 126)⟩,⟨Z938,(R u69 Z1898 69),(R Z3199 u64 64),Z4042⟩,⟨Z1141,(R u98 Z2158 98),Z3589,(R Z4150 u124 124)⟩⟩,⟨⟨(R Z405 u80 80),(R Z1415 u32 32),Z2594,Z3875⟩,⟨Z716,(R u98 Z1740 98),(R (R Z2960 u123 123) u125 125),(R Z3959 u124 124)⟩,⟨Z995,Z1955,Z3327,(R Z4061 u120 120)⟩,⟨Z1192,(R u48 Z2240 48),Z3645,(R (R Z4167 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u96 Z1216 96),(R (R Z2270 u112 112) u124 124),Z3670⟩,⟨(R u1 Z424 1),(R u96 Z1426 96),(R Z2619 u55 55),Z3880⟩,⟨Z722,Z1765,Z2968,Z3965⟩,⟨(R u82 Z1007 82),(R Z1983 u55 55),Z3339,(R Z4081 u43 43)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1274,(R u48 Z2331 48),Z3760⟩,⟨(R (R Z560 u67 67) u73 73),Z1481,Z2683,(R Z3907 u43 43)⟩,⟨(R u48 (R u16 Z781 16) 48),(R u34 Z1813 34),Z3075,Z3993⟩,⟨Z1058,(R u48 Z2028 48),Z3510,Z4111⟩⟩,⟨⟨Z310,(R u82 Z1323 82),(R u63 (R u48 Z2390 48) 63),Z3805⟩,⟨(R Z614 u80 80),(R u96 Z1527 96),(R Z2751 u125 125),Z3926⟩,⟨(R u82 Z912 82),(R Z1874 u5 5),(R u63 Z3135 63),Z4028⟩,⟨(R u82 Z1108 82),(R (R Z2112 u73 73) u97 97),Z3566,(R Z4129 u120 120)⟩⟩,⟨⟨Z382,Z1381,(R (R Z2538 u81 81) u97 97),Z3854⟩,⟨(R u69 Z658 69),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2883 u55 55) u64 64),Z3945⟩,⟨Z961,(R u34 Z1911 34),(R u63 Z3240 63),Z4047⟩,⟨Z1156,Z2200,Z3603,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1235,Z2297,Z3684⟩,⟨Z498,(R Z1444 u124 124),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R u16 Z726 16),Z1778,Z3001,Z3971⟩,⟨(R u82 Z1012 82),Z1997,Z3465,Z4093⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1287 u73 73) u81 81),Z2339,Z3765⟩,⟨Z593,(R (R Z1497 u95 95) u125 125),Z2706,Z3912⟩,⟨(R u48 (R u16 Z792 16) 48),(R u98 Z1829 98),Z3086,Z4007⟩,⟨(R u69 Z1065 69),(R (R Z2058 u112 112) u120 120),Z3527,(R Z4116 u43 43)⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1331 82),(R u48 Z2446 48),Z3823⟩,⟨Z621,(R u96 Z1540 96),Z2762,Z3932⟩,⟨Z922,(R u69 Z1882 69),(R u63 Z3139 63),(R Z4032 u124 124)⟩,⟨(R u82 Z1120 82),(R u34 Z2134 34),Z3577,Z4142⟩⟩,⟨⟨Z395,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2933,Z3951⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1937 98),(R (R u63 (R Z3247 u55 55) 63) u64 64),Z4053⟩,⟨(R Z1178 u119 119),(R Z2218 u111 111),Z3632,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨Z187,Z1247,Z2309,Z3706⟩,⟨Z518,Z1450,Z2652,Z3896⟩,⟨Z750,(R (R Z1795 u67 67) u97 97),(R u63 Z3019 63),Z3976⟩,⟨Z1038,(R (R Z2010 u111 111) u119 119),Z3491,(R Z4101 u126 126)⟩⟩,⟨⟨(R u69 Z281 69),(R u18 Z1297 18),Z2362,Z3786⟩,⟨Z600,Z1506,(R Z2724 u55 55),(R Z3916 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R Z3093 u64 64),Z4017⟩,⟨(R u18 Z1077 18),Z2064,Z3540,(R (R Z4120 u43 43) u120 120)⟩⟩,⟨⟨Z335,Z1341,(R (R u48 Z2456 48) u64 64),Z3829⟩,⟨Z634,(R u63 Z1569 63),(R (R Z2801 u120 120) u126 126),(R Z3936 u120 120)⟩,⟨Z935,Z1892,Z3194,Z4038⟩,⟨Z1130,(R u98 Z2152 98),Z3585,(R Z4146 u120 120)⟩⟩,⟨⟨Z402,Z1404,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z705,(R u98 Z1735 98),Z2947,Z3956⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z3323,Z4058⟩,⟨Z1182,Z2223,Z3639,(R (R Z4164 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1260,(R (R Z2326 u111 111) u125 125),Z3739⟩,⟨Z545,Z1470,Z2664,Z3901⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1801 34),(R u63 Z3031 63),(R Z3980 u126 126)⟩,⟨Z1051,(R u48 Z2019 48),Z3498,Z4107⟩⟩,⟨⟨Z293,Z1311,(R (R Z2378 u112 112) u126 126),Z3794⟩,⟨Z607,Z1519,Z2745,Z3920⟩,⟨(R u82 Z906 82),Z1852,(R u63 Z3125 63),(R Z4023 u43 43)⟩,⟨(R u18 Z1094 18),Z2091,Z3551,Z4125⟩⟩,⟨⟨(R u69 Z342 69),Z1364,Z2512,Z3833⟩,⟨Z648,(R Z1574 u32 32),Z2875,Z3940⟩,⟨Z941,(R Z1899 u97 97),(R Z3200 u64 64),Z4043⟩,⟨(R Z1151 u55 55),(R u98 Z2160 98),Z3591,(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1420 u32 32),Z2597,Z3876⟩,⟨(R Z718 u80 80),(R u98 Z1742 98),(R (R Z2961 u123 123) u125 125),(R Z3960 u126 126)⟩,⟨(R u82 Z997 82),Z1958,Z3328,Z4062⟩,⟨(R Z1203 u32 32),(R u48 Z2241 48),Z3649,(R Z1203 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u96 Z1222 96),(R (R Z2275 u112 112) u124 124),Z3680⟩,⟨(R u1 Z426 1),Z1428,(R Z2620 u55 55),Z3881⟩,⟨(R Z723 u80 80),(R Z1768 u43 43),Z2969,Z3967⟩,⟨(R u82 Z1008 82),(R Z1984 u55 55),Z3341,Z4083⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1282 u73 73) u81 81),(R u48 Z2332 48),Z3761⟩,⟨(R (R Z562 u67 67) u73 73),Z1490,(R (R Z2694 u120 120) u124 124),Z3908⟩,⟨(R u48 (R u16 Z784 16) 48),(R u98 Z1826 98),Z3079,(R Z3995 u43 43)⟩,⟨(R u69 Z1059 69),(R u48 Z2031 48),Z3517,(R Z4112 u124 124)⟩⟩,⟨⟨Z317,(R u82 Z1325 82),(R u63 (R u48 Z2392 48) 63),Z3806⟩,⟨(R Z616 u80 80),(R u96 Z1528 96),(R (R Z2752 u119 119) u125 125),Z3928⟩,⟨(R u82 Z914 82),(R Z1875 u5 5),(R u63 Z3136 63),Z4029⟩,⟨(R u82 Z1109 82),(R (R Z2115 u73 73) u97 97),Z3572,Z4130⟩⟩,⟨⟨Z385,(R (R Z1389 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3858⟩,⟨(R u69 Z659 69),(R u34 (R u1 Z1663 1) 34),(R (R Z2884 u55 55) u64 64),Z3947⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1916 34),(R u63 Z3242 63),(R Z4048 u124 124)⟩,⟨Z1158,Z2205,Z3609,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z1236,Z2299,Z3686⟩,⟨(R (R Z509 u66 66) u73 73),Z1447,(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨(R u16 Z727 16),Z1780,(R (R Z3012 u124 124) u126 126),Z3973⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),Z3467,(R Z4095 u120 120)⟩⟩,⟨⟨(R u69 Z244 69),Z1288,(R u48 Z2341 48),Z3773⟩,⟨Z594,(R Z1498 u125 125),Z2719,Z3913⟩,⟨(R u48 (R u16 Z795 16) 48),(R u98 Z1836 98),Z3087,(R Z4009 u120 120)⟩,⟨(R u69 Z1069 69),(R (R Z2061 u112 112) u120 120),Z3536,(R Z4117 u43 43)⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1332 82),(R u48 (R u16 Z2448 16) 48),Z3826⟩,⟨Z622,(R Z1551 u126 126),Z2767,Z3933⟩,⟨Z924,Z1886,(R u63 Z3140 63),(R Z4033 u126 126)⟩,⟨(R u82 Z1121 82),(R u98 Z2145 98),Z3579,Z4143⟩⟩,⟨⟨Z398,Z1394,(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨Z702,(R u34 Z1720 34),Z2934,Z3953⟩,⟨Z970,(R u98 Z1938 98),Z3317,(R Z4054 u43 43)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3633,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1248,(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨Z524,Z1455,Z2653,Z3897⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z1796 u67 67) u97 97),(R u63 Z3023 63),(R Z3977 u120 120)⟩,⟨(R Z1044 u5 5),Z2011,Z3493,(R Z4103 u43 43)⟩⟩,⟨⟨(R u69 Z282 69),(R u18 Z1299 18),Z2364,Z3787⟩,⟨Z601,Z1507,(R Z2726 u55 55),(R Z3917 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),(R Z3094 u64 64),Z4018⟩,⟨(R u18 Z1081 18),Z2074,Z3542,(R Z4121 u43 43)⟩⟩,⟨⟨Z336,Z1342,Z2488,Z3830⟩,⟨Z637,(R u63 Z1571 63),(R (R Z2805 u120 120) u126 126),Z3937⟩,⟨Z936,(R u69 Z1893 69),Z3195,(R Z4039 u43 43)⟩,⟨Z1132,(R u98 Z2154 98),Z3586,Z4148⟩⟩,⟨⟨(R Z403 u80 80),Z1410,(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨Z714,(R u98 Z1736 98),Z2958,(R Z3957 u120 120)⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),Z3324,Z4059⟩,⟨Z1186,(R u48 Z2235 48),Z3641,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1262,(R (R Z2328 u111 111) u125 125),Z3756⟩,⟨Z548,Z1471,Z2665,Z3902⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z1802 34),(R u63 Z3036 63),Z3981⟩,⟨(R u69 Z1052 69),(R u48 Z2020 48),Z3500,Z4108⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R (R Z2379 u112 112) u126 126),Z3800⟩,⟨Z611,Z1520,(R (R Z2747 u119 119) u125 125),Z3922⟩,⟨(R u82 Z907 82),Z1854,(R u63 Z3126 63),Z4024⟩,⟨Z1100,Z2093,Z3553,Z4126⟩⟩,⟨⟨Z346,Z1366,Z2513,Z3835⟩,⟨(R u69 Z652 69),(R u128 (R u96 Z1645 96) 128),Z2878,Z3941⟩,⟨Z948,Z1905,(R Z3201 u64 64),Z4044⟩,⟨(R Z1153 u55 55),(R u98 Z2161 98),Z3594,Z4153⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1421 96),Z2603,Z3877⟩,⟨(R Z719 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2964 u123 123) u125 125),Z3961⟩,⟨(R u82 Z998 82),Z1962,Z3333,(R Z4063 u124 124)⟩,⟨(R u96 Z1210 96),(R u48 Z2242 48),Z3651,(R u96 Z1210 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u96 Z1225 96),Z2276,Z3682⟩,⟨Z459,(R u96 Z1432 96),Z2636,Z3882⟩,⟨Z724,(R Z1770 u43 43),Z2977,Z3969⟩,⟨(R u82 Z1009 82),Z1985,Z3352,Z4088⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1285 u73 73) u81 81),(R u48 Z2333 48),Z3762⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1495 u95 95) u125 125),(R (R Z2699 u120 120) u124 124),Z3910⟩,⟨(R u48 (R u16 Z786 16) 48),(R u98 Z1827 98),Z3080,Z3997⟩,⟨(R u69 Z1063 69),Z2041,Z3521,(R Z4113 u126 126)⟩⟩,⟨⟨Z319,(R u82 Z1328 82),(R u63 Z2396 63),Z3808⟩,⟨(R Z617 u80 80),(R u96 Z1529 96),Z2753,(R Z3929 u43 43)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1877 u5 5),(R u63 Z3137 63),(R Z4030 u120 120)⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3574,(R Z4131 u124 124)⟩⟩,⟨⟨Z389,(R (R Z1390 u95 95) u123 123),Z2541,Z3859⟩,⟨(R u69 Z664 69),(R u34 (R u1 Z1666 1) 34),(R Z2885 u64 64),Z3949⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1932 98),(R u63 Z3243 63),(R Z4049 u126 126)⟩,⟨(R Z1176 u95 95),Z2211,Z3613,(R Z4158 u120 120)⟩⟩⟩,⟨⟨⟨Z184,Z1239,Z2300,Z3697⟩,⟨(R (R Z510 u66 66) u73 73),Z1448,(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨(R u16 Z729 16),Z1789,(R (R Z3013 u124 124) u126 126),Z3974⟩,⟨Z1023,(R (R Z2008 u111 111) u119 119),Z3488,Z4097⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R u18 Z1290 18),(R u48 Z2343 48),Z3774⟩,⟨Z595,(R (R Z1499 u95 95) u125 125),(R Z2721 u55 55),(R Z3914 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z3091,Z4011⟩,⟨(R Z1071 u81 81),(R (R Z2062 u112 112) u120 120),Z3538,(R Z4118 u43 43)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1334 82),(R u48 (R u16 Z2450 16) 48),Z3827⟩,⟨Z628,(R u63 Z1566 63),Z2768,Z3934⟩,⟨Z926,(R u69 Z1887 69),Z3182,Z4034⟩,⟨Z1126,(R u98 Z2148 98),Z3581,Z4144⟩⟩,⟨⟨(R Z400 u80 80),Z1398,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨Z703,(R u34 Z1723 34),Z2935,Z3954⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z3318,Z4055⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3635,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1251,(R Z2324 u111 111),Z3735⟩,⟨Z529,Z1464,Z2655,Z3898⟩,⟨(R (R Z772 u80 80) u111 111),Z1799,(R u63 Z3025 63),Z3978⟩,⟨(R Z1046 u5 5),Z2014,Z3495,Z4104⟩⟩,⟨⟨Z287,(R u18 Z1303 18),(R (R Z2376 u112 112) u126 126),Z3789⟩,⟨Z605,Z1509,Z2732,Z3918⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),(R Z3096 u64 64),Z4020⟩,⟨(R u18 Z1087 18),(R Z2086 u43 43),Z3543,(R (R Z4122 u43 43) u124 124)⟩⟩,⟨⟨(R u69 Z340 69),Z1343,Z2499,Z3831⟩,⟨(R u69 Z646 69),(R u63 Z1572 63),Z2871,(R Z3938 u124 124)⟩,⟨Z937,(R u69 Z1894 69),(R Z3198 u64 64),Z4040⟩,⟨Z1135,(R u98 Z2157 98),Z3587,(R Z4149 u124 124)⟩⟩,⟨⟨(R Z404 u80 80),Z1414,(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨Z715,(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3325,Z4060⟩,⟨Z1189,(R u48 Z2236 48),Z3644,(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1265,Z2329,Z3758⟩,⟨Z557,Z1473,Z2670,Z3904⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1810 34),Z3073,Z3983⟩,⟨Z1053,Z2021,Z3505,Z4109⟩⟩,⟨⟨Z308,(R u82 Z1319 82),(R (R Z2381 u112 112) u126 126),Z3801⟩,⟨(R Z612 u80 80),(R Z1521 u32 32),(R (R Z2748 u119 119) u125 125),Z3923⟩,⟨(R u82 Z909 82),Z1860,(R u63 Z3127 63),Z4026⟩,⟨(R u82 Z1103 82),Z2096,Z3559,Z4127⟩⟩,⟨⟨(R Z351 u67 67),Z1367,Z2525,Z3837⟩,⟨(R u69 Z653 69),(R u128 (R u96 Z1647 96) 128),(R (R Z2880 u55 55) u64 64),Z3943⟩,⟨Z950,(R u34 Z1906 34),(R u63 Z3237 63),Z4045⟩,⟨(R Z1154 u55 55),(R u98 Z2163 98),Z3596,(R Z4154 u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z1423,(R Z2615 u55 55),Z3878⟩,⟨(R Z720 u80 80),Z1746,Z2965,Z3963⟩,⟨(R u82 Z999 82),(R Z1979 u55 55),Z3335,(R Z4064 u126 126)⟩,⟨Z1211,Z2253,Z3661,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
