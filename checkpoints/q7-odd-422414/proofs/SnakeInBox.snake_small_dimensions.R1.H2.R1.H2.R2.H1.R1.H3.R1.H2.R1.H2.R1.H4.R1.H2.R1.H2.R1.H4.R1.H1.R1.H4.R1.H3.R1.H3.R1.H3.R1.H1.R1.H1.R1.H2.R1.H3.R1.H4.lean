import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2067716 : Store4 := (node (node (node (node (node (lf 155655) (lf 102816082665643) (lf 16443449557) (lf 3408225)) (node (lf 25840603766799) (lf 16443154611) (lf 958565) (lf 105563317338136)) (node (lf 88520954929301) (lf 103366643826858) (lf 203417436569650) (lf 868387)) (node (lf 35736342732825) (lf 7047028807) (lf 3244315) (lf 16643981379))) (node (node (lf 4764852231) (lf 15906218125) (lf 66526426882121) (lf 3391859)) (node (lf 7674566190327676371080) (lf 101167352135830) (lf 127008761233574) (lf 102265050841116)) (node (lf 1269787) (lf 95509714816837451367415836) (lf 1135041811574325428) (lf 15369355310)) (node (lf 352291) (lf 5436448843) (lf 3309863) (lf 16107044954))) (node (node (lf 9740205152083657170950) (lf 12953444497) (lf 1558295504352788506) (lf 3416479)) (node (lf 10182981059645284720658) (lf 106115288719541) (lf 7315742795) (lf 12214255646)) (node (lf 85772310036618) (lf 139100905906333) (lf 1711436585126035516) (lf 131953610063926)) (node (lf 1876141) (lf 1712327) (lf 3408193) (lf 16643981413))) (node (node (lf 11476770955) (lf 92484965266054652776169490) (lf 138553297895628) (lf 9664413712)) (node (lf 47832446984211) (lf 7084382990303170461848) (lf 925803) (lf 12215148598)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 3514795) (lf 12885606464)) (node (lf 8486285992611741450374) (lf 50033618231379) (lf 3244369) (lf 8486285992611741450374)))) (node (node (node (lf 1204359) (lf 837764100167843978) (lf 48934106587159) (lf 3539297)) (node (lf 96216999387275) (lf 16443154581) (lf 2007269) (lf 10201333784)) (node (lf 119307280507017) (lf 1548349) (lf 8389599349) (lf 16643981347)) (node (lf 53328528744465) (lf 5973286921) (lf 3522845) (lf 827478))) (node (node (lf 10134560903) (lf 3154436111) (lf 66526963769417) (lf 3342709)) (node (lf 3422724115) (lf 35737953558581) (lf 108807456308923179341512744) (lf 10469720092)) (node (lf 50029859676187) (lf 139101174472891) (lf 1693419988130136120) (lf 136351119769646)) (node (lf 1400995) (lf 7315529805) (lf 3359031) (lf 1876064))) (node (node (lf 92919001391241) (lf 16174817453) (lf 68725987057755) (lf 3383707)) (node (lf 99516339626131) (lf 106115288719513) (lf 1941613) (lf 704542)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 139104597278908) (lf 12482797626)) (node (lf 30239724199943) (lf 114362766901390) (lf 3547567) (lf 15435907174))) (node (node (lf 13624369291) (lf 102816619585683) (lf 53332555800657) (lf 126453501706256)) (node (lf 47832446984199) (lf 1531963) (lf 876591) (lf 12886237248)) (node (lf 1288046537603203086) (lf 1745101) (lf 3293449) (lf 15369502784)) (node (lf 7046897705) (lf 5839151123) (lf 3424599) (lf 7046897705)))) (node (node (node (lf 1335443) (lf 7315234829) (lf 1540278906820018198) (lf 3178857)) (node (lf 11745222795) (lf 1396146674501828630) (lf 6913024071) (lf 131951596797976)) (node (lf 119307817394313) (lf 68723839311931) (lf 68727597867061) (lf 100067235512366)) (node (lf 106113677893785) (lf 14564335817) (lf 3473695) (lf 16107044950))) (node (node (lf 13355835527) (lf 11745419407) (lf 136903761928345) (lf 3424633)) (node (lf 5570453523) (lf 66524279136281) (lf 136904835915977) (lf 126454307012636)) (node (lf 50029859659795) (lf 139100906021037) (lf 136905574121656) (lf 12214362166)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 3211577) (lf 16643981408))) (node (node (lf 1006739467) (lf 16174620817) (lf 68725987057749) (lf 9663963152)) (node (lf 1237015) (lf 136901614297241) (lf 110016382146554406048989228) (lf 1875998)) (node (lf 121506840682651) (lf 12953559225) (lf 3187075) (lf 12483076154)) (node (lf 127005338443943) (lf 62128917192721) (lf 3260741) (lf 16107044970))) (node (node (lf 112710479093899) (lf 3557187605) (lf 1585320401054597152) (lf 138548129792016)) (node (lf 100065759912082) (lf 1414163272303001626) (lf 7584194665) (lf 737315)) (node (lf 35736342749213) (lf 1630279) (lf 3457297) (lf 136352327729216)) (node (lf 15637749927) (lf 6241820755) (lf 3359067) (lf 15637749927)))) (node (node (node (lf 2617319431) (lf 15906218155) (lf 48934106603545) (lf 3211631)) (node (lf 10035172900632860393480) (lf 101717107957911) (lf 127558852821190) (lf 10469269532)) (node (lf 7969822190145161576596) (lf 68723839311917) (lf 136905641074869) (lf 11677646894)) (node (lf 105563922071696) (lf 1663051) (lf 3227941) (lf 827482))) (node (node (lf 7305658333200028598407) (lf 16174669997) (lf 51133398212635) (lf 3187075)) (node (lf 10403111059) (lf 66524816023593) (lf 136904835670185) (lf 138548935098396)) (node (lf 85231410240267290920763402) (lf 106115557073053) (lf 68727329235005) (lf 12214640694)) (node (lf 1417385) (lf 14027432077) (lf 3522875) (lf 868453))) (node (node (lf 2885804043) (lf 1080959579624636560) (lf 105181121517887267174711324) (lf 102264245534736)) (node (lf 47830836387863) (lf 106115288604825) (lf 139104127393965) (lf 16643981342)) (node (lf 8117414157133615939732) (lf 614467) (lf 3350935) (lf 131953878499386)) (node (lf 127005875364007) (lf 16174948553) (lf 3211591) (lf 138554572243056))) (node (node (lf 918828891648401546) (lf 7852171285) (lf 15302680738) (lf 10939990040)) (node (lf 48929945346069) (lf 103916399648923) (lf 16175177961) (lf 1335397)) (node (lf 53328528793625) (lf 15503777927) (lf 3375385) (lf 786499)) (node (lf 15637881001) (lf 6241820693) (lf 3539291) (lf 15637881001))))) (node (node (node (node (lf 155659) (lf 102815948431499) (lf 14564368533) (lf 3440993)) (node (lf 25840603750411) (lf 12685090997) (lf 1876195) (lf 10201096216)) (node (lf 119307280507029) (lf 103366643826842) (lf 203417436438578) (lf 1335402)) (node (lf 53328528777241) (lf 5973352521) (lf 3326235) (lf 16912449603))) (node (node (lf 2617434119) (lf 1433647) (lf 48934106505241) (lf 3424627)) (node (lf 1204243) (lf 101167352037526) (lf 1908841) (lf 105563585773596)) (node (lf 17044376608787) (lf 106115557187765) (lf 2039929) (lf 126455514972206)) (node (lf 417827) (lf 6241755211) (lf 3457327) (lf 16643981402))) (node (node (lf 84122371432583) (lf 16174817455) (lf 1810525) (lf 3441021)) (node (lf 10182981059645553156114) (lf 101717107974297) (lf 59930565173323) (lf 12482723870)) (node (lf 102264984453258) (lf 9298023808194401697964) (lf 139104664527069) (lf 136351656640566)) (node (lf 1876149) (lf 1712271) (lf 3440961) (lf 16644874360))) (node (node (lf 13624254603) (lf 102816619602099) (lf 121510263619740) (lf 9664462864)) (node (lf 30238650327047) (lf 9150449853405433594024) (lf 925799) (lf 12482723875)) (node (lf 1288047087694594070) (lf 1679561) (lf 3547567) (lf 12885639232)) (node (lf 1384489) (lf 6107603027) (lf 3342675) (lf 1384489)))) (node (node (node (lf 1335431) (lf 1417261) (lf 1540279456911474758) (lf 3162467)) (node (lf 9731956875) (lf 9002857885867424759956) (lf 1892455) (lf 15369175064)) (node (lf 101715631349909) (lf 35738222026805) (lf 8121131093) (lf 16644333688)) (node (lf 53330676293657) (lf 7047028745) (lf 3359007) (lf 1876054))) (node (node (lf 11208302727) (lf 1360112928808026126) (lf 66526963769369) (lf 3252619)) (node (lf 1812127763) (lf 35737953558569) (lf 136905372803303) (lf 10469769244)) (node (lf 50029725442059) (lf 103916399665309) (lf 1693419987324829752) (lf 138550143057966)) (node (lf 1466531) (lf 5436448781) (lf 3424567) (lf 15435874400))) (node (node (lf 110511187435657) (lf 16174653585) (lf 53332555816989) (lf 83572547584016)) (node (lf 99516339658901) (lf 136902151184567) (lf 68727060930667) (lf 737310)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 139104060407996) (lf 12482953274)) (node (lf 56628540203047) (lf 1712209) (lf 3178821) (lf 131956831289446))) (node (node (lf 7453250302387237781643) (lf 819754100241744018) (lf 1585320401323098192) (lf 9664544784)) (node (lf 100615582834835) (lf 33539064487979) (lf 843823) (lf 1335363)) (node (lf 1318945) (lf 1876173) (lf 3244301) (lf 126456722931776)) (node (lf 1384615) (lf 102157552558725185994768402) (lf 3490135) (lf 1384615)))) (node (node (node (lf 89070240874630) (lf 1417387) (lf 1777753) (lf 3211625)) (node (lf 11745222791) (lf 1396146674501730326) (lf 6913024039) (lf 136349643374616)) (node (lf 119309428072601) (lf 68723570860061) (lf 112434676557187076642734132) (lf 102266258800686)) (node (lf 106113677893777) (lf 15638077641) (lf 3490079) (lf 16643981398))) (node (node (lf 11208417415) (lf 96218677297294) (lf 136354006204616) (lf 3449251)) (node (lf 10134659219) (lf 35737953542169) (lf 136904835915945) (lf 10469851164)) (node (lf 32437673615371) (lf 139100906021021) (lf 136905573990584) (lf 12214517814)) (node (lf 1384611) (lf 15906480331) (lf 3359035) (lf 16912449632))) (node (node (lf 1812045835) (lf 16174817425) (lf 68725987057741) (lf 10939924496)) (node (lf 17044108140563) (lf 106115288703129) (lf 139104396091597) (lf 15435874334)) (node (lf 121508719763613) (lf 12953559201) (lf 3227907) (lf 15369453626)) (node (lf 100616656707719) (lf 12396716465226405969936) (lf 3293509) (lf 16643981418))) (node (node (lf 95118293082253) (lf 7852171315) (lf 1859683) (lf 85772107743256)) (node (lf 100065759912070) (lf 1414163272302936090) (lf 7584194641) (lf 1335386)) (node (lf 53328528793629) (lf 12027736542807803314182) (lf 3178773) (lf 138551351017536)) (node (lf 1515689) (lf 7852433491) (lf 3391835) (lf 1515689)))) (node (node (node (lf 4764803079) (lf 1548461) (lf 53332287348809) (lf 3285391)) (node (lf 10035389081661512728588) (lf 101717107859607) (lf 127558852821158) (lf 10940022812)) (node (lf 7969822186296669536392) (lf 68723839311901) (lf 139104664330421) (lf 11677679662)) (node (lf 105563922038928) (lf 12175328511995280900106) (lf 3309861) (lf 1876058))) (node (node (lf 13745036271623) (lf 12953444521) (lf 1558296054712647754) (lf 3219847)) (node (lf 12013723795) (lf 66524816023577) (lf 8855486620552901755048) (lf 286750)) (node (lf 85232590957988797898440714) (lf 139101174472877) (lf 1711436585663037532) (lf 15369420854)) (node (lf 1482921) (lf 15906611405) (lf 3309885) (lf 1876074))) (node (node (lf 5033287691) (lf 1466419) (lf 105181121531399715324264476) (lf 105562780467216)) (node (lf 47832447000599) (lf 136902151184553) (lf 1080994217999302828) (lf 16912449566)) (node (lf 8117414157133615939724) (lf 680003) (lf 3416479) (lf 136351925076026)) (node (lf 127005338427527) (lf 14027399313) (lf 3342663) (lf 138555109113976))) (node (node (lf 1171471) (lf 12416622771) (lf 827491) (lf 95667712540696)) (node (lf 84628054144109948558278664) (lf 103916399583387) (lf 132506990739664) (lf 1876131)) (node (lf 35736342749201) (lf 126457260597382) (lf 3424537) (lf 15435874371)) (node (lf 15637749897) (lf 7852433429) (lf 3244381) (lf 15637749897))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816082649227) (lf 16443482325) (lf 3490145)) (node (lf 25840603750407) (lf 16443187381) (lf 1908965) (lf 10201251864)) (node (lf 101715631349911) (lf 103366643761306) (lf 203416228479026) (lf 16107044899)) (node (lf 53328528777233) (lf 7047094345) (lf 3391773) (lf 737366))) (node (node (lf 4764917767) (lf 3154468903) (lf 66526426882073) (lf 3506547)) (node (lf 1543675923) (lf 100617260679318) (lf 66528037642313) (lf 10469531676)) (node (lf 17044376608779) (lf 106115557187757) (lf 1693419988130267224) (lf 11677810734)) (node (lf 811043) (lf 7315497035) (lf 3522863) (lf 16912449626))) (node (node (lf 92919001325703) (lf 16174669969) (lf 53332555817045) (lf 3506557)) (node (lf 86321931657363) (lf 136901614297269) (lf 7181459531) (lf 12885426206)) (node (lf 1286173) (lf 9298010295745849426076) (lf 139104597410012) (lf 138550679928886)) (node (lf 1026919682631073954) (lf 1663175) (lf 3506497) (lf 16912449637))) (node (node (lf 10403045515) (lf 100617462112403) (lf 138553297895580) (lf 9664503824)) (node (lf 47830836371463) (lf 9150418326558640242840) (lf 925743) (lf 12483584058)) (node (lf 1288047087694594062) (lf 1745097) (lf 3383707) (lf 12885688384)) (node (lf 7046766631) (lf 6107619411) (lf 3359063) (lf 7046766631)))) (node (node (node (lf 1204363) (lf 4094009357) (lf 1540279456911474710) (lf 3195235)) (node (lf 9731956871) (lf 1499191) (lf 7047274595) (lf 126454038577176)) (node (lf 119307817394325) (lf 35738222026797) (lf 8389566549) (lf 16912449571)) (node (lf 53330676293649) (lf 14564270279) (lf 3408159) (lf 15435874390))) (node (node (lf 10134610055) (lf 11745452199) (lf 103972048106303450790821912) (lf 3375481)) (node (lf 3422773267) (lf 35737953558553) (lf 132506789404873) (lf 10469810204)) (node (lf 50031738724379) (lf 139100906021045) (lf 136905641238745) (lf 102266795671606)) (node (lf 1859747) (lf 6241755149) (lf 3506487) (lf 868448))) (node (node (lf 900812294115631238) (lf 12953395345) (lf 68725718605901) (lf 85771570872336)) (node (lf 117108525703317) (lf 101717107875993) (lf 68727060930637) (lf 786462)) (node (lf 88521223397525) (lf 175926223011872) (lf 1139544861982818492) (lf 12482986042)) (node (lf 88859811084653856798556166) (lf 53331750395921) (lf 3195205) (lf 136354877866086))) (node (node (lf 9887797121270329483274) (lf 837768498751226002) (lf 1585320401323098144) (lf 131951059927056)) (node (lf 100615582834823) (lf 33539064487963) (lf 1648379043383132206) (lf 704547)) (node (lf 18144022470681) (lf 1876181) (lf 3244303) (lf 12885770304)) (node (lf 12416524455) (lf 1736915) (lf 3539287) (lf 12416524455)))) (node (node (node (lf 1105927) (lf 12684992683) (lf 53332287348821) (lf 3244397)) (node (lf 783705509597364358) (lf 1396146124410372118) (lf 6912794663) (lf 138548666662936)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 139104933028053) (lf 105564793733166)) (node (lf 106113677861009) (lf 15638143177) (lf 3522847) (lf 16912449622))) (node (node (lf 13355901063) (lf 12953444525) (lf 119311240331416) (lf 3506553)) (node (lf 10403094675) (lf 66524816023605) (lf 136905372803273) (lf 131951865233436)) (node (lf 50029859659787) (lf 106115557138589) (lf 136904768684216) (lf 12214550582)) (node (lf 1417379) (lf 13758980237) (lf 3391803) (lf 15435874405))) (node (node (lf 2885787659) (lf 864786797510852752) (lf 68725987057693) (lf 95667175669776)) (node (lf 17044108140551) (lf 136902151184565) (lf 139104396091565) (lf 868382)) (node (lf 6936696433977169445004) (lf 106115490054304) (lf 3293443) (lf 126456320278586)) (node (lf 127005875314855) (lf 16174948557) (lf 3342661) (lf 16912449642))) (node (node (lf 112710479126669) (lf 4094107701) (lf 7181492323) (lf 10200793112)) (node (lf 100065692762246) (lf 1414162721943142426) (lf 7584161873) (lf 786467)) (node (lf 18144022437905) (lf 15503794375) (lf 3277077) (lf 704579)) (node (lf 1384585) (lf 5704933397) (lf 3440987) (lf 1384585)))) (node (node (node (lf 1543626759) (lf 1941677) (lf 66526963769431) (lf 3482023)) (node (lf 10035389081661512728584) (lf 100617327796375) (lf 1044962122311188646) (lf 95667980976156)) (node (lf 7969822190145161576584) (lf 68723570810909) (lf 1135043461982748852) (lf 11677728814)) (node (lf 1335331) (lf 13691871370) (lf 3326245) (lf 15435874394))) (node (node (lf 22541666230281) (lf 11745435793) (lf 1558296054712647706) (lf 3375485)) (node (lf 12013756563) (lf 66524279021593) (lf 9150666052578913616040) (lf 1335326)) (node (lf 102814874558611) (lf 139101174472861) (lf 1711436585663037500) (lf 126456051843126)) (node (lf 1876137) (lf 15906480269) (lf 3350935) (lf 16107044965))) (node (node (lf 5033385995) (lf 3959873587) (lf 139103053717661) (lf 9664225296)) (node (lf 30238650327059) (lf 136902151184537) (lf 1135037413527748780) (lf 11678277678)) (node (lf 8117414155484147122316) (lf 811075) (lf 3449251) (lf 138550948364346)) (node (lf 127005875298439) (lf 16174948497) (lf 3162443) (lf 127005875298439))) (node (node (lf 17043571204107) (lf 12685058227) (lf 860261) (lf 100065759117336)) (node (lf 84628054252200188107210772) (lf 102816351084699) (lf 7852417075) (lf 15435874339)) (node (lf 53328528793617) (lf 1646665) (lf 3490073) (lf 868419)) (node (lf 1400875) (lf 14564368595) (lf 3318163) (lf 1400875))))) (node (node (node (node (lf 1138823) (lf 783720904639398026) (lf 16443416725) (lf 3514795)) (node (lf 9961448974183116652550) (lf 16443220149) (lf 1941733) (lf 10201284632)) (node (lf 119307817394327) (lf 102816283967642) (lf 2007157) (lf 16107462768)) (node (lf 53330676293661) (lf 5436416009) (lf 3490077) (lf 786518))) (node (node (lf 4765048839) (lf 3154468879) (lf 66526963769429) (lf 3539315)) (node (lf 1812111379) (lf 1515577) (lf 66528037642281) (lf 10469687324)) (node (lf 32437673631771) (lf 106115557187741) (lf 1693419988130267192) (lf 131953073193006)) (node (lf 1368227) (lf 6241787981) (lf 3326259) (lf 827488))) (node (node (lf 110511187370119) (lf 12953428113) (lf 53332555817037) (lf 3539325)) (node (lf 99516071190675) (lf 106115288719529) (lf 7181459499) (lf 548894)) (node (lf 51131384569883) (lf 9298023808193998979228) (lf 139104597409980) (lf 105565599039546)) (node (lf 1368103) (lf 1630351) (lf 3522881) (lf 16913309820))) (node (node (lf 11476885643) (lf 102816485367955) (lf 138553297830044) (lf 15369109520)) (node (lf 47832447049751) (lf 9150449853405299277976) (lf 876647) (lf 12885426211)) (node (lf 1288047087694561294) (lf 1876169) (lf 3178761) (lf 12885729344)) (node (lf 3825541129) (lf 50033618214931) (lf 3408215) (lf 3825541129)))) (node (node (node (lf 1335435) (lf 7315365933) (lf 1540279456911376406) (lf 3309923)) (node (lf 11745239183) (lf 1396146674501828646) (lf 7047274535) (lf 10201415704)) (node (lf 119307280490633) (lf 35738222026781) (lf 68727597867093) (lf 16912769148)) (node (lf 88521223381137) (lf 15638012103) (lf 3440927) (lf 868438))) (node (node (lf 11208351879) (lf 11745452175) (lf 136903762026649) (lf 3408249)) (node (lf 5570256915) (lf 66524816023607) (lf 132506789404841) (lf 15369207836)) (node (lf 32437673615379) (lf 103916399599773) (lf 136905574121688) (lf 105565330604086)) (node (lf 827437) (lf 7315496973) (lf 3522871) (lf 16107044960))) (node (node (lf 1138699) (lf 16174817449) (lf 68725718605853) (lf 9663922192)) (node (lf 954862087519248530) (lf 136901614297257) (lf 68727060930605) (lf 827422)) (node (lf 103914654638235) (lf 175926222979104) (lf 3162371) (lf 12483035194)) (node (lf 100617059377319) (lf 53331750363153) (lf 3227973) (lf 138553901154406))) (node (node (lf 86321394720907) (lf 1482805) (lf 1585320401323032608) (lf 136349106503696)) (node (lf 83573018345606) (lf 1414163272303001642) (lf 1974385) (lf 1335382)) (node (lf 18144022470673) (lf 125358554317000) (lf 3375377) (lf 131954281152576)) (node (lf 11342766217) (lf 5973385299) (lf 3293529) (lf 11342766217)))) (node (node (node (lf 1006706695) (lf 11611234445) (lf 66526426882133) (lf 3309933)) (node (lf 1187857) (lf 101717107957927) (lf 128108608413863) (lf 10469228572)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 139104933028021) (lf 11677491246)) (node (lf 88521156264080) (lf 15638012041) (lf 3178789) (lf 786522))) (node (node (lf 13356032135) (lf 11745468561) (lf 51133398278171) (lf 3539321)) (node (lf 12013707411) (lf 35737953443865) (lf 136905372803241) (lf 136349911810076)) (node (lf 50031738740763) (lf 139101174472885) (lf 2072701) (lf 12214599734)) (node (lf 1482915) (lf 14832771277) (lf 3506491) (lf 15436914790))) (node (node (lf 1812062219) (lf 1080969475363537064) (lf 68725718491165) (lf 100065222246416)) (node (lf 30238650343447) (lf 136901614280857) (lf 132507057627309) (lf 16107044894)) (node (lf 8117288054694580748428) (lf 581699) (lf 3326211) (lf 12483117114)) (node (lf 100617059360903) (lf 14027432081) (lf 3162439) (lf 136355548954736))) (node (node (lf 112711552966797) (lf 7852204085) (lf 106993846205060452603936802) (lf 10200834072)) (node (lf 1253401) (lf 103916399648939) (lf 132507057856721) (lf 1335392)) (node (lf 35736342749209) (lf 13490512007) (lf 3326229) (lf 737347)) (node (lf 1908905) (lf 7852499029) (lf 3490139) (lf 1908905)))) (node (node (node (lf 2617368583) (lf 15906349229) (lf 53332287348761) (lf 3359091)) (node (lf 10035389081661512712200) (lf 101167352135846) (lf 127558852591782) (lf 100066027552796)) (node (lf 7969822190145161560200) (lf 68723570745373) (lf 1117027413064843444) (lf 11677769774)) (node (lf 319523) (lf 1679437) (lf 3162407) (lf 868442))) (node (node (lf 40133852274697) (lf 16174669993) (lf 1558296054712582170) (lf 3391869)) (node (lf 7748434236364146507923) (lf 94300641405253634983526424) (lf 7315742819) (lf 11677319198)) (node (lf 102814874558603) (lf 139100905971869) (lf 1711436585662906428) (lf 12214681654)) (node (lf 1482925) (lf 8707854109071898132620) (lf 3375425) (lf 16108003440))) (node (node (lf 10403029131) (lf 3691405331) (lf 139103053652125) (lf 9664380944)) (node (lf 47830836371475) (lf 136901614182553) (lf 9298240007367613317292) (lf 12214255651)) (node (lf 8117414157133615890572) (lf 630857) (lf 3482023) (lf 12885450816)) (node (lf 6715398561535624495238) (lf 1080978823225868432) (lf 3342667) (lf 6715398561535624495238))) (node (node (lf 17043571204103) (lf 12148170901) (lf 893029) (lf 102264782405656)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 203417436569682) (lf 15436374118)) (node (lf 53330676293663) (lf 5436416071) (lf 3522841) (lf 16107044931)) (node (lf 32438747488267) (lf 14832836821) (lf 3375457) (lf 32438747488267))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8a1c8c39106dd 0x1c9a3eec7cb09ca 0x1f763ee84e309d6 0x16fc2c5c6490b15) (w 0x16fa3f0c1630fbf 0x1f7c1a647e38c92 0x1f9e09b81628fcb 0x1e8c36c875b02fe)) (q (w 0x171e2b185c68fd3 0x15842e247eb869e 0x18c23f6c593069e 0x1fc62e187ef8c66) (w 0x180a3f9c1370e9d 0x1fde31887f58c66 0x17fa3fcc17f08e1 0x192431647fb8b16))) (q (q (w 0x1ffe32485fe8ffb 0x19a22d9c6490b65 0x193a400c7cb07a2 0x19a2401c6d707a2) (w 0x1ff42d448058102 0x201e15382a08ffb 0xf6e1eb83db06dd 0x1652404c7f70a51)) (q (w 0x75c15145958ac6 0x112c35a480b81da 0x18742c8480d8f42 0x39c3f3480f8b46) (w 0xd2c18786a89023 0x205607582a09027 0x1f2a40bc0d10541 0x5923e5c4e109ce)))) (q (q (q (w 0x206e0bf8819826e 0x20760bf817b0cc5 0x59a40fc2af051d 0x16fa410c17901ae) (w 0x76424d48238b66 0x1cbc3b584ab104b 0x209e3b8876f0e2a 0x20a61a687df02cd)) (q (w 0x1802415c2d30389 0xc0a416c63f0c82 0x1bbc009482f8666 0x20ce2b2863c9063) (w 0x1714302c6070c09 0x16ae2ae85aa906b 0x170241bc7fb08dd 0xd3441cc63f0c82))) (q (q (w 0x17c632485f09077 0x15842db483d8bfe 0x16d632085b4907f 0x4a41fc83f0bed) (w 0x4f409f86f38de6 0x17c431e48418e9a 0x211638780129087 0x4a374c6e90025)) (q (w 0x1b9400946f78dee 0xd1610d83448dcb 0x16741b085590ba9 0xb6616c882a908f) (w 0x168a415c8350699 0x1bec009455f8abe 0x19242d445a386de 0x21263f885288df7))))) (q (q (q (q (w 0x16fa425c5c70699 0x213e149884d8df6 0x1512428c5610b59 0x17a2429c4870912) (w 0x215e2c788558c66 0x19242f24859881e 0x163a42ec62d10b7 0x2e407a485f8b56)) (q (w 0x1b86370801290c3 0x1e4a2d2c5630b49 0x218e3b08733055e 0x1d0a432c1d90549) (w 0x219e39b8733083a 0x18fa434c85b0bfd 0x15842c9486b8c82 0x164e3f185e48ac3))) (q (q (w 0xabc3d845e5869a 0x7123f1c7370eca 0x1bbc0e2486d846a 0x172c1b046ef8f16) (w 0x6a40d5830090df 0x121c244854690e3 0xb6643882d910e7 0x1c3e3e3870f0389)) (q (w 0x15660d885590b39 0x167610280910465 0x21c62ad86210a05 0x4c43ac0650465) (w 0xc1418080bd052e 0x8ec43648778402 0xc94109830090db 0xc0c033830090f3)))) (q (q (q (w 0x1c7410286f690f7 0x21fe32085f290fb 0x220e21e88818bce 0x22163e784ab0fb1) (w 0x1f62443c3e50879 0x1e32444c72b0486 0xa7a445c7910956 0xa7a446c1a70356)) (q (w 0x21640b3488f84fa 0x764447886c9123 0x138436a486d911a 0x764119488d8dae) (w 0x224e1f2879c911f 0x4a44ac2050465 0x1d5a44bc6c30b3a 0x226e389889989d2))) (q (q (w 0xc1244ec7ed02cd 0x4a43ac20510ea 0x11d43d646dd8dba 0x228613f80ce913f) (w 0x228e35581290f2d 0x1f420f0c1a703c1 0xc02452c4e709c6 0x14c2453c32304c6)) (q (w 0xa82454c4850912 0x1c9a455c0eb04d2 0x1c92393c7d109d2 0x1c9c456c4e509c2) (w 0x1c6420e87288e4f 0x1c7427487ac915f 0x1ecc22787969163 0xda41ef48b38d56)))))) (q (q (q (q (q (w 0x142429443df86ca 0x188a45ac55d0c62 0x192430f46238c66 0x22de284853e8c93) (w 0x17042adc55b0c7e 0xd2a45dc34b1173 0x187a45ec53f1072 0x1574321461f9066)) (q (w 0x13722aec6310a7e 0xa0c1814631890e 0x21ac317464384f6 0x20ce41182f08c5f) (w 0x165c45fc6390a9d 0x14a2460c1b1000a 0x10ac294450b8a16 0x231628486d89187))) (q (q (w 0x1882463c3090605 0x16fc1a646218c82 0x231646286da9193 0x153e2a8854f0009) (w 0x15462b285a90521 0x159614987fd0a55 0x1ff611982130411 0x8ca465c25d0521)) (q (w 0x1ff63fe81a70352 0x233615682af0d25 0x1c52411c82305e5 0xdba467c711055e) (w 0x97417a48d187b2 0x158e2b185b891a7 0x14ea2dcc2b11185 0xabc1a748c388aa)))) (q (q (q (w 0x141c184854891ab 0x110c283854891af 0x236e26484fa91b3 0x177246ec4050a95) (w 0xca42a445dd8c72 0x2386158877091bf 0xdba471c3750931 0xa1429048e587fe)) (q (w 0x14a2473c52f0a6a 0x23ae28488e9884a 0x4a476c1f70a69 0x22fc2e546798cf2) (w 0x4a45fc361000a 0x7cc17241b38366 0xc9418242e586aa 0x211e42381b091df))) (q (q (w 0x11b2478c4010a89 0xda4233482b9056 0xf44238446588ca 0x14bc0fc853288cf) (w 0x1c44040865691e7 0x23de3fd846c91eb 0x3640b148f982c6 0x23f613282a091f7)) (q (w 0x3fa47fc6410b19 0x59a01ec03d057a 0xd2a15ec29110be 0x21241a549018636) (w 0x13761dd84dc9093 0x21a6207886908e1 0x17ca481c19106a9 0x10fc3f385f391fe))))) (q (q (q (q (w 0xf8445f48ff826e 0xaec1a7490587ce 0x13ec10e84dc920f 0xa04143830089bb) (w 0x242e3fd84709213 0x2162486c12702c5 0x243e47d80d9083e 0x8ca488c449087d)) (q (w 0x20f4236491383d6 0x16f42ef4915887a 0x177e002839b0aae 0xa42428c8510bd5) (w 0x245e0b1885f90be 0x17a62f487f508d9 0x10343fac85702cd 0x242e48581629233))) (q (q (w 0x39c42cc85902c5 0x754257849a9237 0x247e199869c923b 0x24860e982cd0545) (w 0xd82491c3271205 0xcf448145d58baa 0x11b43ff85a8924b 0x20e42a045a98522)) (q (w 0x20e603d81668fff 0x17aa493c4f70a5d 0x171c48045eb8c0e 0x17242d749298c12) (w 0x24ae18982f08b5f 0x18fe320863f0a81 0xf22496c5af0529 0x104c236437b86f6)))) (q (q (q (w 0xa8401981e0925f 0x39c0b14931853e 0x182c31c85ca9267 0x7cc15145cb86c2) (w 0x1c541298654926b 0x103249bc17f02fa 0x7b429a493990aa 0x126a49dc4b30936)) (q (w 0x173c1b0493d83aa 0x24fe1bc84a08b9f 0x12ea4a0c4ab0a5d 0x141c29f494383e2) (w 0x251e09b843e928b 0x1c4a2e9c5d306c1 0x247e09b8129123e 0xa422fbc6070bed))) (q (q (w 0x24a4236494981ce 0x252e25185249253 0xa7a4a6c4ab09f5 0x14ca4a7c2a10066) (w 0x2dc45049518596 0x9b60d5826c9143 0x147a0efc1a703bd 0x1224290451f8912)) (q (w 0x11e60d684788a43 0x822135c1ab04d5 0x6a410342098352 0x1476244851c840f) (w 0x12ea26dc48709b5 0x121425e44bb890a 0x137e24384de897b 0xe6a254c47d0951))))))) (q (q (q (q (q (q (w 0x1204289439b86b2 0x9860d182608a27 0xfaa268c47f09a1 0x67c0e643eb86b6) (w 0xdce1ab8372839b 0x248223bc1a508ed 0xd44436492181da 0x177e1ac85de90db)) (q (w 0x241244bc6bd112d 0x6d443b490586b6 0x15562aa800490ef 0x122abc5570009) (w 0x165c0d840058aa6 0x165e2cc81b08aa7 0xd820d8c59b0361 0x17441b045998b9a))) (q (q (w 0x13b630c84ec86c3 0x15ea2c2c6410b09 0x18742b8457b8c66 0x15f6303857c8ae3) (w 0x15fa2c3c6070b0d 0x17242c4457f8b92 0x166e31c860a8b13 0x167a2e4c6390bad)) (q (w 0x18ec306459f8c72 0x166631d85988b9b 0x165a002c62b0009 0x18ac2e745978c56) (w 0xd8630d83608b9f 0x17ba2b4c5fd0ad1 0x17f42aa45d18bfa 0x174e2fe85d28aab)))) (q (q (q (w 0x160a2bbc5bd0aed 0x16f42d345838b7a 0x155e2de85568b4f 0x4a0d3c1a70025) (w 0x6b400941b7836e 0x6760ce8012835b 0x4a0d4c1a90025 0x6d400941ab8356)) (q (w 0x16f63758012836b 0x4a2ebc6f90025 0x1bfc00945ef8d7a 0x181e38380128bfb) (w 0x4a305c69b0025 0x1c0c009460d8e16 0x4e32980128c33 0x712005c00b0389))) (q (q (w 0x440e2400f801e 0x11ec1ae84768023 0x11de2418478838b 0x243a16cc32905b1) (w 0x105c2e9447982f2 0x16d4178461b8842 0x18ae10e86308c3b 0x6aa319c12d1255)) (q (w 0x23ea31cc00f0016 0xc3c1a5463b826e 0x194e03382068c83 0xc1c1818215040d) (w 0x14a442e840c8d37 0x187630e858c8d7b 0x13ea375c1291265 0x87c26d462b8c56))))) (q (q (q (q (w 0x37c2ab421f8a92 0x1bfe0b380e50df3 0xd32381c3190ab1 0x1fc429547078ffe) (w 0x2c36e470b869e 0x23023f8c00f0022 0x4a447d47ff8572 0x137625584dc921f)) (q (w 0x1c1a403c25b100d 0x1c1e25584fb0992 0x24ae2c784251271 0x36421e88810819) (w 0x1af249cc3e5084a 0x139c39246bd81b6 0x25562f9843c92a7 0x14ea4a9c9530e45))) (q (q (w 0x21ac21d84ff0986 0x18cc27e843c8987 0x164c1a746338a7e 0xaec06c840d0b27) (w 0x20ee41d853e92af 0x24aa4acc3330a91 0x36c206492b81b2 0x205e12d881692b7)) (q (w 0x14a235ec2b10d79 0x141c27f455d8aba 0x3640ba891892bb 0x235c294495f884a) (w 0x216c2e3862d0696 0x174c30b48d78bda 0x2586107861789a2 0x102c4b1c49109fd)))) (q (q (q (w 0xa4427e852892cb 0x25a6026811a92cf 0x211a483c5bf120d 0x962266c4cf099a) (w 0x58a267c3550436 0x87c2a2496b8242 0x25b62838532843f 0x18ce227812d0c65)) (q (w 0x25be094844f0879 0x13ea4b8c2870a3d 0x25c42a549738946 0x1c843f849718a8a) (w 0x12a60f484a88fe3 0x117622e845f06dd 0xffc47849758a96 0x13424bbc97111e3))) (q (q (w 0x128c46d44d18c2a 0xc0a30ac5250a76 0x172c0e249798502 0x25ee19e87148b97) (w 0x1fc24bec4770931 0xc640d8497f85a6 0x260e0ea82a29303 0x240c33d80d90d7d)) (q (w 0x14942548528930b 0x173c2fd84588953 0x261619e898488b3 0x11b24c3c3190699) (w 0x262e29f8989905a 0x73241ac83508d9 0xe3c24d45a18b42 0x15542d0438f8942)))))) (q (q (q (q (q (w 0xc1413e826a8b43 0x20dc0b1498d860e 0x264609f8304931f 0x18524c9c3710931) (w 0x13fa30ac86b0fde 0x2cc0674995838a 0x14c24cbc11d023e 0xd2c29f82a70a0e)) (q (w 0x182430085c710d6 0x12ac38383cb08de 0x126401b81de8e0f 0x9ec13649998936) (w 0x14ca4cdc2a50546 0x12c424c499d8826 0x10c4217836e933f 0x268e14085209343))) (q (q (w 0x12ac4a0840511cd 0xffc1db839091cf 0x269616e85348723 0xd324d3c3110695) (w 0xb1429849a98622 0xcb42a449ab8a2e 0x2f413549ad8a2e 0xc044d8c305135f)) (q (w 0x26d613482a49367 0x26de19582630605 0x26e619f83410fe1 0x20aa07dc0c301f5) (w 0x26e42a649bb8622 0x26fe49d8998937b 0x1a724e0c3110e0d 0x110c22585491372)))) (q (q (q (w 0x271606b81629387 0x236a4e3c2d10a65 0x18f4235853b0796 0x151a46dc4490bfe) (w 0xc4c31949c989aa 0x1c9c25587228c67 0xdca4e5c72509ce 0x155c2ef85db06be)) (q (w 0x10f4012805d0156 0x2ae206840b0876 0xd7e43785dd0735 0xe6e25b84ab03c1) (w 0x256a2edc51506dd 0xb444df45dd883e 0x2ec181495b8a6a 0x27361438302937f))) (q (q (w 0x941b949cf8502 0x14ea012c40d0816 0x13c6284852509e2 0x236a055c3e50155) (w 0x185430148db9296 0x236a30ac46d0c02 0x19244b248db8c5a 0xf9428488db10b6)) (q (w 0x19242e689949297 0x14244a588db09da 0x13c2276c3e509de 0x1804301886b0fde) (w 0x1fdc236446b88d6 0x1736273872289e3 0x14922ecc5990bb1 0x13cc27a853b0c5e))))) (q (q (q (q (w 0xa42235c50908d6 0x39c0b3462f89fa 0x252e4bd869c8fef 0x2342472c3b111c9) (w 0x1fac30448d187aa 0xd8c1b4843292cb 0x238e25688e2932b 0x17fc42d85f10155)) (q (w 0x264c20540ab88da 0x139c4e5885b0e46 0x1c941f2846d0bfe 0x1734255895a8e47) (w 0x104c4c9c41f0cf6 0x1c7439284770e46 0x1c8e39387190e36 0x192421d84c509fd))) (q (q (w 0x142446d84ed0be2 0x1c743918729115e 0x1c6438d83e50e56 0x1c7439389370e4e) (w 0x91c4bf44ed8d7e 0x19ec0b58355049a 0x1c540be865502f2 0x138c055472382fe)) (q (w 0x24de12d850491b7 0x1c4c21d8303098a 0x247c09b85f10c92 0x11b448a85ff0242) (w 0x104c4c988ae8e27 0x1c9c39284770e26 0x1c6c35f871907ca 0x1c8a389c4ed0e3a)))) (q (q (q (w 0x1c4c0bf81731296 0x13b638e86bf09da 0x1c6a389c5951071 0x1c74276872b0892) (w 0x252e0ee893e923f 0x7744bfc379093d 0x21bc2e480249327 0x27462f586249397)) (q (w 0x77a4e9c5070a05 0x7ac10e87f11356 0x180c23883cb09f6 0xdc41bc840b10aa) (w 0x275625584990936 0x25c61b484d312e1 0x12640ea84f71379 0x141c4c288cf0942))) (q (q (w 0xe042958525054e 0x103420589cb06e2 0x17fc301885b0fde 0x1c5c38f83cb08e2) (w 0xe064ea87290916 0x152c28d84d50fe1 0x12b44dc89c306de 0x1a742218721095e)) (q (w 0x146c3f844ad8896 0x7ac10e836f1386 0x126427d849b06ea 0x27541c08971095a) (w 0x247c22187210e4e 0x112c34e8445088e 0x1c641f2871d09da 0x1c942e684770e36)))))))) (q (q (q (q (q (q (q (w 0x12cc16f85348703 0x256c2558726895b 0x107c33d895308ee 0x1c641c08413115e) (w 0xdd44cf43818e3a 0x77e0f581de86eb 0x242a257c36909b5 0xf9420645cd8796)) (q (w 0x5fc4bd87228e3f 0xf9420547238d7e 0x112c391869c8e4b 0xe04276891f0e36) (w 0x142442443818e3a 0x3641f2891889db 0x14a43f586368d3b 0x2204208471b8a12))) (q (q (w 0x3640b347238876 0x212628b85328e53 0xaf2440c5170a91 0xeec27d48af81ae) (w 0x12ac24c48cf86de 0x254e16d8534923f 0x134c2a2852d09f5 0x25c64aa89328a5b)) (q (w 0x156c300497b87ca 0x1004290455b88da 0x262a4cfc531130b 0x180a4dcc455030a) (w 0x22d622a846d116a 0x10f21dac3b500f1 0xccc34f49bd825a 0x270e224844b0e8a)))) (q (q (q (w 0x24a24ddc4491375 0x1154415492988aa 0xf9448a49cb8636 0x275e15d874293ab) (w 0x3024ecc0670351 0x119a4edc54f0ae6 0x129c26649dd8c0a 0x14243a144a5894a)) (q (w 0x4bc0998556894f 0xad418a834a825f 0xd2c13b853e93bf 0x208c4d44277862a) (w 0x4d42aa48238622 0xacc1a549e18262 0x9f418342b38616 0x139c39f49e3860a))) (q (q (w 0x4400786e093cb 0x25f439e49e78e76 0xe341ca873f09ce 0x1d04270873e93d3) (w 0xbc11881de93d7 0x139c39e8477093a 0xecc1e441df8e7e 0x265425581df09f6)) (q (w 0x139c39e84e10e82 0x112430a41df8e7e 0x112c48a46158a12 0x27be30a874493db) (w 0x13e43978977103a 0x12ac3a18243048a 0xdbc1ff84770932 0x1b0439b873503be))))) (q (q (q (q (w 0x139c38887410e7a 0x1cec39f84e909c2 0x279a0efc9e90826 0x94c39749778016) (w 0x27c60be817f0cae 0x1c4230ac6150d82 0x13dc4be49f389ca 0xdbc273873d11e2)) (q (w 0x77c39d89e907aa 0x13de39f84e10e82 0x1d0c478c5090a49 0x11dc24c84a30956) (w 0x139c39e84e10e82 0x1fbc27b87450e7e 0x5f41e584710c06 0x1d0439b83dd0cae))) (q (q (w 0x104c39f81df09c2 0x216c39241df8d82 0x11c44fac5ff09ef 0x27de121872f031a) (w 0x152439283090bc9 0xda41ff84010c56 0x17960ef83710826 0x112448489c10e59)) (q (w 0x134c16b87450a62 0x17941b78433086a 0x125c4f3872f09f6 0x244c11982390486) (w 0x1ccc0ef89e90e76 0x208c3a244978e6e 0x13ec12184d30e5e 0x1cec1b784330956)))) (q (q (q (w 0x18543a245e593d2 0x17ac39246158826 0x152418482f30b6e 0x100421787430c2a) (w 0x11e433e85e507fe 0x7f4102872d026e 0xdc420989f1092e 0x27a41e0837b0e6a)) (q (w 0x77c3998091000e 0x11e64f587370d82 0x11e224bc27d0a91 0x1cfa1e2c1df078a) (w 0x1796388847989d2 0xf9444143c5878a 0x253421946158e4a 0xffc1c8836f0776))) (q (q (w 0x13843a089e90e76 0x10ce39f84e70e7a 0x104c1a684f70b7d 0x1cd40ef873306e2) (w 0x8e42a4863089ef 0x27a41b784010866 0x1c4427087410e76 0x27ba318c73f09d2)) (q (w 0x1cdc18486310a9a 0x10cc39a841309ee 0x1cec4f4836f0802 0x13843a082430e5e) (w 0x13de39f84e90e22 0x1cbc27b817f0e6d 0x1c444ca86c10486 0x1cfc270874109d2)))))) (q (q (q (q (q (w 0x27dc32b44f78e86 0x104c1e583dd0e6e 0x1d04274871106e2 0x77c39f873309c2) (w 0xa0c318454d8e6a 0x253426985170a62 0x77c1bc823f13ce 0x139c39e84ab0472)) (q (w 0x13a4388854d09ee 0x18c639f84e10e82 0x1cb434f813d02b9 0x2704184831b018e) (w 0x27a42248707086a 0x10cc39a83c50dc2 0x77c1bc823f13ce 0xef41b487450472))) (q (q (w 0x18c431586c102f6 0x1cbc1228657129a 0x139c39e84ab0486 0x13a4388854d09ee) (w 0x31e39f84e10e82 0x1cda0efc0d91121 0x74424d40c7818e 0x10ce18884ec878b)) (q (w 0x13de236883d0875 0xd522a6c73b12ed 0x18c619a82d385a6 0xd52388c9f30e81) (w 0x2d40af483d866a 0x2f4180488382b6 0x17fc2364891860a 0x2656255849e92ef)))) (q (q (q (w 0x17fc4f3c85b0e3d 0x27be094816493d3 0x1a5a4f8c4770941 0xa0413549f3830a) (w 0x128c0e3856493ef 0xd3a2b2c4990942 0x2ec0d5484f909e 0x2636102898c93f3)) (q (w 0x8ca4fdc1d90545 0x213a4fec1a9034e 0x974147484f855a 0x27fe13682a0851f) (w 0x140a500c3bb08c5 0x22a43e14a0384ba 0xd7423d88c0940b 0x142b5806c88f7))) (q (q (w 0xbc01884a0940f 0x2826255849a8063 0x1576284842b0ab9 0x152a505c319108d) (w 0xde44f844d989b2 0x283e1358300941b 0x1032508c4b509f5 0x5f432d4a1381ce)) (q (w 0x11b250ac7650d8a 0x39c15e4a1788aa 0x8ec11a800a9433 0x8ec11a86389437) (w 0x3c00586e4943b 0x107448a46e58ea6 0x1b9600886e4943f 0x17ba510c2050351))))) (q (q (q (q (w 0x44368800b001e 0x443744a238da2 0x804102800b144b 0x3c5124a278ed2) (w 0xa92512c7690016 0x14a2514c1d701da 0x85418144f189e2 0xde401c4a2b860e)) (q (w 0x28be1418300945b 0x287a518c3710941 0xcc44d94a1f87ca 0x237646e851e9467) (w 0x80451ac21b0609 0x28be13d8a2e946f 0x1ae228ec8dd0a39 0x221a46ec4490896))) (q (q (w 0x112c34f4a3990fe 0x1aa422a87a49477 0x14243384a3d91ba 0x17a62f4871e947f) (w 0x136a520c32306a9 0x136e2a485470776 0x44191826705fd 0x290e11782350476)) (q (w 0x22ca522c22f0609 0x10ac2ad48b3947a 0x8fc11c8a22948f 0x11741db84629493) (w 0x13ac35f43b7880a 0x292e0ee81d70da6 0x139c1c081d90da5 0xe544a14a4d89d2)))) (q (q (q (w 0x14d2527c5310a66 0x148420083651286 0x19c1814a51949e 0x294e14082871212) (w 0xede2a383b70a95 0x295628b832d0a8d 0x190a52bc4e70da5 0x25942364a598ca6)) (q (w 0x19d4362818b14b7 0x104c4d082a705aa 0x145c368852f0a62 0x14d252ec6cd0886) (w 0x13ea52fc4b703e6 0xe440f985310a86 0x297e25b86d114be 0x298636984e70da9))) (q (q (w 0x1b5452484e90d7d 0x7b424d8a5694c7 0x12dc29a86d508ee 0x295e167853483db) (w 0x288c28b894114c1 0x12ac53041ed83da 0x13ec2698a5c94cb 0x288a52ec6d10722)) (q (w 0x29940f68a5d14be 0x297627486d483db 0xa0c2984a5f8d7e 0x7b453185170a92) (w 0x12ac36941ed94ca 0x299622486ca94c7 0x12cc24d4a6788da 0x1af621286bc94d3))))))) (q (q (q (q (q (q (w 0x1b62535c0690285 0x29b6209841d0a6a 0x19f2537c2cb053d 0x14d2538c743084a) (w 0x10745024a738596 0x10943444a758f52 0x107c3d84a77883a 0x1a1253cca770d26)) (q (w 0x1e4c53dc7870856 0xa0414f4a7994f2 0x187e30f853c94fb 0x29fe3d6841f0d1d) (w 0xa8c14f80bb04d9 0xce419a8a229503 0x2a161de80789507 0x5640af854b00be))) (q (q (w 0x93c1248a22950f 0xb6c16a8a229513 0x1c7c4e885049517 0x5b44e249d187ca) (w 0x104c29a8a78938b 0x121421a852e951b 0xd9e1b3848906da 0xc0c182820513f1)) (q (w 0xb741938354951f 0x193c0c686cc9523 0x14641b7481d903a 0x2a56065811e9527) (w 0x2a5254bc51b06dd 0x275254ac9a105ae 0xda421a4a998826 0x18c1da4a9b86c6)))) (q (q (q (w 0xed6242894280c7 0x18c240ec81d1429 0x29dc53d46318322 0x28560c88a909287) (w 0x284231cc0110c71 0x5b44874a1187b2 0x6960d2847a921f 0x293a1afc35906bd)) (q (w 0x61c4e5447b9152 0x293e0e18a949397 0x1292266c47f0999 0x2407944a588fa) (w 0x344c640f181e2 0x142b6808681e7 0x1b963a986e4931b 0x1fc253bc31b1179))) (q (q (w 0x12f253dc2c70582 0x2a021c7c49b071e 0x7ac5404a9183aa 0x14c254ec1bb152b) (w 0xa041504a9f850e 0x2a0c1aa4aa18a62 0x27f600889fc9547 0x8d411d8a1b001e)) (q (w 0x3c008860c9437 0x1e1a552c7c30016 0xe3a553c7970e3e 0x14243ca4aa988ee) (w 0x13ec1de862a9557 0x2ab622586148c57 0x14fa557c0b90281 0x29ca421c96f1086))))) (q (q (q (q (w 0x81c17f499f933e 0xc0a558c00d0172 0xc8c0df88a70ca6 0x2ace26a854a914f) (w 0x272626a851d1391 0x3ba55ac2190601 0x14243e34ab7806a 0x14244224ab98f86)) (q (w 0x2c00780110c1a 0x440d64abb9572 0x2af6241800b001e 0x18e255fc1d9071d) (w 0x440d34ac184c6 0xc1403481409587 0x36438f40699122 0x4940918556958b))) (q (q (w 0x4964a285328247 0xcbc5604ac790d6 0x2b02564c307060a 0xa8a565c247049a) (w 0x2b041504acd806a 0x151a567c03303a6 0xc241804ad18a3a 0x2b56212871e95a7)) (q (w 0x147a56bca2f1365 0x12be26d8ad1095e 0xbe017802d0545 0x14821bbc3770791) (w 0x75c119451f84c6 0x2b6e10d830095b3 0xa7a56ec1f7071d 0x7545604adf83b2)))) (q (q (q (w 0x1b32570c2a10546 0x93c4464ae388aa 0x2b9619283231446 0x2b9e29889850a69) (w 0x1492574c2db0966 0x129626684a50842 0x2af230fc61f0a01 0xc0a575c2c5059e)) (q (w 0x22e41a64aed865a 0x3c00886789173 0x2bbe345800b0d16 0x79c1c48415108d) (w 0x1fe423783ad041a 0x26c04e834d069e 0x162c2b885bf0bfe 0x2c30c409d8b22))) (q (q (w 0x79e3dd8011001e 0xe2616681cf0545 0x6a2578c2011121 0xa7a579c0110016) (w 0x13a43e44af584ca 0x2be61c08af789d6 0x59440c81270d51 0x1d5c273875495f7)) (q (w 0x2bfe27481e695fb 0x2c062a384f90a61 0x1fc24ccc4ab1331 0x90c580851715fe) (w 0x1fc2580c249049e 0x79c2748b038486 0x93c58083370676 0x2c1619483009603)))))) (q (q (q (q (q (w 0x151a583c4eb0bf9 0x13ac3db4b098652 0xb54583800b1617 0x3a583cb0105b6) (w 0xb5416d8b071616 0x2c2c0084b079602 0x2c0416a82db160e 0x2af416582231332)) (q (w 0x2c0c58082d505b6 0x2c0e58082db05aa 0x2c0a583c4e70f1d 0x35c3424b038492) (w 0x13ac3464b0b81ce 0x2c3e275879c961b 0x1bda588c4e90f3d 0x2c4e00780110016))) (q (q (w 0x57c0ac805f00f1 0x4b409b8696962b 0x2c6609486a0962f 0x19fc36180d90e95) (w 0x19f406c87329637 0x5e43314b0b9616 0x3c0094b1d82ea 0x2c4e3d48b12963f)) (q (w 0x3c008800b0bf9 0x13a43e94b218f6e 0x2c9607382929647 0xd2a593c1271389) (w 0xa8a594c2ad02ee 0xef426f4b2b959e 0x254e2598952965b 0x2cbe3d684e10f5d)))) (q (q (q (w 0x6fc5298ab1034d 0xa7c1508033050e 0x25ba598c281050a 0x1d42304b338be6) (w 0x234a59ac15902aa 0x20444e48d38b6a 0x280e1f28a02966f 0x11b44cec5071339)) (q (w 0x12142974b398a7e 0x7d412b4b3b8912 0x113c42141f58142 0x13843c842578636) (w 0x2040b2444f8f1e 0x174a59ec1371087 0xc543814b3f88a2 0x114c22885d48e07))) (q (q (w 0x2cfe2298b3e9683 0x2d0e0ee80ed0545 0xc0a49fc1db127d 0x2b7424d4b4584ce) (w 0x2b6e1028ada95bb 0x4625a3c13d1061 0x167c0e64b4981da 0x11ba011c0230aa6)) (q (w 0x24c3fe41cd8892 0x2d2e04888308b3f 0x2d360bf81371045 0x29a25a7c4ab0a61) (w 0x165c2684a6983a2 0x8fc11c86ee89a3 0x2d4e116849a96a3 0x1e325aac17f0f0d))))) (q (q (q (q (w 0x14341f54b5789ce 0x4bc28085050bc6 0x37407184c7026e 0x192446582ef05e2) (w 0xd2c2df86fb0b66 0x1e12177c25d0622 0x218c3c387070892 0x13843c88b5505de)) (q (w 0x1d8418886ed0eea 0x1d2c3c78b570e66 0x71c14a42ef8d92 0x131e19c86ee87d7) (w 0x113a286c4e10f1d 0xcd426345e38486 0xbbe2f182ee898f 0x222a0e6c3d10399))) (q (q (w 0xe0c45f4b5789ce 0x1441fd80a5003a 0x11b4237853f0756 0x52c0a4816502c6) (w 0x161c2b086050c7a 0x115417885b70b66 0x263a052c313024e 0x1e322c3c1370892)) (q (w 0x112c4de4b07960e 0xbc409b8784937b 0x1d841a685bf0b66 0x2d66364873304ba) (w 0x1e521f9c3f30a25 0x8a289c3090a92 0x207c465848f03ca 0x1e243c988630a4e)))) (q (q (q (w 0xc34399825d0dda 0x222a011c7610616 0x124c3c6849b0a1a 0x5920f2c473038e) (w 0x69409982f500b2 0xaac099c0dd01c6 0x8c0f2828f052a 0x1fbc28985070a02)) (q (w 0x162c37d85b30c92 0x1ccc12e85bf0b86 0x8e3b0830b061a 0x14040f281330529) (w 0x162c37d85b30c92 0x104c233413384ba 0x8f43c885350cbe 0x6963c3823f03ee))) (q (q (w 0x1bba0f2c239089d 0x4cc2ff81e5034a 0xaac2a485070a2e 0x8c1a782a710c6) (w 0xc243ca82230e66 0x1b243b0830b061a 0x268429a402396b2 0x4ce16f84d3096e)) (q (w 0x8e17780230e95 0x1d2a0d2c34d0ec1 0x22fa0f2c73304ba 0x16c147c3ef0742) (w 0x11b423780dd01c6 0x1f9c40c8947087a 0x16dc2b085f70c0a 0xdf43c3813705e2))))))))) (q (q (q (q (q (q (q (q (w 0x1e243ba845d0f0a 0x110c36486ed0f16 0x6940938832891f 0x1b24399848f0d4e) (w 0x38c02c828e834b 0x10f4236846f01ba 0x58c0b282f5128e 0x162c2d985f10c0a)) (q (w 0xa3e09b85bf0b8a 0x16c17a883f128d 0x374071854f00b2 0x16609b816302ca) (w 0x10f423683e30859 0x16342c5887f0bfe 0x154c0d885d100b2 0x1e243ba82af0556))) (q (q (w 0xdf407b87330dda 0xa3c1a78761026e 0x11743c2837d0f0e 0xc34187830b0d4e) (w 0x1e2c3c48775034a 0x1b243b087330dda 0xa3c1a740598886 0x11743c2837d0f0e)) (q (w 0x1bb43c587890eea 0x2c9a02dc2ad0886 0x1a9c18781270c3a 0x8c02c868500b6) (w 0x1e54399874b03ca 0x2d54364876105de 0x8e2f187610d92 0x253202cc4e90f1d)))) (q (q (q (w 0x14f43fc84c90796 0x2d3c29a85070826 0x16e3c687911116 0x8c0d2c0590e31) (w 0x79612e80a48047 0x14fa147c2d506a9 0x166c0e242ef8892 0xfcc282437d8aa6)) (q (w 0x166c31481c50a02 0xaac15485530ab2 0xfce272871887c7 0x10b604280830aa9) (w 0x712247cb0b0d91 0x71630784bf091a 0x5fc18884491171 0x1e4c3a587870f0a))) (q (q (w 0x1bba264c7950d92 0x1bba289c2c5059e 0x16a2cdc2510496 0x1714435860509ce) (w 0x8e41a685130b82 0x1d2c3ca83110f0e 0x1e3c27780230992 0x16422786c90e32)) (q (w 0xa04528405b8ec2 0x5fc364444f88f6 0x1e1c3b0805b0993 0x18dc38987fc80b7) (w 0x344077852b001a 0x9ec16182a514f2 0x128c1bc82390dde 0x1e340ec88250942))))) (q (q (q (q (w 0x1e3c23b81f309ce 0x1b243c98023054e 0x1f9c40b82f08a27 0xd342df858b0b66) (w 0x13e42a345d1826e 0xa0413e8477104a 0xa7c11c823f0dde 0x1e3c273878d03b2)) (q (w 0x151a289c0230a26 0x1e422f1c2850506 0x26aa289c05b0a26 0x8c3c88b5116ae) (w 0x143402d85130f1e 0x7e449e405b8e32 0x16e02c805a8a27 0xb4425884310a69))) (q (q (w 0x1e1c264805a8c1f 0x73c540405b8ec2 0x9f4141829e8c53 0x1c6606583428e27) (w 0x28410d810f02bd 0x23dc59e410f83ea 0x84450341f58892 0x34c06a83af00aa)) (q (w 0x24340a582f30a82 0x16542c4856310d6 0x49c18986090c02 0x12ac121893080ab) (w 0x142435c40d58596 0x1f2c45287c88423 0x1f2e157869e875f 0x1cbc40bc0e70e3d)))) (q (q (q (w 0x17fc42d86c50ec6 0x20fe22487a29067 0xc2427648a58fb6 0xac08d48b98606) (w 0x17fc41f846c927b 0x1d0c36c87f70b16 0x112447b483f8fb6 0x281e542815c928f)) (q (w 0x16fc1a683150139 0x2aa528c7f70b16 0x2a1622484e909d6 0x162c30287f714cd) (w 0x2352533c5bf0b8a 0xaac5054835906a 0x227441483cd0552 0x140a505c0e714a2))) (q (q (w 0x96c2538a5187ca 0x17fc18486490606 0x1cd4224846d1056 0xae403e88c0964f) (w 0x171c2ca834f02ca 0x182418c831507ce 0x1124236882b122a 0x4f43708735002a)) (q (w 0x1b045938121027e 0x1ce436f87310e5e 0x160c057813a87cf 0x175403e89331426) (w 0x11241e787770d96 0x11c423e83f708a6 0x1814295852908da 0x299c2c5885b0fde)))))) (q (q (q (q (q (w 0xd3c2df85c30b8a 0x20cc23643f7855e 0xf9c1fb87630892 0x1e921f3c14505d2) (w 0x24cc509846d086e 0x17142c5885b0c0a 0x1b6c157834f0b7e 0xf9e1f387730e8a)) (q (w 0xaac1fbc9e10361 0x171c2ca834f1266 0x20ac3048319062a 0x1fc3d1844908da) (w 0x1f6c3a186d9107e 0x1e043e087090ee2 0xc641fb43e787ce 0xd3449982770556))) (q (q (w 0x171c2ca886b069e 0x25c21fbc6090c02 0x175448285570262 0xfde1fb846f079a) (w 0x1f403f87a30892 0x1dc43ed86d91416 0x219c3c087c10e12 0xf9c20e841b082a)) (q (w 0x8aa2c1c19902d6 0xc1415181fd038e 0x59c184812101a2 0x16942ca834d02ca) (w 0x139c30c45a58b8e 0x8b456448338bfa 0x2b04514829f1082 0x1e843cd8239047e)))) (q (q (q (w 0xba423684670892 0x25c610289909183 0x264615180d10e3d 0x221a533c305045a) (w 0x11245338b278242 0x202c45589710de6 0x34441c823294cf 0x1ba40f58389040a)) (q (w 0x86c1a68a250d8a 0x17c453383090656 0x17fc2e3859510b6 0x202c45588c10c12) (w 0x34403d88289073 0xc240f583890466 0x81409f89711592 0x1dcc3e386db1183))) (q (q (w 0x22ac4058839108a 0x299e0ee8af69073 0x2d561c080ed0546 0x277c4c0c2b91301) (w 0x162c2df834f069a 0x2d54379804f0dfe 0x1bc43d18b41167e 0x112445587990eee)) (q (w 0x9541098ac8967f 0x11c41e78b3e96af 0x2042d2860908da 0x2a143654b598702) (w 0x2d645adc6c70d76 0x26425acc8390702 0x211409f8b5703d6 0x16942f687a516aa))))) (q (q (q (q (w 0x2d643e386db0102 0x264641c83811156 0x1d7c3738a850ec5 0x20e41c089910ee6) (w 0x264609f8ac89073 0x10f4274805d06bd 0x11bc1e683e50876 0x105420d87a30892)) (q (w 0x18242fc841d0f82 0x202c460860c96ab 0x2c9c5ab4b599156 0x9dc15f4b279242) (w 0x162c0f185bf069e 0x13c09f86ff16ae 0x17542d88b270c1a 0x2cfc23783cd0b32))) (q (q (w 0x22ac14680f70f46 0x17e438487c10f02 0x2042d286470c12 0x9de3b88b590702) (w 0x105453a87db0db2 0x160c41c841d0836 0x11b215fc16b0332 0x16c6294834b0a72)) (q (w 0x162c3f785bf0bfe 0x18b42d846ff8b1e 0x16b437d86050b7e 0x48412d88b88b63) (w 0x193c07389330522 0x195c15786ff0b62 0x107432d867102d6 0x19745428660964f)))) (q (q (q (w 0x2cfe32a8a858ca2 0x199c40588c10025 0x193c0cc8b3f1156 0x156a460c65b02d6) (w 0x2304593455b8636 0xafc338866f083a 0x1f043c08a0a857f 0x2c9c3374b3f8e12)) (q (w 0x1c6a2c1c583164f 0xa9238dc16b054e 0x44005800f034e 0x27742e24b599582) (w 0xa9c11c834f0fb2 0x5940908b5693bb 0x2041a785bf0b16 0x1b6c5ac89dd0702))) (q (q (w 0x5ac20e871b0f8e 0x8ca38dc199054e 0x21dc0eb89dd8126 0x5725aec32f0402) (w 0x2d865648b5f842e 0x16fc2c581650242 0x2d741c08081069e 0x1f0c36c8aa5065e)) (q (w 0x664153816b0e36 0x2d861978b6096c7 0x4840b289470ec5 0x2d741c0808116c2) (w 0x1dcc3b88a25083a 0x6645b187690d8a 0xb34085810502d6 0x251e15f85830586))))))) (q (q (q (q (q (q (w 0x6645428b5d0ca9 0x19c43378b59083a 0xb3416189470cce 0x5ac15f81050b06) (w 0x11b40a3834a857f 0x158430285bf1266 0x156a0a3c5ad0df6 0x138435a455b88aa)) (q (w 0x9144e585838d66 0x8541a34655883a 0xd3a1a3c303060e 0x1fb40b149478b7e) (w 0x2d8c09487a496c7 0x1ae436d82af01ce 0x195632a8b658e8a 0x16545b3c6eb0f45))) (q (q (w 0x11543a1846d0c12 0x133431f4b698fb6 0x9141a687d70b82 0xaac15487090f02) (w 0x1f6c18d84550e86 0x1b645b484150836 0xafc0c786550d6e 0x162c5b344cd82d6)) (q (w 0x1b6426689010b7e 0x19543ed86b70e86 0x133615f818f02d6 0x18242ca86eb0ec5) (w 0x1cbc20e845508da 0x1b143b987710d46 0x10744e5869e8c7f 0x142c0813a8cab)))) (q (q (q (w 0x2c94114816696d3 0xabc07386ff0b62 0x24a22d8c41d0caa 0x16c43608697055e) (w 0x2d9a2d8cb65083a 0x1d0c36c831b0fca 0xe042d887db0d6e 0x63c0b5863f099a)) (q (w 0x138c35a44cd857e 0x22444782450d62 0x22ac2ad860b040a 0x22cc41545b19016) (w 0x8dc56083010612 0x8140448233039e 0x10742d887c7108a 0x25aa2d8c80b1156))) (q (q (w 0xc1c2c5863f81a2 0xd3456085bf0542 0x22411981cf046e 0x1b64306831b040a) (w 0x16c43e187db0d6e 0x1aca2d8c8ab1016 0x12fc359465589d2 0x96c10885010a76)) (q (w 0x21ac45b83090606 0x11b42ff86010c92 0x275435446ff9166 0x1bfc20e81211166) (w 0x156e20e855b083a 0x1f5237fc2190609 0x16c45b2c38109d2 0x27543d2455b8ab6))))) (q (q (q (q (w 0x2db6591838096d7 0x5ac0c7855b0b62 0x16c627387d28ab7 0xc2445b4b6f8f9a) (w 0x2dce3b98b718606 0x12fc0f4848d06f9 0x1404292831f063a 0x142445b88c30a52)) (q (w 0x1924373876704b6 0x1fbc300886b0bfe 0xc7622a846d0c06 0xc74150863f16e5) (w 0x180443586090b2a 0x1a8c22a841d08da 0x1b1418ec7710ee6 0x63c0b584cd0ab6))) (q (q (w 0x844294431f857e 0x84615386030fde 0x8441bec8b308d9 0x84620e82a71252) (w 0xa9c10888b50d45 0x8045b24211883a 0x1dcc4b2837c899b 0x846153841d0422)) (q (w 0x1f5a1becb670e85 0x15062a084f30496 0xdf416682c3154a 0x162c435860508de) (w 0xc6c2df85c10b8a 0x1adc36c890108aa 0xa9c10887710fb6 0x5ac15f818f063e)))) (q (q (q (w 0xc7e37d8946857f 0x22e412d837d8522 0x22ea31fc6cd01ce 0x1ecc3d883030612) (w 0xdf6073837c916b 0x11343cb48bb8d9a 0x1fc05685570baa 0x162c3fb893300fa)) (q (w 0x22d4184834b0b7e 0x18fc20b84210606 0x1b343bc86f50f4e 0x1ec43d988bb04b6) (w 0x1fb63f689328c7f 0x1cdc3f1863f0242 0x2bda31fc7650d9a 0x22ac14f887d03aa))) (q (q (w 0xcbc58982cd1242 0x22d618383030656 0x22ee28183e50f2d 0xe1c02048c38c92) (w 0x155402980990136 0x5940b380e501be 0x202c43e40538ad2 0x6c402980810702)) (q (w 0x26e1848319060a 0x230c2b7863d116e 0x1de437a87a701ee 0x22d4284826904b6) (w 0x18b24a3c2b9056a 0xd343b24b659186 0x230c2b7809b0b7e 0x1de437a87a701ee)))))) (q (q (q (q (q (w 0x22d4284826904b6 0xae415a86630d9a 0x22c204dc7b10eca 0x11cc24687ab104a) (w 0x26c2c686210a02 0x2d9429485250946 0x1ec445a850904b6 0xb345b08b128137)) (q (w 0x27a246c7a90216 0xe9c1d6807f0082 0x6c42b4861b00a6 0xae44a388c90632) (w 0x1de437a87a701ee 0x16fc4ef856f0842 0x22d412d85091186 0x96c46185bf069e))) (q (q (w 0x22ea029c8b50a12 0x26c029858d0c42 0x96c1318509091a 0x198c3d8816b116a) (w 0x189a04fc7650d9a 0xf9404085030b4a 0x202c12d871d0a12 0x5921d6c0ed0542)) (q (w 0x204246c34f0fbe 0xb0c5898b5d0e3a 0x1e5c49083ad054e 0x48409f813d0dee) (w 0x5ac366863f013e 0x198c3d987b10eca 0x22da04fc199057e 0x105c21085d508ae)))) (q (q (q (w 0x484091825b1172 0x24cc5928291003e 0x162c37d886b0fee 0x39c48085bf0b82) (w 0x1bd43d387370fc6 0xc6c36687b10ef2 0x48e3d987650d56 0x3b40db82051161)) (q (w 0x22ac1a383070542 0x142446188c8875b 0xc6c1d6841784b6 0xeb63d987650d56) (w 0x14f4293861b0389 0x142427684570a02 0x192443587ef116e 0x16fc2e085c304b6))) (q (q (w 0xa9c1618901068e 0xc6c3bc87a7075a 0x7163d987650d56 0x163443588b3116d) (w 0x1ecc15080d102c6 0x1aac18d84170242 0x1444ed43ad8f66 0x52c0a485110a1e)) (q (w 0x17042c2831b117a 0x1bd407b88b31202 0x1aac3d981210ef2 0x58c0b280e501be) (w 0xa9c48085bf0b16 0x48c0e28121075a 0x27c0c786ab0d9a 0xafc3b287b10f66))))) (q (q (q (q (w 0x104c415405182d6 0x141c41d409f8a66 0x21ac59c41c5813e 0xafe2c585ff0b1a) (w 0xeb61ab835b0821 0x140d1819f0529 0x841f4813b0b02 0x284c1d6840f00ae)) (q (w 0x1cd407387f71266 0x105e46486fb10b6 0x4ec1f480ad0a05 0x14f423f85cf0b02) (w 0x15c1a685c110d6 0x39c3fb8933075a 0x232442d86490e6a 0x104c20d85330a0e))) (q (q (w 0x114c2288449082e 0x198209dc7e5038a 0xc2409d44178102 0x10860a282e90606) (w 0x114e393899915ed 0x5ac0a282e90275 0x12dc1d7413b80a2 0x2b9a22bc535095a)) (q (w 0x13b6454863903ee 0x115c2c5841312ed 0x13b4028450f8fee 0x19843cc8a0a89db) (w 0x67c1bf84510892 0xeb4207846d08e2 0x16ac42a85ff052a 0x39c3fb858f0b16)))) (q (q (q (w 0x2da41f485028a7b 0x67c22485390eee 0x24cc14a846d00ae 0x16542d786210bfe) (w 0x103c2f685e710b6 0x14f403d83c906e2 0x104c1dc81b7002a 0x14cc031806100f2)) (q (w 0x32c140826702ba 0x1440b582e909da 0xc1412d818f028a 0x9aa1f4c0e70612) (w 0x6fc10b815d018a 0x5ac028842107d2 0xfa609d8309060a 0x1792276c0c708ad))) (q (q (w 0xa0431c85698402 0xfa427680c70a66 0x108409d8309060a 0x4ee02888a902d6) (w 0x106c20a83cd0ba9 0x11c41e78b4087d3 0x1564209842188da 0x1bc400581e308ae)) (q (w 0xba442086610f32 0x112444341e39152 0xc54109812103c6 0x21fc18087e50632) (w 0xeb42c585ff0b1a 0x484499858f10aa 0xea429d41e381ce 0x10545a085d508de)))))))) (q (q (q (q (q (q (q (w 0x9ac0f143158836 0xe442041e3827a 0x14f4224837100f6 0x41c088846d081e) (w 0xa5429981c70826 0x63c174825b0502 0x163c42a85ab01ce 0x484499858b0bfe)) (q (w 0xaac1a7403982d6 0x156418a84208223 0x19843cc86f10222 0x130427986168a7b) (w 0xe8420d841508fe 0x2444236846f0a76 0x141c4c3853d0892 0x5340c780390516))) (q (q (w 0x1634435887f029e 0xeb42c585ff0b7e 0x484499858f10aa 0x78c13780e702d6) (w 0xe60a7818f02d6 0x14ec1f084c10c2d 0x21fc4358911087a 0x16341e683cf07a2)) (q (w 0x78e2248163131e 0x58c0f18319057d 0x15a418041e38892 0x140a279c54d04d6) (w 0x175431185a704c2 0x10f420d84150bea 0xdbc1f2839f122a 0x114279826f0a32)))) (q (q (q (w 0x34406f811b008e 0x31c299850703c6 0x195c37087350892 0x53c01c87390e62) (w 0x48409f813d029a 0x63c0b582e90276 0x297a01cc0511152 0x292444640458402)) (q (w 0x115c2098b5b0702 0x11e50780451446 0x4ee1408a990a65 0x44429f87030629) (w 0x17c42e385ff0c7a 0xf9448a843d0bf2 0x11c09d828b0a0e 0x5340a786cb0892))) (q (q (w 0x1aec0b58121027a 0x11e36086cf0d8e 0x223209dc4e90701 0xda42908531096e) (w 0x57402280791446 0x7ec08d4261860a 0x288c415841314da 0x2ec1308309065e)) (q (w 0x1124135800d018a 0x112441542618d96 0x288c22b84130d96 0xc1c18180450612) (w 0x139c531426184c2 0xa0429886d5111a 0x11c130832b0606 0xe40c7805102d6))))) (q (q (q (q (w 0x39c42f89328073 0x10f4204846c808f 0x17c4302816304c3 0xd3c2df85c50b16) (w 0x96c02387350892 0x28e42c644f38242 0x14f6224897a8a33 0x1fb42b4c5690a99)) (q (w 0x48427983010adf 0x1542279c16b029e 0xd2c2a685bf01ce 0x1e22a8c309065e) (w 0x85c030863906d6 0x96c2a8830502ba 0xf3424085d4842f 0x11bc45e841b082a))) (q (q (w 0x15b4224808708da 0x8a42ab800516d2 0xba42b780ad00ae 0xd2c2e286050346) (w 0x1fdc59283ad003e 0x39c2c586fb10b6 0x15441a5854d0b7e 0xc1c1818309065e)) (q (w 0x5140b584f3042e 0x18141308290810f 0x16fc2e286fb0be2 0x114180825b069e) (w 0xcbc09086cb0892 0x2b45af8304815b 0x21c3608a23065e 0xa9c16b82df0216)))) (q (q (q (w 0x63c028816b0072 0x21e2ec83728073 0xe7c1e78445092a 0x2684485846d081e) (w 0x27dc29940ad8826 0x96c14a8015015a 0x39c3e387c50f06 0x17fc2c788550b56)) (q (w 0x1d1409089330b16 0x13ce209871e84c3 0x1f1c266800b08ae 0x24cc2c7885501ce) (w 0x124426285ca8aa3 0x104420d8415088e 0x1c7c21e844109fe 0x1544145850707ca))) (q (q (w 0x1f143c182610602 0x1634310887f01ce 0x484499858f10aa 0xa9c1a742618e8a) (w 0x162c2df82610923 0x53c49988450f4a 0x48409f813d029a 0x1b6c0c7867102d6)) (q (w 0x244c39542618e8a 0x1fda2a8c07b0102 0xcbc31c85510fca 0x15463e383050612) (w 0x11b401384370159 0x17fc14a8a13081e 0x163c2c585ab10aa 0x1f62013c41301ce)))))) (q (q (q (q (q (w 0x7dc434862b07a2 0x1fdc03d83c906e2 0x18c03c83b9004e 0x104c086815d00c2) (w 0x5ac266863908ae 0x19c43e387c50f06 0x96c36d80e7031e 0x19c40b5855105ee)) (q (w 0x2212013c6db031e 0x17fc14a84670926 0x27442f6885b0b5e 0x14c41f284131426) (w 0x96c01382810a66 0x39c0c7867102d6 0x10dc23640278db6 0x171442d86051426))) (q (q (w 0x1f94499834d0b7e 0x10de2098456815b 0xcac197870f015a 0x1e9401383030612) (w 0x9843a286db02d6 0xc0a013c0510072 0x42c10b870f065e 0x9c15382d705be)) (q (w 0x5ac01c86db04c2 0x2c3a013c18f00a2 0x202c151838103ba 0xe645586f301da) (w 0x2b02056c4490a31 0x27ec0e7844f0472 0x20406883810546 0x484454816502c6)))) (q (q (q (w 0xb4405680388217 0xe6168810b0242 0x3b4209893d0545 0x5ac01c80131182) (w 0x78a01cc2d11156 0x21042de85d70a0e 0x41c07685330026 0x53401c82a101a2)) (q (w 0x5ac1748121027e 0x4e16888ab031e 0x244a01cca670701 0x2d84560414d8122) (w 0x41c08682a303e2 0xb4445485330a62 0x24845b0800a821b 0xc14030815c83c7))) (q (q (w 0xcbc0fb8ac080c3 0x78c0d5821780c2 0x147c4c280cd0a6a 0x22ac4548263021a) (w 0x3c0d4426185a2 0x41c076853503e2 0xa8414f832b065e 0x4c13083070606)) (q (w 0x14416888ab1152 0x292c1514013804e 0x22ac09f85ef01da 0xcbc0fb8a2284c3) (w 0x14d40f185ef00c2 0x43428f8985019a 0xb4445588a904c6 0x15460f885348927))))) (q (q (q (q (w 0xcac19781071446 0x124c18182a1053e 0x9c168801304c2 0x13ac3e7401380a2) (w 0x202c151838103ba 0x22ac09f884501da 0x204414426185a2 0x78c10b88448927)) (q (w 0x147c4c280cd0a6a 0x22ac4548263021a 0x1544387421785a2 0xa7c195832f020e) (w 0x98410b83030542 0x14401382d10026 0x95c4ce89148027 0x24cc34f873507ca))) (q (q (w 0x25ec3544027857e 0x9e013831b0d3e 0x1440b581211166 0xc241a642178026) (w 0x22cc44387a48aa3 0x1d14499858d10fe 0x221429a456d8242 0x15462a883008adf)) (q (w 0x4c0b582170ad9 0x58c204896e842f 0x24042df858b0be2 0x102634f87351252) (w 0x16fc48088870d51 0x24cc2c6858b10fe 0x15b609088b30812 0xa9c2b687ed0e89)))) (q (q (q (w 0x4c090816b042e 0x104c31e8124842f 0xf9421e89150be2 0x48418d8ae30d96) (w 0x15b636d81258d2e 0xc06082791179 0xd842b5857500da 0x52c23783ab0b9e)) (q (w 0x82c2c286050292 0x106c20a85c10b8a 0xb7c49489011446 0xc6c2b682a705ae) (w 0x1b3c36d869715c6 0x66404b82170d8e 0x14407b816b0242 0x156418a40038026))) (q (q (w 0xafc29d831908fe 0x14cc283858d10d6 0x162c2ff846d0826 0x306102860a80db) (w 0x52e100813b0d65 0x139435887070d69 0xaac381421789d6 0x18f4148853f062a)) (q (w 0x189432485af0c0a 0xd1a13cc5030c4e 0x141c13c825b139a 0xf942f484130a66) (w 0x1a9435686990d52 0xc5418d81c4862b 0x5ac0e2c8b301ce 0xc5602880130006))))))) (q (q (q (q (q (q (w 0x115439a8129004d 0x5ac18a80278d3e 0xc1218ac01300a2 0x1abc18486390296) (w 0x1bec2df89010696 0xeae12d80e70522 0xeac2a685691469 0xa9c16b82df068e)) (q (w 0x4c028816b062a 0x104c4dc40038006 0xc5629885350a0e 0x139436987070dad) (w 0x91444643ab89d6 0xc6c0cc83ab0702 0x4c028816b0d2e 0x115434b43ab8006))) (q (q (w 0x4c00183ab0ad7 0x4a428c86ea8007 0x1b6c35c816b0f4a 0x23dc3fb43ab9166) (w 0xc1d587448adb 0x188c4e940038026 0x10f420985f50a66 0x96c1d5c3e5122a)) (q (w 0xc2418d83010d52 0x1a6410b898c8b0b 0x91422745a78d4a 0x17022e5c8a903b2) (w 0x272c1a68413158e 0x39406f85a78b4e 0x161415f816302ca 0x22cc0a0804f00ce)))) (q (q (q (w 0xb4445580970242 0x5ac0cc81250b0b 0x202c060412585a2 0x10dc05540c19156) (w 0x52c27584e91582 0xe0434c86a51152 0xc0c35482d10182 0x306184831b060a)) (q (w 0x2b041c4810708ad 0xb444548381146e 0x1f4438387c88297 0x52c27584e909ca) (w 0x14ca0a5c16b1166 0xc0c1508287020e 0x52c1a3c2d1068e 0x4940b588b30182))) (q (q (w 0x8142e582328183 0x139444241258112 0xe04209853509d6 0x5041f28125122a) (w 0xb4445581210f4a 0x3b403388448297 0x10de45582a10602 0x15420a5c8b30295)) (q (w 0xbec0b1858b0b7e 0x5ac150843701a2 0x30436d812105a2 0x3040b581990296) (w 0xbee09483aa8297 0x96c1d5c6b90f4a 0x5ac36d88b3086f 0x3040a5834705a2))))) (q (q (q (q (w 0xe02880130006 0x4840b180ad0ec5 0x46c0fd804c8027 0xd9406680090176) (w 0x14d4140852104d6 0x1d8c2f484130a66 0x52e39786c501ce 0x28940408a370e29)) (q (w 0xa9c16b82df1432 0x4c12d814b0e5e 0x196c3b9872f01ce 0x11243b1414b8d8a) (w 0x52e3b9814b03f7 0x104c29f882d0841 0x14c429a85570a0e 0x1fc3b181f70262))) (q (q (w 0xafc287893300fa 0x1cbc3af86e70ece 0xcbc51281fb05be 0x52c18183090656) (w 0x196c39780e70026 0x5ac0c787730d8a 0x25ba0a5c1990027 0x163443f81fb87ca)) (q (w 0x5ac3b185518dd6 0x4c36287730d46 0x4e00180510e5e 0x155e09089550215) (w 0x1ba429f830900c1 0x33432481e30c7a 0x434283851f0a06 0x96c13183e50aae)))) (q (q (q (w 0x22ac3b9876902d6 0x2d84512406185a2 0x1ba40f8813f14a6 0x40407685350a66) (w 0x1da4150829f020e 0x182080c2d11156 0x1d8c08087730892 0x4c02881990d8a)) (q (w 0x1d8a030c0030cb6 0xb440b5825b05f6 0x63c35184550d8a 0x2b4c15f41018ee6) (w 0x484374816300ce 0xa841a380d101da 0xb44455816b0202 0x63c35184550d8a))) (q (q (w 0x4c03081018ee6 0x2942001c0510006 0x21fc31088870a72 0x58c3cb858d0fca) (w 0x96c36680e70242 0x1862d583ea8027 0x1ebc2818507169d 0x13ac27286210f56)) (q (w 0x1fdc15e858d054e 0x1eaa0f1c0e70102 0x1eb41e484e706f2 0x57403180790772) (w 0x6fc19580cb0126 0x244a031c26b0dee 0x1f9458987f700f6 0xaf64488309065e)))))) (q (w 0xef43d7894d0f55 0x1e41dc84e109ce 0xbdc100815d0f5a 0x18c0628267057a) (w 0x78c1c080f30e6e 0x198c0b5879707ca 0x4c12d87370d9a 0x9c73702d6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,623988277804302449109508038743),(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,22747072567495469057806474847152584265643097514049),(17,12483739734),(18,103375185313602399407587400),(19,338951813388942585613969875524962543206431),(23,101167351849095),(24,127008760782983),(28,100616992252039),(30,693282995252667918627511648273),(34,102815948431390),(35,26296202859679909463449626),(40,623996741318079951933791215703),(41,14363155214931157197987150010833379458648181171029943685210129),(42,480499473145944359174848778923432426545168),(44,704559),(45,12886425686),(48,1896107256035295254),(52,914334090999971996),(54,26218462312868881366726105121343485133128858877984),(67,252569994259103259350857695238),(77,185593172006746854070791727199176780957585565444399136),(78,26216800788927012968970154280951623041898470580238),(79,616567890827954588150288318496),(82,20771215915279992755492794126762762269),(85,17614339990117884059277381985326350368),(86,10588994101595125506074),(96,2810232848157576933111693234285283077327085633),(99,14564114486),(106,75264524651099022461124776),(120,12215058583),(121,842273197621723275),(125,381162111102365693441758055586132855504904),(128,343046001972360465467735976998141411647552),(133,389324903490203863553395705443486838022161),(134,41377170821498938871663306582290284697),(135,2676388908366093805117105824740805656404148364),(136,1441187618577784864),(145,5111781296415045738977725579452448),(146,5111783770783856359271795965173899),(151,123615100291544634567647238),(153,76473745654671820283256985),(157,1425515),(163,51675705947773902220299130318660821021),(165,343046001972360465165504522093934362157120),(166,96218677321867),(206,80273610948643),(210,1425494),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,188591534015339481139781800534243754057161296413196319),(230,106390084321065885076029457),(239,26599578080260235488075790),(240,1035923583082487942),(241,41374168695553808948817015347968466961),(242,20771215915279992755515312124899614749),(243,98967590600810),(246,1139547611097038878),(250,2535541388330389455694742132350993),(253,12765709898994048819229),(259,95669055742090),(260,102266125508746),(264,623979815065171096090912153632),(267,41375385734218005871681530531533815836),(271,1139544862251253964),(299,37783211917454912755327005),(304,623997042332009197836531081340),(309,100067639189650),(310,102266662445202),(315,835852150084211852299453564522288059593568319320177306206604697526289),(316,766334581073655730864263893951273341523853017983853264918),(327,1121502422705283232),(345,11806208973589042167833),(351,710652844971044110869247524896),(361,869298094323531929),(364,9334921798841869369497),(370,74960522106096258303393944),(375,14020088509750865256508),(381,41375953572360754724403172919568752669),(394,616564264050621847800773845009),(398,2810231487028109251840368551113271888444653599),(399,170978420654112),(418,1135011022429913244),(419,41875732662641658382368554972106408089),(431,32040223946946570214768650),(432,14794739153262386675778),(435,16711983256),(441,1468229558448218118),(442,136904701657289),(443,936859786657513607),(445,8486439133692984148102),(446,26296534905579585849786399),(448,1425454),(452,824254950418882710),(455,9150666051479267508390),(456,125359158403281),(461,9187564044322335940742),(469,343046001810024418522069622720838244761631),(470,188022327369750),(471,1966310),(474,1080992019110232231),(475,9335115476167445512380),(482,1044962122311000233),(493,125358554357905),(495,131955691233424),(497,4125806661722728191423704442908684158197137442),(499,343045835818860992050872582933096020836369),(500,1010189298781429888547734175761),(505,11677868118),(507,51427039692353118904304326563039587906008535195445679696784736262),(516,247751485599902394381473410793774451515418),(523,648567827518971919),(528,8276094665860160089353457924046865),(534,122406174417886809864421391),(537,37783396371375504717447200),(539,343046001810081373436279453831246716862495),(551,623997044287575777866839122087),(553,9187496462290378883119),(555,1121515066820468889),(556,2515266406971510306941989988876316),(558,1139536064882999453),(562,16913244316),(563,12987016787981636993041),(565,4612231016111217016920),(571,227),(572,12214255663),(573,9187577558973266985127),(582,2398328948755641090062),(583,100065759379479),(584,175934276116512),(585,19647258389713345988182033),(587,1139544860908757171),(594,4192710258614144095408718211193115768867061794),(595,1116992771535577142),(596,931039717331005828323848421448),(598,1121523315305160857),(599,9335169525958634274988),(605,1080992019110232232),(606,1117024664621220008),(609,8458680984928513353349666960007250),(611,869298643206905942),(612,53332085841953),(614,1135009922045796476),(615,72542670448848202592682128),(616,2271899778577775211286597128749090),(620,1139531665762648237),(621,1139544862250991788),(622,76171514199764864455123152),(623,1135039063399170220),(630,9187307311105693655094),(632,36574286124867380446691360),(633,1540350375679942678),(635,29319845736440270149992480),(645,1693419986251063352),(646,925782),(647,338951813125263824663597242983358528741390),(649,1040455771153162409),(652,1292583676697829402),(654,1117027413601517748),(655,9298262511619103187123),(656,138554908508340),(662,76473745654662473696542925),(670,309514329630169988303704809498),(672,7707929719938512126846323323969596),(678,819754099772031030),(679,14351864145614343323654),(680,37782289562221983146696733),(681,14315123789751604543522),(682,14942159955973048975366),(684,15089887040847405711394),(685,343045835717441516694757799620873225429057),(686,37783396411922744837865497),(687,3481903),(688,3514655),(689,3547451),(690,571996609764109550677930729494),(692,6899902037667077226550),(693,702630267856855070),(694,240188176162233710180628160526),(695,76171514087149028267393126),(696,3481873),(699,3350805),(701,3449113),(702,3514649),(703,3547417),(705,16107405340),(706,188591533959582168973266237538345421138101641507242015),(707,309514329630138465305336471574),(708,3547421),(709,3383583),(713,188570606698528),(714,3547423),(715,14647165183078376472610),(716,14499591248083033849922),(717,132503231930454),(718,102816082608267),(719,837765749099544711),(720,2068969201561778894192116961984518),(721,7822338331537795268742),(722,8782746403573205529155708261752846),(723,186340729748499739407115380126408527138922888163311622),(724,240188176162094098593387642902),(725,3449143),(727,3547447),(728,16643981415),(729,3383611),(730,3416379),(732,13872496542762679066649),(734,80273610948675),(739,3547457),(740,3187015),(742,63169953139549035506647062),(743,14647165200672710262850),(744,455617246170867498827846516767),(745,14942313105852063088706),(746,15052993570294320398402),(749,9335174032309725266120),(750,12618009843415447429145),(751,32039338462675541940060166),(753,139104060121269),(754,12215238710),(756,29319845736440270485192726),(757,3514711),(760,3383643),(761,2842911),(763,3514715),(766,1035908187906162790),(770,3514721),(771,1080944184179867760),(773,702641815480746012),(774,1116972981198831736),(775,1121523314298642585),(778,3394610785512998879258),(779,2271899778577775247328590166507564),(780,80273610948714),(782,1292566082363998234),(783,4612208495364367941682),(784,3416435),(788,6863017558368784343209),(791,11437508292489815449622),(792,106115020071065),(793,114860719424487787185266717),(796,1026919683100868776),(797,86441553801713006451875865),(799,5111781296415045738944739626188817),(800,11806208973589243494429),(801,102816753819802),(804,3383667),(809,95669055742107),(810,10469367836),(828,684627416971264024),(845,842270998531358858),(846,27506309415020548453507086),(862,4464634531228745654297),(878,783706608773414958),(880,819735405792378934),(882,837768498281513018),(884,864771402066083904),(885,86441553801710807428620317),(887,98967590600790),(889,80273610948698),(891,80273610948704),(892,1012661248707141040212998701062),(893,3383607),(895,1067456478330593434),(901,4464580488581832179744),(903,1135006073687965820),(904,131953610571830),(905,103916131229862),(908,623979815212880184710983262357),(909,1544899193733135600658080461423056843377945858897630208017),(911,1540281106246066198),(913,27808651550416138681237526),(914,1540281106246066246),(915,1966254),(916,10551929440923711381518),(997,6715317470896962609180),(1006,16108011694),(1008,1445673074652561430),(1010,157784281153568),(1011,10551947470165694996502),(1012,86447346525242053827764246),(1013,238048629948448),(1015,3449209),(1016,810743601982406702),(1017,837722313356206107),(1018,1544752266454679566),(1019,10551929453568162258958),(1020,12986944725439260139551),(1021,2892063),(1022,837765749099577482),(1023,164713282278481511039913544070692832624646),(1024,8855473062466563088465),(1025,1080943081916342302),(1026,8486150848330982481935),(1027,100615380738099),(1028,1589837196700614712),(1029,828762948495417479),(1030,1080949679992873053),(1031,2482463),(1032,86441553801713007995387935),(1033,96719821358681035907727392),(1034,828762948696744083),(1035,12617982822367774564383),(1036,10551947470165694996494),(1037,86441775180659589822799886),(1038,12886081569),(1039,11437526296992653131814),(1040,10551974489564368805902),(1041,4611978784841578840090),(1042,1044962122311065775),(1043,559606930624056423382736355374),(1044,2398346963154150539278),(1045,3579082729848245288992),(1047,1139513522008596634),(1048,80273610948694),(1049,126453636219014),(1050,36573585126072380780109856),(1051,1292586425543950368),(1052,188591442671487147958897045299344754879494768822583313),(1054,869295895300276381),(1055,5111781293390258943391923236503566),(1056,707150362641645626),(1057,10551749296938616569873),(1058,1134987379708313724),(1059,2028448957264014187371642338213922),(1060,1139547609419415733),(1061,238048629981216),(1062,2629943),(1063,2398324448454615703574),(1064,2810167),(1065,16980418780),(1066,3449175),(1067,2810143),(1068,26599578080260235488083990),(1069,3383639),(1070,3088727),(1072,100065961238662),(1073,1116998272918667321),(1074,1040432131183337622),(1075,136351656386614),(1077,3416445),(1078,8523422688884410474671),(1079,14315123807345938333762),(1080,229255959691314),(1081,16980418748),(1082,846779546028261515),(1083,56826413437437686706446470),(1084,106115422896301),(1085,103366643826827),(1086,6899852479376994861102),(1087,3416411),(1088,1139547609687883957),(1089,8117414157133615882380),(1090,9298280537558256320614),(1091,1558296054712688666),(1092,1135013217291862062),(1093,1121524407836917846),(1094,1966110),(1095,1040432130981970062),(1096,103366643761299),(1097,126450683011155),(1098,842269348726947979),(1099,6457108103609828458526),(1100,12482723887),(1101,12483674170),(1102,2398328948755641057294),(1103,6913024096),(1104,116560246309013),(1105,85768349671451),(1106,1135043453593067613),(1107,7121285486199667310766),(1108,16711983288),(1109,842274297670213779),(1110,1425521),(1111,16926990841650492131713038),(1112,1425504),(1113,16912711773),(1114,56524034377041947284152416),(1115,1711436585998450748),(1118,37783211921949166198521888),(1119,2028448957264014187361744988487686),(1120,2141126100845352666231572266573750998072483856),(1121,1860050424221589554),(1122,138555109056542),(1123,102816283836477),(1124,226503757889568),(1125,1396148323836420118),(1126,1116976274834137143),(1127,72846340947973834312122568),(1128,132506453704913),(1129,1878033483897847834),(1130,1441218405574565920),(1131,849303339624973870246088081440),(1132,139100838338653),(1133,18777495616068100054749908952076795936),(1134,1134992874514653275),(1135,1139544860908855483),(1136,9150449786876590481433),(1137,132506655146185),(1138,1026942225639629000),(1139,76171514199764864455123160),(1140,13872496542762007986201),(1141,13872514559909296537625),(1142,136903694680233),(1143,869297544030929050),(1144,1693422187489067096),(1145,136905573990569),(1146,6715398548333900587023),(1147,1292586425544015904),(1148,29319845722898681519357974),(1149,10551929440923711389721),(1150,828762948898046099),(1151,27808651491856696322809878),(1152,11806479192865420607517),(1153,869298094524833945),(1154,2028466291749516060052333485178886),(1155,1855549571292463129),(1156,134702725243050),(1157,29319698112917294823981078),(1158,10551803340134145040406),(1159,10551947485558790660121),(1160,12765709902292852490266),(1161,96218677321870),(1162,29319845736440270149648410),(1163,16926990841650492131721238),(1164,26599578134303431016497166),(1165,26599578080272879938953242),(1166,1085494518957400233),(1167,1121528813870399686),(1168,100616656593031),(1169,869297544769020057),(1170,1139516820946133145),(1171,9187577559523492823249),(1172,37782510927659966457446429),(1173,10588976081698453446681),(1174,1950088878576943126),(1175,1585386372356341792),(1176,8486331036855090659496),(1177,10551929453568162258970),(1178,100616656699542),(1179,203421664428114),(1180,36573400654127492019470361),(1181,1121523315976634537),(1183,127008761045127),(1184,1121530463808970968),(1185,10201538649),(1186,1711502556964552764),(1188,11437373169657520209951),(1189,127008761110663),(1190,1121528814205984976),(1191,101167352135815),(1192,1121530462130938039),(1193,1121523315305357481),(1194,1292583676697788442),(1195,299608089085196348098613600281),(1196,1139544860908806301),(1197,75264192600716640590872729),(1198,203426093613138),(1199,36573216146123571549315086),(1200,2271899778577775247328590166507581),(1201,1666395640714379335),(1202,194068164837408),(1203,931024605758134528723592339478),(1204,4381495706021261461097490666356870),(1205,1288114707726852118),(1206,136903694680181),(1207,12765709898993713274909),(1208,846779546028187787),(1209,132506990542953),(1210,9335115476166841434269),(1212,1103485275349622938),(1214,15571148998),(1215,127558852329607),(1216,8194403001458791881268203455152162),(1217,1040432681274646678),(1218,138554908549300),(1220,1715924790516842528),(1221,37783211944482009621430304),(1223,29319845686869884500394006),(1224,68915671624569631903293579),(1225,127558852468871),(1226,1121528813870170278),(1227,534854176828936409132123234440),(1228,75264524642109965081100456),(1229,837770147146154130),(1231,76171514159211574134759604),(1232,1121521666105114777),(1233,138554908508339),(1234,1121523865061171353),(1235,11806479192865622130720),(1236,1441220604597854240),(1237,1139547610493149365),(1238,1139547609687875765),(1239,100067639189659),(1240,6936818044912748880042),(1241,846779546498138282),(1242,842273746773524627),(1243,842273747780214938),(1245,37782510941183410327478304),(1246,12765583798204147130397),(1247,846779544618852499),(1248,5050916748228279694518374927654944),(1249,57128644878783260614418486),(1250,10551785325185745502233),(1251,1121530462130856089),(1252,9335169526508390088877),(1253,563003285641371677),(1255,134702725243034),(1256,3615971714397513334806),(1258,29319845736440270485192730),(1259,9150404751430072582169),(1260,94018647244934),(1262,96218677297287),(1263,11806479223652350337056),(1264,122407096840658888262115334),(1265,102816485294234),(1266,12214657078),(1267,1860036679789371414),(1268,1589820702147141654),(1269,16107618358),(1270,29319808829438021958082586),(1271,10551947455322220896270),(1272,15503769766),(1273,702614870398582801),(1274,1589820702147141702),(1275,134702389682322),(1276,98416425255046),(1277,1040432681274695830),(1278,564555066033151200969620537478),(1279,6863017558368784138386),(1280,130306960687260),(1281,13651113082135461191735),(1282,15369437304),(1283,4807475826508591366795195292188810),(1284,1121528813870399654),(1286,15503507591),(1288,136905372827849),(1289,12617969311018801094687),(1290,1121502422637977753),(1291,12987070831177165439005),(1292,26296202859679909463449614),(1293,1026926829993582734),(1294,8412584591307698462866),(1295,36573585126074031523758106),(1296,842269349062525062),(1297,98967590600734),(1298,864790096045736000),(1299,58035339234529919429312576),(1300,824256600088977543),(1301,102816283992218),(1302,8523143442064859005063),(1303,102816753819818),(1304,127008760971335),(1305,9334894774494990540970),(1306,102815948423322),(1307,102816082665626),(1309,6715317457704702402614),(1310,138548934877277),(1311,1134986279055695888),(1312,869297544769216672),(1313,68915893003515662766858383),(1314,846779546028163215),(1315,37783396411922744837668889),(1316,132503232176158),(1318,100616521998366),(1319,75263159357832243644145800),(1320,1666395639909113906),(1321,134702725243019),(1322,1139547610761617589),(1323,1121523865061089449),(1324,6899915549015916511403),(1325,3579082729848245256224),(1326,385054),(1327,1425438),(1328,1884190),(1329,1121528814003601438),(1330,68725987057694),(1332,1121523315976298665),(1333,111612913737874),(1334,8560117965864955469854),(1335,1121502422369714342),(1336,9150404799260976144438),(1337,1121523865061171383),(1338,125906430140503),(1339,37783211921949165929889821),(1340,16644243545),(1341,7121276478999942758446),(1342,1103483076057931942),(1343,83569997979735),(1344,837770698043064486),(1345,869298643206905886),(1346,356564513825117191231429148688),(1347,626464157735231702525732356240),(1348,132504104632350),(1349,1121502422503882782),(1350,127555698098265),(1351,6936818041062713122950),(1352,8523233532751855911081),(1353,9187582055974079889589),(1354,837770698043064489),(1355,9335156008563756302517),(1357,14564303000),(1358,102266930913449),(1359,1121523863249158325),(1360,9187523484988258820246),(1361,7121271967153038532638),(1362,1116991675178483832),(1363,188022931521558),(1364,1117024664486740134),(1365,138546586230870),(1366,29319808829440773287288858),(1367,85772310077578),(1368,56826413405907541311021203),(1369,1139543211641372845),(1370,1067456478330634413),(1371,109411608748178),(1372,138555109974133),(1373,9298276004824792498293),(1374,124806650757288),(1375,74962256293718160435437736),(1376,8412557571359201657000),(1377,68915413320611904489603206),(1378,12617982822367774367769),(1380,68915671624569631903293594),(1381,8412584595156257628305),(1382,896317493198766215),(1383,68915671629080378624761991),(1384,1139547061005811892),(1386,12618117932005862875158),(1387,846779546699481258),(1388,824254950485901447),(1389,842270998598623371),(1390,1117024664487215270),(1391,1040432681274720431),(1392,69823878640316744065187990),(1394,106115557187614),(1395,1135044010865787060),(1396,9298280536463375761577),(1397,1121521114201645228),(1398,1139513522210095258),(1399,810742502202212376),(1400,846779546028318867),(1401,8412526040113959207050),(1402,828762948898177171),(1403,1884207),(1404,1884334),(1405,10552240204141474078734),(1406,15436562490),(1407,98967590600751),(1408,1139547611097211064),(1409,139104932995265),(1410,1139516821147631786),(1411,1884246),(1412,1139544861982597307),(1413,100065758928919),(1414,126454038126616),(1416,737327),(1417,98967590600800),(1418,544755279439118145865691332752),(1419,85768014356507),(1420,6862891406993494630427),(1421,102264782405655),(1422,79167052046361),(1423,564555065922452710034360025104),(1424,1035926881885814886),(1425,16643981359),(1426,11437373169657520111647),(1427,41875712380232054693728072333961912336),(1428,11806208974138932191257),(1429,68915671629080378624622727),(1430,1135039063398908045),(1431,1966176),(1432,1103484725325373614),(1433,10588994098295986184221),(1434,623985859804967667872587481233),(1435,19647110815760756311769105),(1437,16711983320),(1438,86441553675605619815735313),(1439,22654669338555558172380446664231545833190791979022),(1440,123315045737123898500644930),(1441,1040432681274515591),(1442,846779546430816403),(1443,6899789433930282745942),(1444,65288783485255803557019783),(1445,788210208736329814),(1446,37782510941170765540966431),(1447,1121530463808970936),(1448,132503232176214),(1449,1044962122311000235),(1450,8762615004819518103937222629916689),(1451,4624864815131700801719130846871696),(1452,68915671624575129729958038),(1453,37782510927672060481372190),(1454,6899915550115495256221),(1457,2398328948755641090070),(1459,708176660299664045347721961501),(1460,1825580289944514897476308764278790),(1461,623959260079322441903295954970),(1462,16644423800),(1463,16644882552),(1464,114854852747398743426277468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2067716,get4 s2067716 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2067716 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc0e383791329 0x13ac272822b0f56 0x76c4bf40638102 0x139c3d787ab0956) (w 0x18c1c087ad09c2 0xc042c881fd0abe 0x4f40a781630dee 0x18e0b58121027e)) (q (w 0x1eb4270823f0f5d 0x2c4c249838100f3 0xc0c184832b065e 0x4c366816b00c6) (w 0x144366819901ce 0x198c39b87b30eca 0x15443cb40138006 0x5ac031c6ab0f66))) (q (q (w 0x4c0c7814f8d9a 0x1eba009c0030e6e 0x139428387ab169e 0x96c1f2850309d6) (w 0x3b437b42bd8c4e 0x22ac45a82a1027e 0x169415e87968773 0x261447643eb8102)) (q (w 0x21f409f8ac9021a 0xfac1c0880b0dee 0x5ac36683b904c6 0x22ac00187a90eca) (w 0x664009805105a2 0xaf2086c0030cc6 0xee63cb831b1096 0xe0440581250ded)))) (q (q (q (w 0xb4445587b30772 0x21ac459853e824b 0x58c299858d0a0e 0xd1c06881070242) (w 0xb440b581250542 0x63c355831b0d9a 0x434092c7b30eca 0xe00980510006)) (q (w 0xa0412c8b4f15ed 0x2f413581bb037e 0x143a009c38105ba 0x93c276866d0102) (w 0xb7445482130c72 0x2ba4402405189ca 0xc8c15f863902ce 0x22a447783050612))) (q (q (w 0x104c2f4879c821b 0xa0412c8533169e 0x43402881bb037e 0x1461c084eb05ba) (w 0x43634f82fb0e69 0x96c009805101ce 0x96c45983ab05ba 0x1842c7401385ba)) (q (w 0xbe40a0816310ea 0x14612d8121017a 0x1e82030c3530609 0x1e7c121834789c2) (w 0x99c50681b68773 0x90c1d7822d1436 0x2912030c061040a 0x1ec3fb82bf0612))))) (q (q (q (q (w 0x5ac073805100c2 0x6440b5810d1152 0x22cc21b82dd04b6 0x5ac0c881950026) (w 0x2a24446401385ba 0x43620985330502 0x90c36b84e111b5 0x1b2c0868b5b0702)) (q (w 0xe02086c6c70d76 0x15ac08645038486 0x5ac16e80130db6 0x10742b640138322) (w 0x1baa086c7a3082e 0x1ada29cc41d11ee 0x17fc236841d03f6 0x15462c6858b10fe))) (q (q (w 0x1bac3fb80810c99 0x11b42ca8b548aaf 0x19bc3ed858b0bfe 0x162c2ff846d083a) (w 0x436459810d0aae 0x1cd423687fb13dd 0x172e433869f11ea 0x4364598381021a)) (q (w 0x1fdc357807b00c1 0x11b2030c16b0dd6 0x17fc3ed85d7883a 0xee4030858b0aa2) (w 0x5ac07380511166 0x4a44ea40518322 0x219c34f873500c3 0x5ac459810d00a2)))) (q (q (q (w 0x14600981950322 0x1afa086c46b0dad 0x1074086824316b6 0xee636d86d90ad6) (w 0x6440b5801300a2 0x12ac20989a48027 0x17fc3ce87a108da 0x1fdc2c584eb09ca)) (q (w 0x2541bd4051882e 0x12ac25a83990012 0x115c12c89110282 0xc0c180812100ce) (w 0xb7443c82bf0612 0x11bc1e5858d10fe 0x17fc2368413134a 0x269444280958b16))) (q (q (w 0x11b427584e50826 0x1442ab858b0bfe 0x2544f740518702 0x1a7c3a288f50e6a) (w 0x25a2028c8b300a2 0xa2425880090172 0xebc4d285330282 0x104c033822f1436)) (q (w 0xc0c180823b0486 0xafc2ff830908da 0xb742918a050b16 0x4841a98302812b) (w 0x6440b580951266 0xf444444095832a 0x19c43d28129131e 0x5ac07380950d72)))))) (q (q (q (q (q (w 0x25611181950322 0x22cc04a824313d5 0x6440ca801300a2 0x4a4443405182d6) (w 0x46c1cb804c812b 0x2405c80b503ee 0x2d6c0a0841314da 0x11ae121888c8513)) (q (w 0xc0403382890702 0x14436d8ae50606 0x6540c8816b05ba 0x4845b840518026) (w 0x18042ca886b1266 0x1e8c20e846d0c12 0x1adc20e85e880cf 0x39c03385510dd6))) (q (q (w 0xe94268406782d6 0x7a4252820f0982 0x149429d853f04ea 0xf8448885090a52) (w 0x24542f8886b0fde 0x4a42ff86010c06 0x1a7c3a1873508da 0x1ce436f873110ce)) (q (w 0x19e459816b00ce 0x1ae43a285390f49 0x5ac45980670fb6 0x5ac00980510772) (w 0x12dc56040138322 0x19e4d280518492 0x13841c082430f41 0x1ad20f4c79f09d2)))) (q (q (q (w 0xbec326428985f6 0x104c033828885f7 0xb24454846d039a 0x2874456406784b6) (w 0x22ac4d280510512 0x98c12d82c91152 0xe9610988ee80a3 0xa8c29881f11582)) (q (w 0x42c0288107130a 0xbec03386090b2a 0x5ac12d826303d2 0xb2445481950322) (w 0x19e529800e80a3 0x26944a881f1034e 0xa7c43c810701da 0xb2445488ab0542))) (q (q (w 0x96c02883aa8217 0x6440b588b30216 0x14600180130592 0x58c00e807d0df1) (w 0x25bc2fc859502ca 0x1e8c2ea812907ca 0x1e043e087090d6e 0xf341e7841d082a)) (q (w 0xe0200ec46f08da 0x7a603d80811436 0xe9417dc1eb1581 0x59406881210546) (w 0x18242ca81e902ce 0x1821d5c263003a 0x19bc3268661083a 0x1abc2f881fa8773))))) (q (q (q (q (w 0x741d585ff0f36 0x1e9200ec8b30772 0x7ee35c88b300c2 0x7600e87db083a) (w 0x1e8c094855102c5 0xee21d5c41d0d6e 0xc8c29f8ab903d2 0x58c09083030612)) (q (w 0x18042ca886b02ce 0x3441d5846d0c12 0x7445983ab8542 0x130609488f8894b) (w 0x1ae43ed87a5083a 0xa8406888b3094a 0x6440b58051003a 0xc00982c9032a))) (q (q (w 0x129627286d680a3 0x98c50e8a890d7e 0x3b44ec44d18da2 0x134415083030602) (w 0xb24455805115ca 0x2b02009c0030026 0x14611a88a90476 0x18e36680630e6d)) (q (w 0x5ac00181910026 0x154610088b08a73 0x165415e456b9626 0x1ea40f4879713de) (w 0x146028871d04c6 0x27bc1f288710b19 0x1ec42848797057b 0xb243d481e900a2)))) (q (q (q (w 0x1b343d9826304b6 0x2c4c0e788b080a3 0x3b437b887b0646 0xa7c43c88ab0542) (w 0x198c29c80510592 0x6440ca80130d56 0x114a001c16b0006 0x7a61c0801388ee)) (q (w 0x13b2229c1b90402 0x31a276c0810a1e 0x14cc287c4130ada 0x20427686390502) (w 0x12542d044ed9152 0x1fc03e80af033e 0xa5450983ad081e 0x216c08887f71266))) (q (q (w 0x17fc2e385950b5e 0x31c23680e70c12 0x10144d144958826 0x13b424a85398a66) (w 0x114e221845304b6 0xf94209896d04f1 0x197412d86610bd2 0x195c07386650ca2)) (q (w 0x14e213cc4530886 0x1e9422185e90826 0x52c13c874501ce 0x54c0a8830502d6) (w 0x22fa13cc0030332 0xfdc3d14453879a 0x10543c087c10e12 0x1f41f3841d0836))))))) (q (q (q (q (q (q (w 0xc221819900fe 0x105459f407d82d6 0x2864157883f0836 0x1d8a03ec16b00fa) (w 0x1f43b8841d0bd2 0xc221816b01ce 0x14ec25f873e80fb 0x1804324886b0a02)) (q (w 0x219c253846d0bfe 0x96c221816b00fa 0x16a203ec2790006 0x1f6c073841d055e) (w 0x1e8a03fc7730e8a 0xfde23683e7883a 0x96c13c807d00fd 0x2c9c0b580030886))) (q (q (w 0x63c232407d84f2 0x1f6001807d00ff 0x1b4c5a782811491 0xe0436a888d09ce) (w 0x12ac5368b5a84f3 0x13ac27286d30dae 0x5ac13cc6db04f2 0x107441a449580fa)) (q (w 0x1b1436084950db2 0xc221816b00fa 0x54c0a8830280fb 0x1f4276c465092b) (w 0x96c1be407d8006 0x54c0a883050ad2 0xc0b581990296 0x1f416f82d7054e)))) (q (q (q (w 0xc276800300fe 0x9ec0f982e280ff 0x288a03fc07d00fe 0x544182804503e6) (w 0x9ec03f846502a6 0x116001807d09da 0x2b0203ec4050a3d 0x41c15181f10426)) (q (w 0xb4450285330a62 0xc14022807d0a46 0x1fe001815102a6 0x19ba0a5c41d1071) (w 0x106c20a8a7504ee 0x20e44604277883a 0xb8e0c7804502d6 0x5ac022818f04ee))) (q (q (w 0x19c40a587da84ef 0x63c022816b04ee 0x2a945ae8b6c8297 0x28fc404427784c6) (w 0x9dc20e871b08da 0x63c131844302d6 0xb3408282a70006 0x416022807f0296)) (q (w 0xe0413bc4e90ed9 0x98c0828a2706fb 0xc0a88153060a 0x11403f814b059a) (w 0x114060810080ff 0x110c0b584370332 0xc03f804505a2 0x5ac2ad831c8183))))) (q (q (q (q (w 0x30403f8199008a 0x18142a0846e8203 0x24042e085c510d6 0x1dc43ed86b70636) (w 0xa9c1668211154a 0x98c221816b0202 0xc03f8199008a 0x1fe00184ed0182)) (q (w 0x1140b582d104f1 0xb8c34b404580fe 0x22dc294831b054e 0x1804301886b0fde) (w 0x1b64462841d08da 0x1b6c221816b008a 0x13b4001807f0d8a 0x64423240458006))) (q (q (w 0x116001804500ff 0x239c5a783ff1345 0x72c27287ab0f5e 0x1fdc2c785ab052a) (w 0x96c3d4871d0102 0xa045a740c181ce 0x139c58987af0f56 0x3043d6807909c2)) (q (w 0x54418286630aa2 0x1b340b58153031e 0x53a03cc003008a 0xb7c2b540c1808a) (w 0x54403c83050c86 0xc02280c102a6 0xe040eb887c80f3 0x5441f582a3060a)))) (q (q (q (w 0x664331810702a6 0x1f416881250a66 0x5ac03c873704d2 0xc02287650d9a) (w 0x18fc0c7866280f3 0x1f6022816b0246 0x188428084bf0f59 0x14c31e858d0a76)) (q (w 0x1d94366809b1186 0x14e33187b10a12 0xb345898b5d1161 0x5ac0c7815100a6) (w 0x1f413184650886 0x1143d9825b00f2 0x11600184ed0006 0x198c355805100c5))) (q (q (w 0xc03f804480a3 0x12dc25987dc8007 0x10d2029c535008b 0x14cc29883ff072a) (w 0x1e622485e880c7 0x1f646689d70cf9 0x1fe46688e10d01 0x26e58580db0ce9)) (q (w 0x1e2060c24b0e4d 0x147a080c76301b2 0x12ac5a785350802 0x10341f287a2820b) (w 0x4960e789348247 0x9aa0a5c00f15e5 0x53e09e8151135a 0x54e1c081b90025)))))) (q (q (q (q (q (w 0x18e4108c2df08ad 0xb5c299427982a6 0xc4d782e38a2e 0x9e61718278863b) (w 0x8641f5c00d040d 0x9e2200c54b04d6 0x104c13cc33310e6 0x228405d811a886f)) (q (w 0xb7c479851504d6 0x7a422bc2e30092 0xc21b819908cb 0x2ab434f44378826) (w 0x2ab436544bf8e6a 0xdc425f891b0d2e 0x22c4d083d70792 0x504439819900d2))) (q (q (w 0xbe405e814f063a 0xc0b5812105fa 0xc7622e8400829f 0x10c418e845d1359) (w 0x21cc1828279063b 0x115c31c42798666 0xfac135445785c6 0x26b45008a54897f)) (q (w 0x115c21784bf897e 0x13b63cd83050182 0x18e429cc2510e4d 0x1e6c2768331065a) (w 0xa26272828889db 0x11942178153097d 0x115a25fc003060a 0x139435a44579676)))) (q (q (q (w 0x944144844b0a83 0x115c08988a90c72 0x13b425f8331065a 0xc0b582790332) (w 0xe0421b814f04b6 0x12e40a9863884f3 0x171c1a782a70a6a 0x110c22e846d0c12)) (q (w 0xccc18282e30802 0x5ac1998305063a 0x4ac2ef42898da2 0x245421d80e101d2) (w 0xe7c1f285e909d2 0x1b041c084651342 0x17fc2f886d10d76 0x1b2c34b844b08da))) (q (q (w 0x53c13c82890332 0x4ae21b800302d6 0x163c0a7c8550e3d 0x196c04087f704f3) (w 0xa26073816b031e 0xc76375844b11ed 0x1cbc3b182890d46 0x4ac144c16b0d8a)) (q (w 0x78a095c381086e 0x5ac0c7866307ca 0xaf20f1c73704b6 0x141c05181b1085a) (w 0x115c299826b0416 0x1bd43d3825b05c6 0x2a9a051c6ab0ef2 0xaac42a80a30826))))) (q (q (q (q (w 0x11c2c782a70552 0x66435588a30dd6 0x1e5c39b80e703c6 0x96c09586cd0eca) (w 0x28e001838102d6 0x21ec2a58219040d 0x4ae19984950602 0x4c02482df0235)) (q (w 0x21ec0a080b9016a 0x2d620983810606 0x78e008800f0281 0x78c12884ad0fb9) (w 0x9ae1988b3b05c6 0x3407a80cf0235 0x23cc28a8207000e 0xc1c0a5804905be))) (q (q (w 0xb8c05a833104d6 0x146205ac4131676 0x81a07ac44b0252 0x9e4499411b82a6) (w 0x46c180415381ce 0x8440a5411b90f6 0xcc459d826b060e 0x112c4154211865a)) (q (w 0x9e6365869704d7 0x4ac0cc82110235 0x24ca108c0030146 0x52a15ec1210fca) (w 0x1cd415e83070a72 0x54c4e1882a857b 0x54e18483070242 0x52c128826b0a81)))) (q (q (q (w 0xc241c082bd02a6 0x9e4454832d0662 0xc241c0816b0512 0x1f9437541138226) (w 0x1d943cb87370d56 0xc2410881130d9a 0x4ac0cc80b50236 0x28e0b580030146)) (q (w 0x2d62a584d50e4d 0x6e405a815116ad 0x11456040b58666 0x11629a88a9016a) (w 0xccc26a8a1112e9 0xb440c78044816b 0x13ac53186d6808b 0x2d4393411389ca))) (q (q (w 0x2b8457b40b59152 0xe040228107016a 0x28c00182d11152 0xc0443d81a8808b) (w 0xccc02280b5929e 0x28c16888ab0006 0x14e40608ac0808b 0x1140cc82d11152)) (q (w 0xcc400740458146 0x14d40f881a710f6 0xa7c4a7810705c6 0x22a445580450542) (w 0x11600180a305a2 0x28e198832d1625 0x1aa2022c0450349 0xa4420b8147031e)))))))) (q (q (q (q (q (q (q (w 0x107415780e71432 0x1b2c3d187350ec6 0xabc3e9411b82d6 0x19ac040889d028f) (w 0x54623c80e709d2 0x21a0a9c38102d6 0x72c1f083cd079e 0x103420784710392)) (q (w 0x16ac42a85ff052a 0x39c3fb858f0b16 0x196c397841d0102 0x54c3b3875f0ee2) (w 0x21e12d838102d6 0x181429488d908d9 0x54e2e185c50fde 0x1b6420e82af11aa))) (q (q (w 0xccc04386c50d82 0x46c001816b031e 0x21e1c0804504b6 0x1bac1a782af0d6d) (w 0x16b437d85610b7e 0x72e0738229052a 0x21fc04ac44b0129 0x1fdc157858d0d6e)) (q (w 0x72e12d81cb1432 0xae415a83170361 0x94431c4211869a 0x112c030426b8496) (w 0x1860e588670d3e 0x1cbc0e5c41d0639 0x18413cc7710d46 0xa262258a5a80c3)))) (q (q (q (w 0x1a5c20e82bd855e 0x18436286c10db2 0xe040b5811b010e 0x1692030c25b008a) (w 0xe02043c5c70922 0xd6c012411b9622 0x184430985c90b32 0x141c29284a908fa)) (q (w 0x111c22283cf0a92 0x18dc23687f90886 0x20404385ed0c12 0x139427584e90cd6) (w 0x46c5918025883a 0x9dc52e83330702 0xe7e1c0816b031e 0x1df4380844b0155))) (q (q (w 0x1f4c200c41d0d66 0x5ac08d84eb09d2 0x1841cfc39f0702 0x2d9a030c0450006) (w 0x1d0c36c86b701ea 0x1cfc15e86b2886f 0xe0421b84e9083a 0xaf413c86c4857b)) (q (w 0x5ac09583811622 0x1860308003008a 0x4ae16682c316b1 0x297213cc3311569) (w 0x4ac1504025804a 0xaf622584c08257 0x152c283844309e1 0xe7c03044378a8e))))) (q (q (q (q (w 0x1164588003008a 0x4d4213842908a5 0x18140b2846d08de 0x171407180dd0b16) (w 0x20446a8b370b7e 0xe04022805880c3 0x6fc10c89b0808b 0x38e19886fe81bb)) (q (w 0x2b4210cc3311565 0x104c29a40e381c6 0x114e0d3829e873f 0x2caa22bc00b001e) (w 0x119616888a901da 0x21cc18180e30c71 0xdb4231885281c7 0x2b3c0d9436b86d6))) (q (q (w 0xa8415182630c72 0x1f6422487a086db 0x19c4224866088c7 0x125618d82be8923) (w 0x1b6a254c9ef0fb2 0xc6c3ec44ad94ca 0x4a43d044bf8d6a 0xcac4bc44c18d6a)) (q (w 0x186157806089db 0xc1a22cc79908b1 0x4aa2a0c14b03c6 0x2d34338412b9582) (w 0x20420b82270cb2 0xc4407384928ab7 0x1d3439a86610f4a 0x15b64a68af68ad7)))) (q (q (q (w 0x14f2029c2df00a5 0x1d643a087d9026e 0x14d22ccc4e50ad6 0x39c2558b37054e) (w 0x168639687550cb2 0x168409b89551031 0xf8a2d2c4eb0a1e 0x124c1f1c621061a)) (q (w 0x39c12e858d166e 0x1d7438687451032 0x169424884490f8a 0x148c2ad83e50b32) (w 0xe0427484eb0ad6 0x4dc469858c8ad7 0x89c07386590fce 0x53a2ccc8f50102))) (q (q (w 0x1fdc2d0858f0826 0x53e396875901ce 0x97414a822505e9 0x16ac39f822581ce) (w 0x20642c6858f0b6a 0x2c442cc814f026e 0xe0427284eb09d2 0x16ac112414f80b6)) (q (w 0x20442c6858f0b6a 0x1d5c588873f026e 0x89602d838109d2 0x1141c0816b14ba) (w 0x1b6c20e8b5a8b33 0xabc59b45a18db2 0x14822d2c7a30cc2 0x16a6083842f1542)))))) (q (q (q (q (q (w 0x1e722ecc0451135 0x17be27587270956 0xc442f787e51031 0x17d627584e5110a) (w 0x17d429a85a90a61 0xe04168816b0ab6 0x8ac1758a508b53 0x16342c886210abe)) (q (w 0x2a0440c85d1038e 0x14cc17185ef0a0e 0x2682175c2d10a6a 0x11b41e584430a5a) (w 0x20642c585ff0ff2 0xbac20987271622 0x13a42d4866b0102 0xb44454838102d6))) (q (q (w 0x17642cc804500b6 0x157e3f2816485d7 0x1744187c30f0d65 0x16a61c084e91622) (w 0xb440b582eb031e 0x2aca175c5d90b32 0xbac52e45ef8682 0x13ac3d542eb8702)) (q (w 0xbae17588b08beb 0x211a308c1f704a9 0xd3c23682b9088a 0x16fc2ff83cf079a) (w 0x107440c858b013a 0x1c343ed87a50ce2 0xc2c18687830f8a 0x107421046138622)))) (q (q (q (w 0x1bc43bb87a5025e 0x5943d186610f32 0x17142c586051036 0x20a41a680e50b7e) (w 0x18ca2adc55b0c26 0x1ee4423461390d6 0x11141e7877d0e02 0xae423687f9088e)) (q (w 0x17fc1a78b23083a 0x19ac59e858b0b7e 0x13a42e8830b061a 0x2cf433544458702) (w 0xa9c1a785bf0b16 0x2c441c084e9088a 0x17642cc816b088b 0x1141c0805b05d6))) (q (q (w 0x16cc11382f2808b 0x1f942df881b05d7 0x2c4409b830f069a 0x1140c7838109d2) (w 0x208a022c5d902d6 0x4dc3f28819044e 0x114458418f8622 0x120423e8524808b)) (q (w 0xdf40228a5e85e7 0xd3412d88c6808b 0x162c2d585bf052a 0x204335430f8b1e) (w 0x14961c0848189d2 0x10f2036c44900d9 0x2741f2871f08d2 0x1c143de877f01ce))))) (q (q (q (q (w 0x163443f84e50f22 0x5941c0858f10aa 0x14f42b7446982fe 0x14d229ec17f0a1e) (w 0x14f4224888509e6 0x5942c7885501ce 0x112449744f382fe 0x13cc44587950a6a)) (q (w 0x5fc0b2858b0bfe 0xb8c10c81e689e7 0x10f4209844300a6 0x16407383e50e3e) (w 0x13ac272846909e6 0x21542c6887f09d2 0x16fc1a782a70b1e 0x5fc1c081650b16))) (q (q (w 0x13ce255853488d3 0x11a439e80c70e82 0x13941a782a704ea 0x162c2df838109d6) (w 0x13a4335817f02ca 0xd34292811b0702 0x5fc0b2858b0b7e 0xf3c02044698a4a)) (q (w 0x6bc106809d0132 0x1b42dd85670642 0x7241d689e10a9e 0xc3c42a8571033e) (w 0x39c3fb858f0b22 0x4c409a812105d2 0xd3c13a82a70222 0x1061c0805902fe)))) (q (q (q (w 0x16fc2c587f70f1d 0x13a40bf80f70082 0x39c02c40418702 0xe040bf80411052) (w 0x2af419783048083 0x14d44ad82d70ad2 0x31c3a084ab00a6 0xe0427584e50e7a)) (q (w 0x1b4020866a80db 0x51429284690242 0x10608d838109d2 0x59427280ad0fb1) (w 0x1b61c0817f0102 0x9843e781050605 0xc2416884eb00da 0x5942c585bf069a))) (q (q (w 0x1b61c0817f0102 0x253410c813304a9 0x1fe423683cb0886 0x1f2425585350826) (w 0x13a427580ad00da 0x1c9c04386091152 0xb440bf808102ca 0xe0408d80590702)) (q (w 0xc0c08287c880db 0x13a427587270133 0x1f22056c2d10702 0xcbc41480d115c2) (w 0x162082c17f0612 0x1f245a7850714a2 0x414393830304b6 0x21c313806d0242))))))) (q (q (q (q (q (q (w 0xb44454866b0102 0x13ac274811b0082 0x1cd2020c17f0702 0x1694036c78501ce) (w 0x542082c17f0e6a 0x446274878f02fe 0x18242248b5508d9 0x5fc1c08081010e)) (q (w 0xe04274811b0faa 0x2c4401287d28267 0xe0427481330666 0x104088805902fe) (w 0xe04274866b0702 0x14f409081c4804b 0x143c29a8885004e 0x1022013c17f147a))) (q (q (w 0x39c34f87450252 0x5fc01382a7166e 0x9e27584e50102 0x2401480cf0231) (w 0x14544cb8397009a 0x14c17185350a66 0x31c18e86b28053 0x162c4f740418826)) (q (w 0xd3c07385bf0d3e 0x33e040817f166e 0x33c15380410051 0x114274811b004e) (w 0x9e012838102fe 0x195c32680f50aad 0x5fc1c080270cc2 0x172a013c1a5004a)))) (q (q (q (w 0xfa2020c69f0896 0xc5c04e831d0ab2 0x1e043e087090d6e 0xabc15582a90926) (w 0x5fc06780e70aae 0x112c030409d8102 0x1e2437687930d4e 0x1860bf809d0eea)) (q (w 0x197c33781cb0c99 0x9c082804100c2 0x9e012817f0702 0x83c18d86a50c2d) (w 0x141c29d853f08fe 0xf3429a8533110a 0x11bc209841b082a 0x1aca020ca3d08da))) (q (q (w 0xa4209846d0896 0x139427584e90082 0x46c168817f0702 0x20404386470c12) (w 0x1e52020c17f0702 0x11b424a84130052 0x1e14353844b13de 0x21c30482d10082)) (q (w 0xa60bf83810102 0x21c2fc80950ca9 0x46c1c0817f0102 0x174c108834e8083) (w 0x10a421383cd0b7e 0x27bc236846f0b16 0x1e143c986a70896 0x1043ba87890dda))))) (q (q (q (q (w 0x20404386090052 0x19aa014c17f0702 0x9c1c0802909d2 0x2582012c045004a) (w 0x9e29d853f0752 0xa62098817018d 0x10fc0d183a11209 0x16ac0908295087a)) (q (w 0x16342c7830f10fe 0x104c02981e88083 0x4a030c17f08da 0x216c014801380a6) (w 0xa61c080610bfe 0x14e18082790295 0x21cc02980dd0c71 0xccc4d6854b0a72))) (q (q (w 0x18622184490faa 0x21e0bf80e71139 0x25627482a70e7e 0xa2009c50f0025) (w 0xe042748b1100c2 0x1864268b248053 0x14ca04ec92d0bd9 0xa402c40cf89da)) (q (w 0x106c02040298702 0x112c375831d131e 0x1ac43da81290083 0x10206ec0e702fe) (w 0x5fc35a84c10f7a 0x11dc4cc404181ce 0x374020825101eb 0x139427582290236)))) (q (q (q (w 0x1061c08083010a 0x179206ecaed0a81 0x112c00940418082 0x5fc1c084e90d66) (w 0x9401480410236 0xd3a009c38100b2 0x51c014c17f00c2 0x1061c084e90452)) (q (w 0x21c030c2af1645 0x58a020c3810082 0xc642ca81b113c2 0x20ac15c82b50c12) (w 0x5fc2248a5b08da 0x20ac4c0834e810f 0x4d409880e50aaa 0x16544ef816502ce))) (q (q (w 0x112423686090b8e 0x10423c410582fe 0x9a009c0130702 0x4c02c40419556) (w 0x119422940138702 0x1c9c128824b1582 0xb4445488ab027e 0x9440a58ac88223)) (q (w 0x2b4195832f0e4e 0x2b616888a90222 0x17f430381ad123d 0x4c6045802f078e) (w 0xc0c128824b1581 0x44405683330e4e 0x2daa056c2d11152 0x4842c28885073e)))))) (q (q (q (q (q (w 0x58a088c2d102fe 0x1f6415f85a701be 0x13940bf84c1097e 0x4ce0418085147a) (w 0x14d429989451109 0x20ac2e0841310d6 0x4cc04c8309069a 0x13ac272809702fe)) (q (w 0x1ad2099ca3d09d2 0x27ba0a3c17f0952 0x5460bf8217057e 0x544442839f03f5) (w 0x4cc0a380990612 0xb440bf8a3d0222 0x26627484eb09ca 0x4ac0f1810905c5))) (q (q (w 0xf7412582510142 0x1140a0805f0e4e 0x139427581311152 0x42616888ab0702) (w 0x92c1288ac101b9 0x46c04c81090e4e 0xb44454838100b2 0x2660128013015a)) (q (w 0x1e72056c2030609 0x2aa06ec8411686 0x1bf43bd8109883a 0x67408441118f9a) (w 0x2d0c084c60d0b7a 0x2d0c422411b8222 0x4c608d84490f9e 0x92c005413381ba)))) (q (q (q (w 0x51e3cd87271082 0x3b404681dd1459 0x44408481518086 0x1f3c0a888448213) (w 0xb0c0a381090892 0x4fc09e8133059a 0x42627484eb05d2 0x284125804903cd)) (q (w 0x1bc045872707ba 0x26dc455879f0262 0x1c9c12581e680df 0x42403782cd136e) (w 0x2d1a037c4e909d6 0x26dc2cd4109827e 0x1e443c681510212 0x1be27284eb00de))) (q (q (w 0x8641b680ed0c31 0x1c9c06e811b0886 0x4fc199887305d2 0x272439340dd827a) (w 0xb0c21b80531582 0x13ac06e82a7059a 0x1074199887309d2 0x1f2423b891c80a7)) (q (w 0x14c4db80e30e4e 0x1bc19980590fa6 0x5fc1c084eb09d2 0x1f4c200879e80a7) (w 0x13ac274805900df 0x3c5608aec81bb 0x5fc06e83808223 0x18e42a0405380a6))))) (q (q (q (q (w 0x11404c80528237 0x2b2009c013004a 0x4458f4025865e 0xa0431c40538016) (w 0x2b60bf856a8133 0x4c600380090285 0x92c1e488e5021d 0x268448d83d706e2)) (q (w 0x1cc2098431018e 0x43e06280110232 0x4ce3ac88230fb1 0x43c0a3c00f0285) (w 0xecc2b6410f8242 0x268448d83710792 0x32c08c8413018e 0xf74128824b021e))) (q (q (w 0x48403d82270266 0x43e454838109ca 0x304099c011028d 0xc243f241479152) (w 0x2684221807502be 0x51c06581190a1e 0x2184087816504a2 0x4840bf80450262)) (q (w 0x4c393805b015a 0xa42a6410f9152 0x25416b82290496 0x1c9c128810f054e) (w 0x4c02d8381015a 0x1f1c0c7879a8053 0x17f204ac17f0ea6 0x4455e800f1332)))) (q (q (q (w 0x110c04f410f8016 0x5540ab8309050e 0x12c5498532813f 0x1d40a3ca4f1342) (w 0x32c0bf809f02a3 0x55c26e8af6813f 0x43c065814700ea 0x1c9c12883dd0496)) (q (w 0x43c16b838109d6 0x13ac04a82510496 0x11405683810e4e 0xa6014801300b6) (w 0x11841d8806b0369 0x86c0aa815b019a 0x1cc05080430426 0xb5c0a881548087))) (q (q (w 0xf8c023406b8196 0x204412e858d0fca 0x5fc3a087bd0e0a 0x13ac27285370a46) (w 0x14b204ac13709d2 0xb5c171814708be 0x26643db40ad8266 0xb5c04f41518906)) (q (w 0x544125810f015a 0x2c4404a83dd04a2 0x16c0bf814f0eae 0x1141c084e909d6) (w 0x1522014c0290026 0x145c19f814708be 0xa1c0af409585ae 0xdbc25a8534813f))))))))) (q (q (q (q (q (q (q (q (w 0x12dc29a40ad9342 0x56c38c8156821f 0x1d44d0811e829f 0x31400881570092) (w 0x334026811e8093 0x22a44d080ad06ca 0xefc4418a6a823f 0xec4032837a82a3)) (q (w 0x24c4151815113f2 0x13ec4a6839b0436 0xd8c1ea807709ae 0x4c416881b9023e) (w 0x2684087811e80ef 0x9520a8c2d11152 0x2f440a4155953a 0x1c9c03b815482bf))) (q (q (w 0x1014230407785a2 0x137404f8b4e82ab 0x4cc02580cb06f6 0x1c9c1ee82510142) (w 0x17c03280770182 0x4c40af814314d6 0xb444548013008a 0x3345a4404b8052)) (q (w 0x22a44d080ad023e 0x135c2b6405f85a2 0x1c9c1c0805f07aa 0x248402f40778372) (w 0x184427d405f82a2 0xeec1de814e813f 0x1dc02f83d5013e 0x86c0ad405f8e4e)))) (q (q (q (w 0x2684299815500e6 0xbc0da40739152 0x2cd2021c0430116 0xf5c02180c50436) (w 0x10e168807306d2 0x183c25c86391261 0x562039c2d11152 0x1cc1b780cd080a)) (q (w 0x26841a185350a66 0x1de16888a9028e 0x24c431c827d00d5 0xeec3938251129a) (w 0x1dc1eb8075029e 0x114025805f0086 0xa416888a90026 0x24c414e811c8087))) (q (q (w 0x14541b7860f072e 0x22a44d085350a66 0x117c26c404b85a2 0x12c540405f8682) (w 0xb440df81b900be 0x14cc03985da8097 0x22a44d082e30a6a 0x7c4540406b85a2)) (q (w 0x3442e640738a6a 0x9b40ea82a106f6 0x4cc03984131502 0x29ac09881211152) (w 0xb440af814300ca 0x32c19f8a8680eb 0x3c00581a680ef 0x1ce45480731502))))) (q (q (q (q (w 0x27fa045c63908ad 0x6cc03881570206 0x22a4039808b1242 0x452038c45f05a2) (w 0x3ac00882a303de 0x1dc03a8071018a 0x12c035836308be 0x1ce16888a902fe)) (q (w 0x117c03a804900e1 0x22a404a806b06c6 0x5fc039804b05a2 0xa400980450086) (w 0x10e0d584528053 0x116009817f0449 0x5fc1c085a91131 0x4c014804505a2))) (q (q (w 0x1160c787da8053 0x162c2df8061069d 0x2c4439f817f1022 0xe0402d889909d2) (w 0x37c18c87fe8093 0x21c41589df069e 0x182404280830b8e 0x112420e846d020a)) (q (w 0x1d443ae874d0eb6 0x12e0bf86e30e92 0x1160bf80450f45 0x17841bf844707a5) (w 0xc342cb840f08da 0xad415c88550bfe 0x2d8c2c7858b0fca 0x1f9c485870d0f8a)))) (q (q (q (w 0x5fc5888137031e 0x18620e809709ca 0x1ae11381611045 0x4bc5a0838511e1) (w 0x18143fc806b02ca 0x170c2e2858b0fde 0xc444d4882b0b7e 0x1e6437887770f4a)) (q (w 0x1ae072841d02fe 0x184035818f0fa9 0x11602284e902fe 0x156a030c17f0abd) (w 0x5fc1c0804b008a 0x5fc2228380808b 0xae422388468097 0xd3c23683f106fe))) (q (q (w 0xc34185840d081e 0x1f9442a85bf0bfe 0x1f9c485858f0b16 0x1ef409b841d02fe) (w 0x1ae272877f0e0a 0x8aa038c153069d 0x10b40ff881b101e 0x154c0d881c70a9e)) (q (w 0x1c415382b90546 0x5fc184830d0616 0x18417585be80e7 0x1ca030c17f069a) (w 0x1ac06880e501be 0x13943de87050efe 0x1ae09b8061083a 0x111c2e785e107a5)))))) (q (q (q (q (q (w 0x103c23683f106fe 0x17fc17983ad081a 0x163c2c587ef10aa 0x4dc20e87e71216) (w 0x214c04c854880eb 0x16dc302846d0886 0x96c113824b05ea 0xbcc1ad807280ef)) (q (w 0x7fc22385df0882 0x17fc17a846d0342 0x162c2da887f0fde 0x1dc40d858d0b1e) (w 0x37c150825104b6 0x1ac03a80d101ca 0x1841848071054e 0x12c04b8b11026e))) (q (q (w 0xe0427484e502fe 0x1143ab8b6d083a 0xa4024838109d2 0x4e458801300b6) (w 0xa609f813d0ded 0x297a022c51f0a65 0x160409c40138026 0xb7c0874005800a)) (q (w 0x12e22487ce8093 0x186157841d0a55 0x1ae197832b1445 0x1ada038c32b0ddd) (w 0xabc55240738f96 0x4430540778a9a 0x280a041c00f0016 0x4430340858a0e)))) (q (q (q (w 0x14ca043c00f0016 0x11243cf4085810a 0x4c1be40958faa 0x27e0e38a308027) (w 0x26ca050c2130295 0xcec4e440ad8426 0xc1c192814a8183 0x2c0c3e940c58606)) (q (w 0x27ba065c7d50fa2 0x1932066c44b106e 0x136a06fc17302fa 0xb4a072c1bf066e) (w 0x4404541038646 0x6ec0df82588117 0x37c4f9864e820b 0x91c0818b12821f))) (q (q (w 0xa7a08ec195049a 0x133c19481eb00a2 0x474331816f06aa 0xb2449186ab0d9a) (w 0x5cc48640518026 0x47e0b981e4823b 0x4be2fe84e30c0d 0x2bfa098c33915fd)) (q (w 0x1aca099c2490c62 0x1b5439f80cb0396 0x4cc08784e90f3e 0x13bc011838104a6) (w 0x4e645880130a6e 0x1d5c3ea811f0d65 0x1ee438086d50e7e 0x22c409984e90efa))))) (q (q (q (q (w 0x1c9c00983810272 0x4e60b9831c823f 0x50e491824905b1 0x1b54359817300dd) (w 0x47c0a18b030f1e 0x4c1c084e909d6 0x1c9c1c084e90f5a 0xc8c1928afe80df)) (q (w 0x4c09983808287 0xd5400180588267 0x47c037814305ba 0x4e20a1c0130702) (w 0x1cfc35987d3083a 0x13a43c786d50f3e 0x1c9c1c081330286 0x40c124811a8267))) (q (q (w 0x51e27287ae8287 0xc0818b130492 0x47c03781330f0e 0x51a037c0130702) (w 0x93c3934103849e 0x22a037c01300de 0x37208fc33b066e 0x2c0c1298381021e)) (q (w 0x4c03782c9124a 0x1fec57d40dd8e4e 0x53e28c89ee8267 0x43a06ec0dd1161) (w 0x240a0a8c16b1546 0xc0a141539506 0x55e2d086c882ab 0xc5425584eb0da5)))) (q (q (q (w 0x554361831302ae 0x1b44129864f02a2 0x1a5c06e86db0d92 0x4c03782c902a6) (w 0x4c44814151894a 0xafa098c2c90c62 0x197c3a58b3d0626 0x9a0a9c6a70f2a)) (q (w 0x12ac44285070f6a 0xf8420989a50a66 0x10fc21e846d06b2 0x162c43f886b0bfe) (w 0x3344f783cf0b1a 0x19ac04086b30252 0x13bc0a984eb09d2 0x54e1648253021e))) (q (q (w 0x105c18982bf15f5 0x54c3a686a90f4a 0x54e1648253021e 0x50c1248ac10215) (w 0x4c416488a902a6 0x1adc20e81f48217 0x53a0a1c6b90d42 0xee404081430252)) (q (w 0x10a44358040829f 0x7d4066858d084e 0x1d2c3c98081167a 0x1e543ba87890cbe) (w 0x106274814f0d4e 0x1e1420b813307ed 0x10608780410e9a 0x55400e83ab0f8d))))))) (q (q (q (q (q (q (w 0xb24129810f1166 0x2aac27480268267 0x17fc21e846d07de 0x162c1e7887f10d6) (w 0x4a40b280cd0b1a 0x1e243ba87950d4e 0x9e3c280810f26 0x42c02081330cbe)) (q (w 0x5442778253021e 0x4c03781311166 0x7d2085c72701ba 0x248c54a413182fa) (w 0xd52099c1bb0592 0x29cc1518309020e 0x1a5c0fb81eb062a 0xb2436d864f02ae))) (q (q (w 0x267a0a7c24d021e 0x5460dd82c903ee 0xa7c00e84e50081 0x43c45982c903d6) (w 0x760a8814f049a 0x20406683d1004d 0x7435387850cbe 0x22cc087814f02a2)) (q (w 0x1bc085824d0266 0x5a200ec0dd0026 0x204068825b0c3a 0x7ac33182a3053e) (w 0xce409b8b13049a 0x248c481874f0612 0x184a013c2c90c62 0x2cf2020c5b510fe)))) (q (q (q (w 0x1ebc129866302de 0x106020858d09ca 0x1d3c0aa800300a1 0x1aac3c387a90082) (w 0x1b343cb87b3004e 0x3741c0801d00de 0xe0400e81030026 0x18c2a440038026)) (q (w 0x1a0200ec5170027 0x19d2013c17f02f2 0x1162020c17f0316 0x11b41e783a707e2) (w 0x59c2c585ff08e2 0x36420b866112be 0x2c37940518eee 0x2bba037c011001e))) (q (q (w 0x5e4066c64b048e 0xaf435b40dd82fa 0x260c08f41038f46 0x21ec55782a08217) (w 0xd540cb8acb0606 0x5e40b98672823f 0x19d40c186968267 0x3643c641338266)) (q (w 0xaf4068810b0d1a 0x88c00186b31622 0x42e1b584e909d6 0xcdc08582c703cd) (w 0x1c9a085c4e90676 0x94c0cb414f8446 0x2724041415186aa 0x29e415e8b108107))))) (q (q (q (q (w 0x2bba0a9c2230006 0x272437741559392 0x20c0a9815501b2 0x53c0a882c1058e) (w 0x29741b58a790216 0x53a041c2230006 0x4cc04182cb1602 0x2ada041c2230006)) (q (w 0xa8c14f849f0176 0x93c0f581f70fba 0x54e040869c8217 0x1443d141558cd6) (w 0xc53c815480a3 0x29e429b80510446 0xc34782230006 0xd540c980590446))) (q (q (w 0x14619e814509d2 0x79a043c7bf010d 0xb04163814f0492 0x14604184e900a2) (w 0x13a429b85230195 0x14452e40cb89ca 0x2a2436b40518196 0xd5416082c701ba)) (q (w 0x20c19e805102d6 0x88c001827709ca 0x1be3cd806e80a3 0x2c12041c2c51091) (w 0x199c02940cb8296 0x5662838a5082ab 0x56e51182470c9d 0x55c0afcb3d0cbd)))) (q (q (q (w 0x11b4224879482c3 0x1d2c0b0858b0bfe 0x5a6377824702c3 0x4dc59e88fb0199) (w 0x11b42748094819b 0x19620b7c58b0bfe 0x91c0c1c1670102 0x5bc06686e51636)) (q (w 0x88c001816902ae 0x1a5421587da819b 0xc53c80cc82d3 0x33616582c10446) (w 0x1dd43538b3d00a9 0x1d2c34287950dda 0x22cc111800302ae 0x198202ac6090b2a))) (q (q (w 0x15620cac06f048e 0x14a401e84210a22 0x162c3f7857b0bfe 0x82c04081670b1e) (w 0x1e8c0ca878501b2 0x1a1c3bb879900de 0xc0ab87a50de2 0xb2c16082a70446)) (q (w 0x36408e403d819a 0x1b2c343874d0d52 0xc3c286090b2a 0x29e401e40cd8446) (w 0xf616582230006 0x37433a818902b5 0xc160803d01bb 0x23ec325403d8446)))))) (q (q (q (q (q (w 0x59a08ec137167a 0x2c6c0c1415b8102 0x36456a411d823a 0x112434a87db0307) (w 0x162c42a85ff08da 0x5840ab811d0b1e 0xc53c82230006 0x57c36441618446)) (q (w 0x107c5ad415f8e96 0x57c08e86db0cea 0x88c00186090b2a 0x354140808a823b) (w 0x254453988a90492 0x734209879101ab 0x1b243ca865f0262 0x54c34a41318e96))) (q (q (w 0x11b422484ad0922 0x1a540e6864a82bf 0x104c20f80d50d22 0x58408e813102be) (w 0x1ca208ec2230006 0x1b2c3438785082e 0x88c00186090b2a 0x401d80fa8263)) (q (w 0x9bc275840f06e6 0x15ec42a808b0b92 0x11442c7824910de 0x1e842bb83a7079e) (w 0x1084238846d02ce 0x105c20f80d908ce 0x1ddc3cc86610f0a 0x1b2c3d2879b0d0e)))) (q (q (q (w 0x5140c9811d0262 0xd540b582230006 0x5440a74001807a 0x88c001803d0002) (w 0x124423384628003 0xe741bb403b88da 0x6ec1638a94807b 0x4f405a40018002)) (q (w 0x1bc05acac1136e 0x107c0c9803b0492 0x1e6c3438785023e 0x2d438740fb86aa) (w 0x35453c40b58f8e 0x2d4224846d0826 0x107c3ca40b58492 0x58c08940d58d2a))) (q (q (w 0x35448885f90b2a 0xa8c1e480d10732 0x6ac0ee802f06f2 0x14841b283df0976) (w 0x9a4090813f12a2 0xe942098a8d14f2 0x41412c803b10f2 0x3ec1aa8197016a)) (q (w 0x2d611180030002 0x47c2368a750f15 0x3ec05a819311ba 0x4111800306aa) (w 0x91c124803a816b 0x88c0018a7900de 0xc140b7896a8077 0x1e5438780d9099a))))) (q (q (q (q (w 0x11b401d84490d2a 0xb04165815714f2 0x41118003016a 0x64c20b81668077) (w 0x1a1c3c2811f01b2 0x88c00186cb0f36 0x253c07740b586aa 0x26dc131813d0542)) (q (w 0x199c06c815a81f7 0x1bbc0458a8915de 0x20432541058492 0x1b22089c16511f6) (w 0x134208ec65f1086 0x9a4090811d0226 0x41412c8879074a 0x88c001819701f6))) (q (q (w 0x1abc487878a81f7 0x64c08f86d10d16 0xc1aa80b501f6 0x23a205ac5950446) (w 0x2bbc55286ef1576 0x36434740fb854e 0x4160b384e90f1e 0x29e43388a850cbd)) (q (w 0x3ec0828081048e 0x2d416082cb02ae 0x182430185950fde 0x411180030076) (w 0x4163810a8003 0x372000c2230006 0x5ac1aa82c1058e 0x611180030002)))) (q (q (q (w 0xee1118b4f0e4d 0xaf40a180750d41 0x11b406684e500aa 0xec0ab8a790206) (w 0x22cc150893101a2 0xc19a827d050e 0x22a01dc0010446 0xec00088a90436)) (q (w 0x22cc066846c80ab 0x1f9a03ac06f0672 0x2bbc37280d902de 0xd1453c8339098e) (w 0x1d60ab8a7900ea 0x88c001803b00aa 0x1154523403b8002 0x1c3c57786af140a))) (q (q (w 0xc8c19383250116 0xc2411180030076 0xc03a403b8002 0x22cc2ae40558446) (w 0xc943878aef154a 0xb041658055064e 0x88c001803b054e 0x2bba01dc0010612)) (q (w 0xcd4541833902f2 0x88c001803b0266 0x2b8422740018002 0x4127814e8077) (w 0x5f40c486748003 0x193c0bc864a80ab 0x107c346405580aa 0x1d8420f810080eb)))))))) (q (q (q (q (q (q (w 0x1a043b986c5004e 0x14400082230006 0x14650286388003 0x30205ac3490001) (w 0x215c3f340c1837e 0x1f4a06ec71f019b 0x29435b40fb89c2 0x1e0438487c10fb6)) (q (w 0x6ec54841018eb6 0x41613188a68207 0x42e007800b1585 0x21cc15082fb0545) (w 0x18c402941138652 0x14e0be80df0cce 0x23f206fc4e90d1d 0x1f9c354411d81d6))) (q (q (w 0x4f433c411f921a 0x7540fb849a8263 0x1a4420f87908287 0x55e53f878e82a3) (w 0x56e33f841f0e95 0x26a0afc2211659 0x4fc012409b851a 0x19e2448066804b)) (q (w 0x2ac2060cb030181 0x6ec57441618176 0x5be1678a9082cb 0x113a052c1730149) (w 0x6ec0b741959152 0x6760b982bc82df 0x32a0c3c1871251 0x4b44f640cb8c72)))) (q (q (q (w 0x6864688972833f 0xbc20d1c213040d 0x138c3d541ad8ac6 0x21fc31084c2835f) (w 0xc941918aa48363 0x6d61d687748367 0x7163eb84e30f99 0x1eba0e4c2690355)) (q (w 0x10743a741cb835e 0x2ec07741e38e96 0x1f5427387ce83cb 0x7be52686d483d3) (w 0x2afa0fac0910c19 0x10743ca41fb88ee 0x139c35941ff8f66 0x139c3cf42078d62))) (q (q (w 0x5b4355420b8f3a 0x142423a861e82db 0xf44248420d8996 0x40608087b0841f) (w 0x2c82108c1bb0c51 0x8d4590421789c6 0x49c178421989c6 0xb0441e41278626)) (q (w 0x8962758b208443 0xeba113c2c70421 0x10743d7422b8486 0x1d6a12ac7d70f22) (w 0x112c3d141e383c6 0x9860be846684b3 0x3bc136c0b9151d 0xc0213ac2a104df))))) (q (q (q (q (w 0x9e614f8277845a 0x9e2154c2010295 0x10436242ab9582 0x262417742b5804e) (w 0xcc408842b98892 0x112c2f442bd860a 0xaf41018110857f 0xc0c13481a88223)) (q (w 0x13d43854203860a 0x1b4a15ec96508e2 0x80a166c76b02fe 0x139c3b642038666) (w 0x8e403742d38ed6 0x45e0cc811685b3 0x84216ec4e70d1d 0x13ac1c042df83e6))) (q (q (w 0xbbe140849685d7 0xbc20cdc19b1629 0x17142db834b100e 0x7760ee8a0c85e3) (w 0xaa611981f30551 0xbce242848709f5 0x123a081c5130205 0x7ac24d409b8136)) (q (w 0x1cba0f5c9990956 0x4dc21e407f80fe 0xc2e3f385f305f7 0x1543448b1d0d99) (w 0x1eb40bf876c80ab 0xcd4147430f8daa 0xc562e389a8851f 0xc5e36581710d51)))) (q (q (q (w 0xc6659480d70fc1 0x295a18dc28f1625 0xb6c476431d896e 0x6b60d686088643) (w 0x2712199c24100a9 0x9400743358252 0x1cdc0bf86c0804b 0x40608086d88673)) (q (w 0x2d645608a2f0541 0x6ac01682328683 0x2b621a1c269053a 0x26c3604345805a) (w 0xdc566409b9616 0xd260ba81de806f 0x2c621b6c8570821 0x14ca1b7c1630fce))) (q (q (w 0x2d3a1bbc2c514fa 0x3ba1bdc2c514fa 0x22fa1bec007001a 0x22fa057c3f1015e) (w 0x25021cbc3f9014e 0x8744a643998a2a 0x3f405381628737 0x128c03040a781a6)) (q (w 0x1c7c3b140618fde 0x277404881aa81a7 0x9a405c83068357 0xe961a280ee873f) (w 0xa840eb8269034d 0x217447443a98546 0x10ea1d5cad50a12 0x12821d8c5e710fe)))))) (q (q (q (q (w 0x43b243b383b2 0xee616182a08003 0x215414a809f0821 0x8e4458409f8b56) (w 0x145c2f18532877b 0xf360f686d8877f 0x1bba1e7c23f0701 0x11021e9c05b135a)) (q (w 0x2c4fe43d58be6 0x96c17a43d7801e 0x1fe03e807e87bf 0x168a1f0c4771275) (w 0x3c00584d306ea 0xe6c4a68abd0022 0xf84244851711a2 0x20ca1ccc9410732))) (q (q (w 0xf86008800f0016 0x14bc26a81f30a2e 0xf8e17984fb0a6a 0xf8c25b82f307c1) (w 0xf8611c8af885e7 0x13e41df42f385e6 0xbce1cc83e305e6 0x181423783bd1625)) (q (w 0xc241e5834b0b8a 0xe6410d8a248733 0x151422183dd103a 0x249c15385e3076e) (w 0x234428a88f30a66 0x1eb21ccc3d91676 0xef63d583b789ce 0x47e08f836f0e99)))) (q (q (w 0xc62179c39905e5 0x1d9439b86891146 0x35c0bb884e8633 0x8d411d82aa86df) (w 0xe660e183230557 0xefe53b84550f0d 0xf6641881091689 0xf763b084c90f0d)) (q (w 0x9041f943e384a6 0xf761ee83e30f22 0x197c3c3817d0d91 0x112423643dd87ba) (w 0x1c6197807087c7 0x1e542248aab09e1 0xfc61418a9e87d3 0x1f9c1db13b9)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,105565397712943),(1,1425561),(2,1338782645162543749576811622776838),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,9335174031757284933784),(14,9335174000970690896024),(17,12483739734),(18,8412557569709195894923),(19,864774697848676383),(20,842259452384034912),(23,101167351849095),(24,127008760782983),(27,109413756493959),(28,100616992252039),(29,343046002946017638736012063498856568250518),(30,7674764379497606234247),(32,83569393803297),(33,828762946549137542),(34,623997043402050974995499638963),(35,26296202859679909463449626),(36,1121528812863299737),(37,9298194897145512566875),(40,6789212565475876470904),(41,477896845173195353846318374943),(42,10201727009),(44,704559),(45,12886425686),(47,139101979648157),(48,127248039242166956353658935),(49,1121530462466408600),(51,1103484724587069579),(52,914334090999971996),(53,851283145185796126),(54,100061598179351),(55,98967590600794),(56,851283145185796182),(57,9150404801458388541468),(58,8486186877131357364311),(59,74960116241692341310070841),(60,37782510941183411803652118),(62,1116992773347090489),(63,1116998272919207993),(65,1139547609419407541),(66,916150892673274566299057872951),(67,1080962878159519856),(69,8412544060560386654376),(74,138545579434077),(76,1103507265045233832),(77,12215058455),(78,1544764912113598486),(79,1042415336882693115867868577814),(80,125356406562984),(81,1139514622124294240),(82,2535548817783202240660741470543901),(83,708186330525489717430808944659),(85,17614339990117884059277381985326350368),(86,846779546498138285),(87,16617236416925606785221221818539524102),(90,106115153797167),(96,139104395731117),(98,68915893003518413156712602),(99,14564114486),(101,76472970675220451356410024),(102,12654876294568583880726),(103,75263602106724806187786394),(105,12618437685930139058198),(106,1134990677303369817),(110,27506309415035391927640086),(111,10200932376),(113,76473708522465401601589402),(114,1139544862251032757),(120,12215058583),(121,842273197621723275),(122,9187564043223361241256),(125,16643981425),(128,76171477058537498595442720),(129,1040455771220271273),(130,869297544702107822),(132,842259452384034902),(133,1026919682631073959),(134,72540161407885065270788126),(135,85771571437601),(136,76472970648196653763477643),(137,76471679376112044857458838),(139,534848131166699065170480726152),(141,8412557569709464420508),(142,828762948898070675),(143,10552375365456609140758),(145,12618689905101525147670),(146,100617059377302),(147,11585118260681968443421),(149,68915671624570731414888598),(151,1080990364205138054),(152,56523075042764573104979992),(153,85772108308513),(156,29319808829440772280672285),(157,1425515),(161,127008761110697),(163,16106913839),(165,1026919682631098536),(166,96218677321867),(167,1966127),(168,1080947480969617497),(169,225331686727915887475699163153),(170,810742502202146832),(171,10201415769),(172,1666466558409105458),(173,837753100084912186),(175,138554573168781),(176,6936818040514165268627),(178,1135044010798751913),(180,9298275989428407902297),(182,702614320642777113),(183,1121523313292009641),(193,12618117932005862924313),(195,4612122915974116999197),(199,37782289463144991374442527),(202,76171514195260712118804647),(205,4462635250374772020399927075176592),(206,3579078226246335963158),(207,29319808829438023770046493),(208,1085497267870924905),(209,11678343306),(210,1425494),(211,91819019944070),(212,94018043199622),(213,6604722601792438943887),(214,1589803657770450970),(215,15435964512),(216,126035128903319905672847442),(217,9150454359204419666040),(218,22951780374),(219,99515601338502),(226,136355549855864),(228,842273747645841542),(229,16108011616),(230,106390084321065885076029457),(238,15503646855),(239,26599578080260235488075790),(240,1035923583082487942),(241,136351924822074),(242,98416492470406),(243,98967590600810),(244,16913318012),(245,9187564043226314096814),(246,1139547611097038878),(247,12282290206),(250,9150373270768673931384),(253,9150666051476381884584),(255,138546787590233),(257,76471457997153916479946886),(259,15436316700),(260,102266125508746),(261,1884250),(262,37783396483988588098715698),(263,9297807593624872656977),(264,837770698043023529),(267,1035926881885814897),(268,8486371567602268176497),(271,1139544862251253964),(272,869295345544462493),(274,1035926881885814831),(275,869296994946244777),(277,15436619951),(298,136355548889177),(299,37783211917454912755327005),(300,1116958684795871261),(304,12987016787981636984849),(309,1085492866602918033),(310,6936818041062511763590),(311,6936818041062578905222),(314,465521978842596043001192185990),(315,846779546229661863),(316,6936818046012461826223),(324,29319808829428677719883805),(327,1121502422235349149),(340,68915671633582329186009230),(341,68915893008025861477556399),(345,11806208973589042167833),(346,105563317608481),(348,37783211944481459865616416),(350,36574175444400737622622240),(351,29319808829440770737152022),(358,1035933474257379361),(361,15436611648),(364,1085466477988216922),(366,10201391128),(367,102266863739049),(369,1139547609419391129),(370,74960522106096258303393944),(373,1425511),(375,139102986346675),(376,1059731987518848873676346228762),(377,1139547611097399488),(381,12765561280206010277919),(389,27808651527885493341773846),(391,12885770273),(394,1950127362490720288),(395,85767947296801),(396,475423986966447242110038179871),(397,75262753488934623635546208),(398,1121528812863414441),(399,170978420654112),(400,136903694753961),(409,106114617376801),(410,10551947467966604615705),(412,100059920646177),(416,68915671624570731549229206),(417,56524034381555443589898378),(418,824254950485975175),(419,16107003994),(420,26599578080259685329543182),(431,32040223946946570214768650),(432,14794739153262386675778),(435,16711983256),(437,16980418716),(438,1292580927314640918),(439,292764214899236889),(441,1468229558448218118),(442,136904701657289),(443,1121515066753458342),(445,9187564043223428407462),(446,10201784459),(448,1425454),(452,824254950418882710),(455,9150666051479267508390),(456,125359158403281),(459,16617236399593237087901235419493253126),(460,7121285486749557366959),(461,1121528813870252205),(463,842273747041968275),(466,6752296554381175873682),(468,6899911046515867697290),(469,37783396384898398025883670),(470,188022327369750),(471,1966310),(472,1544785255830536266),(473,1040455772025577647),(474,1080992019110232231),(475,843872),(476,824258249557745814),(478,1884256),(479,37783211894927568165666845),(482,1044962122311000233),(486,1139543208419590174),(487,16174620718),(489,76473745560071485338746966),(490,1292583126337929242),(491,8412526041763293757582),(492,56826413419408992062455894),(493,125358554357905),(494,704545),(495,1414228693244788762),(496,16175120557),(497,12987070831177367224352),(499,1116946039942357079),(500,623958353384953227331720642592),(501,95669055742099),(504,136904768463029),(505,127005338452103),(537,37783396371375504717447200),(558,1139536064882999453),(563,12987016787981636993041),(565,12953444382),(571,227),(573,9187577558973266985127),(576,79167991570447),(582,2398328948755641090062),(595,1116992771535577142),(598,138544975421470),(599,9335169525958634274988),(605,1080992019110232232),(606,1117024664621220008),(621,1139544862250991788),(623,1135039063399170220),(630,1103484725190959258),(632,36574286124867380446691360),(633,1121528813870317752),(635,29319845736440270149992480),(641,16174817326),(645,1693419986251063352),(646,925782),(649,1040455771153162409),(654,1117027413601517748),(656,138554908508340),(658,95667175546895),(662,76473745654662473696542925),(678,819754099772031030),(679,14351864145614343323654),(680,102815948431456),(684,15089887040847405711394),(688,3514655),(690,571996609764109550677930729494),(701,3449113),(702,3514649),(703,3547417),(705,16107405340),(707,309514329630138465305336471574),(708,3547421),(709,3383583),(713,188570606698528),(714,3547423),(718,102816082608267),(719,837765749099544711),(725,3449143),(727,3547447),(728,16643981415),(730,3416379),(732,13872496542762679066649),(739,3547457),(740,3187015),(743,14647165200672710262850),(746,15052993570294320398402),(747,12987052816778924843040),(750,12618009843415447429145),(753,139104060121269),(756,29319845736440270485192726),(757,3514711),(759,1139543211641249949),(760,3383643),(762,15435825199),(763,3514715),(770,3514721),(771,1080944184179867760),(774,1116972981198831736),(778,3394610785512998879258),(784,3416435),(791,11437508292489815449622),(792,106115020071065),(796,1026919683100868776),(797,86441553801713006451875865),(800,11806208973589243494429),(801,102816753819802),(804,3383667),(809,95669055742107),(845,842270998531358858),(846,27506309415020548453507086),(862,4464634531228745654297),(878,783706608773414958),(880,819735405792378934),(882,837768498281513018),(884,864771402066083904),(887,98967590600790),(891,80273610948704),(893,3383607),(903,1135006073687965820),(904,131953610571830),(905,103916131229862),(911,1540281106246066198),(913,27808651550416138681237526),(914,1540281106246066246),(915,1966254),(916,10551929440923711381518),(1006,16108011694),(1008,1445673074652561430),(1011,10551947470165694996502),(1012,86447346525242053827764246),(1013,238048629948448),(1015,3449209),(1016,810743601982406702),(1017,837722313356206107),(1018,1544752266454679566),(1019,10551929453568162258958),(1022,837765749099577482),(1024,8855473062466563088465),(1025,1080943081916342302),(1029,828762948495417479),(1030,1080949679992873053),(1032,86441553801713007995387935),(1033,96719821358681035907727392),(1038,12886081569),(1039,11437526296992653131814),(1040,10551974489564368805902),(1041,4611978784841578840090),(1042,1044962122311065775),(1043,559606930624056423382736355374),(1044,2398346963154150539278),(1047,1139513522008596634),(1048,80273610948694),(1049,126453636219014),(1064,2810167),(1065,16980418780),(1066,3449175),(1068,26599578080260235488083990),(1069,3383639),(1070,3088727),(1073,1116998272918667321),(1074,1040432131183337622),(1075,136351656386614),(1078,8523422688884410474671),(1079,14315123807345938333762),(1081,16980418748),(1082,846779546028261515),(1083,56826413437437686706446470),(1084,106115422896301),(1085,103366643826827),(1088,1139547609687883957),(1090,9298280537558256320614),(1092,1135013217291862062),(1094,1966110),(1095,1040432130981970062),(1096,103366643761299),(1097,126450683011155),(1098,842269348726947979),(1099,6457108103609828458526),(1102,2398328948755641057294),(1103,6913024096),(1105,85768349671451),(1106,1135043453593067613),(1108,16711983288),(1111,16926990841650492131713038),(1112,1425504),(1113,16912711773),(1115,1711436585998450748),(1118,37783211921949166198521888),(1122,138555109056542),(1124,226503757889568),(1125,1396148323836420118),(1127,72846340947973834312122568),(1128,132506453704913),(1131,849303339624973870246088081440),(1135,1139544860908855483),(1137,132506655146185),(1141,13872514559909296537625),(1145,136905573990569),(1146,6715398548333900587023),(1147,1292586425544015904),(1149,10551929440923711389721),(1151,27808651491856696322809878),(1155,1855549571292463129),(1156,134702725243050),(1157,29319698112917294823981078),(1161,96218677321870),(1162,29319845736440270149648410),(1163,16926990841650492131721238),(1164,26599578134303431016497166),(1165,26599578080272879938953242),(1166,1085494518957400233),(1168,100616656593031),(1169,869297544769020057),(1170,1139516820946133145),(1173,10588976081698453446681),(1176,8486331036855090659496),(1177,10551929453568162258970),(1179,203421664428114),(1180,36573400654127492019470361),(1183,127008761045127),(1184,1121530463808970968),(1185,10201538649),(1188,11437373169657520209951),(1189,127008761110663),(1190,1121528814205984976),(1191,101167352135815),(1193,1121523315305357481),(1194,1292583676697788442),(1195,299608089085196348098613600281),(1196,1139544860908806301),(1198,203426093613138),(1199,36573216146123571549315086),(1201,1666395640714379335),(1203,931024605758134528723592339478),(1205,1288114707726852118),(1207,12765709898993713274909),(1208,846779546028187787),(1214,15571148998),(1218,138554908549300),(1221,37783211944482009621430304),(1223,29319845686869884500394006),(1224,68915671624569631903293579),(1225,127558852468871),(1229,837770147146154130),(1232,1121521666105114777),(1235,11806479192865622130720),(1237,1139547610493149365),(1238,1139547609687875765),(1241,846779546498138282),(1242,842273746773524627),(1243,842273747780214938),(1245,37782510941183410327478304),(1246,12765583798204147130397),(1247,846779544618852499),(1248,5050916748228279694518374927654944),(1251,1121530462130856089),(1253,563003285641371677),(1255,134702725243034),(1256,3615971714397513334806),(1258,29319845736440270485192730),(1262,96218677297287),(1265,102816485294234),(1266,12214657078),(1267,1860036679789371414),(1268,1589820702147141654),(1269,16107618358),(1272,15503769766),(1274,1589820702147141702),(1275,134702389682322),(1277,1040432681274695830),(1282,15369437304),(1283,4807475826508591366795195292188810),(1284,1121528813870399654),(1289,12617969311018801094687),(1290,1121502422637977753),(1291,12987070831177165439005),(1292,26296202859679909463449614),(1294,8412584591307698462866),(1295,36573585126074031523758106),(1296,842269349062525062),(1297,98967590600734),(1298,864790096045736000),(1299,58035339234529919429312576),(1300,824256600088977543),(1301,102816283992218),(1303,102816753819818),(1305,9334894774494990540970),(1306,102815948423322),(1307,102816082665626),(1309,6715317457704702402614),(1312,869297544769216672),(1313,68915893003515662766858383),(1316,132503232176158),(1323,1121523865061089449),(1324,6899915549015916511403),(1327,1425438),(1328,1884190),(1332,1121523315976298665),(1335,1121502422369714342),(1336,9150404799260976144438),(1340,16644243545),(1341,7121276478999942758446),(1343,83569997979735),(1344,837770698043064486),(1349,1121502422503882782),(1350,127555698098265),(1355,9335156008563756302517),(1357,14564303000),(1361,7121271967153038532638),(1362,1116991675178483832),(1363,188022931521558),(1364,1117024664486740134),(1365,138546586230870),(1367,85772310077578),(1372,138555109974133),(1373,9298276004824792498293),(1374,124806650757288),(1375,74962256293718160435437736),(1376,8412557571359201657000),(1378,12617982822367774367769),(1383,68915671629080378624761991),(1387,846779546699481258),(1389,842270998598623371),(1390,1117024664487215270),(1391,1040432681274720431),(1392,69823878640316744065187990),(1395,1135044010865787060),(1397,1121521114201645228),(1398,1139513522210095258),(1399,810742502202212376),(1400,846779546028318867),(1402,828762948898177171),(1403,1884207),(1404,1884334),(1406,15436562490),(1409,139104932995265),(1411,1884246),(1412,1139544861982597307),(1413,100065758928919),(1414,126454038126616),(1417,98967590600800),(1419,85768014356507),(1421,102264782405655),(1424,1035926881885814886),(1426,11437373169657520111647),(1431,1966176),(1432,1103484725325373614),(1433,10588994098295986184221),(1435,19647110815760756311769105),(1442,846779546430816403),(1445,788210208736329814),(1447,1121530463808970936),(1448,132503232176214),(1449,1044962122311000235),(1452,68915671624575129729958038),(1460,1825580289944514897476308764278790),(1463,16644882552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2067716 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a1fbc51709b5 0xcb4448822d09f2 0x81418043f996a2 0x76c40f883104b6) (w 0x27745a541db838e 0x13e424e44018466 0x1004102883106f2 0x2d4419683f903b6)) (q (w 0x146c0d0852683b7 0x2d4419685470a0e 0x76c2e187ef0f16 0xabc1a785bf0df6) (w 0x8c286879107ba 0x1d820d0cb070e66 0x14343c881a10486 0xe341ff84348343))) (q (q (w 0x145c298894105ae 0x8e424c83d30dde 0x2c0c5838a690956 0x14343c881a10f26) (w 0x1d841b786c88343 0xb5c34281c705aa 0x12ac24d853116a2 0xa145a841db8f26)) (q (w 0xa1c140827685af 0x76c16b84f3130a 0x126c0d087330046 0x14343c887930956) (w 0x1c44b883d883b7 0x1c41df86a680e3 0x1d8443183f300e3 0xf745a8823f0486)))) (q (q (q (w 0x148c011850d0f22 0xde403842778f2a 0x1fbc29384a3093a 0x1d84431834f0b86) (w 0x2d4411f8243045a 0x14343c883dd0046 0x76c55582770a46 0x11dc58381a10f2a)) (q (w 0x2d3c4c284f28047 0x8e01181a480e3 0xc020d0ca59145d 0x1d8a0edc3030ca6) (w 0x27a423842779026 0x90400142d7883e 0x5fc33686910ede 0xdbe3d7817d02f2))) (q (q (w 0x181a1c6c1d9075d 0x21a09fc13d027e 0xa0e14181f30436 0xeba1dfc38d0b39) (w 0x24c15443d393f6 0x9a430382630f7e 0xefe1c683d3077e 0xeba018c031111d)) (q (w 0x21a1dfc3bf10ca 0x2aa41d743d383e6 0xf4c0dd83bf0536 0xb1416780868537) (w 0xa0c180429b8536 0xefc14c829b0402 0xd1403286068507 0xd3214dc3bf0466))))) (q (q (q (q (w 0xc8c3b781710fc2 0xc243df821b07ae 0x19435a81210dae 0x73c0eb8607027e) (w 0xe7c06883070536 0x5ec4144171877e 0x2874336876f0dae 0x8cc1a1807b0112)) (q (w 0xc240b88263053a 0xefc1cf80d10f7e 0x8cc03283428113 0xc041828065853a) (w 0xeba044c3bf0112 0x1efc14f8ac10286 0x22414184770402 0xf944954089871a))) (q (q (w 0xa0e18b876282e3 0xa6e39283e50761 0x1c94207806d0d95 0x1d6c157874680db) (w 0xd0e09486b2862f 0x9de3a6828304ed 0xcd2013c0270ec9 0xb041cc42839666)) (q (w 0xe6642888ca866b 0x2e44df43b1881e 0xd941ca8044877f 0x1161318ae70976) (w 0xe5611f82390c71 0x8fc1d743d384c6 0xd1423b80a10286 0xa6445481c904c6)))) (q (q (q (w 0x1b340bb802687b3 0x1eaa013c2b50d12 0xf6457c42b5913e 0x1e1c4e8879687b3) (w 0xa744f883d887e7 0x1d821ecc1c9006a 0xf4c57c40d381a6 0x11dc50482991152)) (q (w 0xad41f943d3853a 0x5460a887ae856b 0x1121f9c3d30e4d 0x2b9c048888f03ee) (w 0x8141e9829904c6 0x12b436643f987b2 0x22a450e83f28803 0x102613482630532))) (q (q (w 0x21d420ac00301dd 0x9a414e83d9000e 0x4440a68726853b 0xa7417b82f91152) (w 0x44614c83d907a6 0x44608883f907e5 0x223c11982970089 0x1c9c1028091029a)) (q (w 0xa5c45483d6808b 0x24411f82330472 0x78214cc263040a 0xe6a038c2a300e2) (w 0x2bdc255849f0782 0x98c31c8071052e 0x1c61c080070222 0x78616784b715cd)))))) (q (q (q (q (q (w 0xa64001836700e2 0xa8a022c263008a 0x18e416781e10076 0xd9a01dc11104c6) (w 0x22c2038c8a905a2 0xa661c081e1816a 0x1024257429d846a 0x18e4163824f0226)) (q (w 0xa74131832910e6 0x51e05a81468227 0x120c55f84e30f6d 0xe04155823b0112) (w 0x2d43f842ab828e 0xaac12782431626 0x1e1a155c29d04c6 0x1e5c45988a31272))) (q (q (w 0x2d434486cd0f62 0xc1c083270226 0x8340f342f98486 0x2af40288abf0f6e) (w 0x8ec12d86390e1e 0xe02028c2630112 0xc2417c8051028e 0x146089829d0556)) (q (w 0x192428084750f75 0x10ac3db85290c5a 0x2aec57784850936 0x18e455e8b13154a) (w 0xa9c14b82c9058e 0xa74131825b00a2 0x281401d40518226 0x44c02885230596)))) (q (q (q (w 0x73c045403b853a 0x4140454051866a 0xb2c2918a0500a2 0x6ec0f88ae6820b) (w 0xec5378879020a 0x2d436e41058596 0x44e43d81610dee 0x253c02881050652)) (q (w 0x29bc50288790542 0x41601d85230596 0x253c15088790225 0x2d42fa41138076) (w 0xc8c04581d50702 0xa7c43c80510226 0x7340aa40518076 0x9043cd81730f7e))) (q (q (w 0x191430286d10486 0xc9c3578455116e 0x6f443c81c30612 0x12242438b090f8e) (w 0x9e43e180b50e42 0x1443d480b50e42 0x1efa028c1050076 0x20943db824309c6)) (q (w 0x12143d480b514f6 0x2d602884830382 0x8d40a583510601 0x784082c2c70582) (w 0xe04028803b016a 0xec02880b5020a 0xa0456f822a8077 0x151c28e85470bc6))))) (q (q (q (q (w 0xdac1a8808a80a3 0xcec19e83370476 0xe3c097405180a2 0x3c55e8243034e) (w 0x392007c00b0022 0xb0414f82430502 0xa2c2a18a06816b 0xa840cb80b90166)) (q (w 0x2ce0218265023a 0x3c05a82430719 0x87402884870476 0x18ec3d1400f80a2) (w 0x58c36c40518db2 0x8ec11a8aa4816b 0x23dc02840e58442 0x644349879314f2))) (q (q (w 0x1e8c22480e502d6 0x3c3ed803b0eb6 0x67c27e898a80a3 0x1a4a072c3130892) (w 0xa840a482c901f2 0xc2c2fc80d10b12 0x1e4a07cc12d137a 0x40412d80f907ca)) (q (w 0x1f6c18984490db2 0x3e601d875b0d6e 0x3e450b80e50359 0x1adc09687db0626) (w 0x19ba072c03b0eb6 0x3940c280f98482 0x3c3d180510d6e 0x396120810e80a3)))) (q (q (q (w 0x5ac11d82210431 0x140c55e8087157e 0x8ec0728221046a 0x85a072c38102d6) (w 0x140c55e8087157e 0xe0411d8221046a 0x4dc47d86ee8203 0x11b430485951446)) (q (w 0x85a082caef0856 0x121412187bf104a 0x112408282c90116 0x89c372870f157a) (w 0xe841f7835e820b 0xc2c0ce84e70706 0x3443c6898f11fe 0x29412d82a115be))) (q (q (w 0x1dd437686a7009e 0xb0441886c90f12 0x13e58b8a1f162e 0x13c0ff89d50f29) (w 0x18c4405811d162e 0x13e160800f00a2 0x18242ca863b0db5 0x1a540b4879508da)) (q (w 0x44e4fd822a814b 0x165416087e701a2 0x1b24096c46d0c12 0x4be02780511286) (w 0x107409682430219 0x41402780a5025e 0xe04007805101ca 0x3643ca404f8076))))))) (q (q (q (q (q (q (w 0x222409b820f1216 0x64c34a81690db6 0x112445981010c62 0x1440728105009e) (w 0x13e01d8381001e 0x18c433f81830e95 0x11b42ff885b020a 0x394027875d0892)) (q (w 0xec1c0800f00a2 0x25bc1f2874a80a3 0x17fc2f880510d42 0x13c3ae844908da) (w 0xec1c0800f01ca 0x78c01d804f0d86 0xe0411a803b009e 0x1e143948686801f))) (q (q (w 0x2b7c1de404f8d96 0x8ec58982c104fa 0x1f9c3cb4051846a 0xbd40fe83a4814b) (w 0x1aac3188797026e 0x2942c685b5024e 0x3442a386cd0f66 0x27ec57a825b0502)) (q (w 0x5ac0e581d915be 0xb04028824306aa 0x1d3c11a823b1626 0xddc0fd40518076) (w 0x41c0d780e583b2 0x1ebc11a823b1626 0x57c1dd815c8203 0x2cc06480b909be)))) (q (q (q (w 0x2ce1be819701de 0x27744a781fd07bd 0x40405940c983ae 0x4dc064805106a6) (w 0x2942c685b50f2e 0xb040b586cd01a2 0x1d3c11a823b1626 0x14612082430076)) (q (w 0xd543d7886d035d 0xb043d482230a06 0x29611a823b1626 0x1444fd82430395) (w 0x8ec58982c1014a 0xb040894051846a 0x1e7427187a0814b 0x90c0288223001e))) (q (q (w 0x18c44b786a08167 0xb5c2ff867f0be2 0x1d2c1f283d1039a 0x1d743a686590d86) (w 0x112418540c98eb2 0x1b5c3c8810187ca 0x32427188890f42 0x34402882230076)) (q (w 0x5ac05282410486 0x145c08380128193 0x161c3ce41058106 0x1d543e788010da6) (w 0x90405981050192 0x14401d83530486 0x5ac05280d10582 0x6ec08380e48193))))) (q (q (q (q (w 0x3960648243014a 0x3bc1be802f0ff9 0x2940728af50076 0xbe16080c903b2) (w 0xa1c436847b0165 0xbc28183550e26 0xbe11181c30582 0x8d416580710115)) (q (w 0x89c03740a5805e 0x8d4111803b001e 0x292007c02f00a2 0x3e14c800f0476) (w 0xefa017c1110545 0x28ca01dc39f042a 0xbc14f4051837e 0x2960e982cf005f))) (q (q (w 0x472059cb0305e5 0x6fc0d040c98586 0x19617e806481cb 0x1032057c35b015d) (w 0x1074278410591ae 0x43628388de820f 0x32e19488730195 0x446099816d0d11)) (q (w 0xf12089c2ef0c71 0xdbc36b411d83ee 0x4b60018054824f 0xe6a097c3170e59) (w 0x8d409641478796 0xabc4d3412d848e 0x57648386948293 0x1dba0afc1ab0465)))) (q (q (q (w 0x202c021416189c2 0x1b4a021c2c30192 0x233a064c73d01ce 0x8a0b4c3ff0722) (w 0x1af202dc05b001e 0xb74346416d87ca 0x1d6427087568307 0x64e4aa81628323)) (q (w 0x68634382ad0ec5 0x15ca0d3c1d5005d 0xfc06183730b92 0x3f407f83f504e2) (w 0x257c2c780b10af6 0x3fa01fc42502ce 0xfc2c7801b0af6 0x109406b88af02ce))) (q (q (w 0xe24095401b8562 0x2c616a8a40807f 0x216c37d862f0819 0x1cdc02386cc8257) (w 0x6b61c383968357 0x1ba400781dd05a5 0x139c3dd41af801e 0x11dc4a58af68397)) (q (w 0x98c17341cd8702 0x7564a583ae83a7 0x214c08941e188ee 0xd8c1c9803c83f7) (w 0x1074205403d800e 0x6342248106841b 0x1ea43e387c31572 0x2072083c6670f36)))))) (q (q (q (q (q (w 0x252c1f0420f801e 0x2941528ac108ee 0x75c01c421580e2 0x68c1804039842a) (w 0xaa45158aaf065e 0xf6401782c50016 0x1c01c802d0066 0xb60f08071014a)) (q (w 0x17a422480e30f8d 0x82c583823f072a 0x19417b82b5075e 0x29e44a7825b04c6) (w 0x279c2df403981a2 0xa9c1a7820b160e 0xe653c80d10072 0x4941d481d30549))) (q (q (w 0x75c003800f0072 0x1bbc43981068073 0x248401f82f7054e 0x3b40218a291016) (w 0x77410080070072 0xb40e681d713ba 0x83c0038009035e 0x1a4c56286d88013)) (q (w 0x1b62016c7930f46 0x12f201cc69302ee 0x264c1d7403d807a 0x73411e8245007a) (w 0x1a201ec009011a 0xcc40d1839d00be 0xf6c12583c9032a 0x11ea02fc08d000e)))) (q (q (q (w 0x17c13581950a2a 0x24c401b8acf04c6 0xf40528009005e 0x2412587dc806f) (w 0x29401b82c50016 0x892005c1dd007a 0x70c24181c11296 0xf405283810016)) (q (w 0xbc57581d48017 0x2c0eb8237048a 0x167c004c009007a 0x372003c00703ae) (w 0x1c0e6400b8826 0x126c0fc838e806f 0x42c55e8a08807b 0x19603a87aa80bf))) (q (q (w 0x1f4c12184e10fad 0xc1423b8b5280d3 0x1d613d886480e3 0x209a046c1d91369) (w 0x1c52052c52309c2 0x292071c00f045e 0x11dc3b6848b051a 0x107442c40ed801e)) (q (w 0x1b143b2881d026e 0x41e12287610ec6 0x3440768771071e 0x38c3fe800d1336) (w 0xdc40ec87470206 0x3c38a84770766 0x8040a18ac0801b 0x1c5423b8769001a))))) (q (q (q (q (w 0x1c4c136400d801e 0x3c1028a27036e 0x1dc4083803c81c7 0x144c071874701a2) (w 0x344328adf006a 0x76423b83b306e2 0x36076800f0e2a 0x1c540068091111d)) (q (w 0x10941a44035801e 0x3ac3b086810d8a 0x196c5128035036e 0x1dc41c782450472) (w 0x4740ec83b306e2 0x223c03d84770062 0x2940078715001a 0x11dc3b6848b051a))) (q (q (w 0xe540b0400d801e 0x344fd886504f6 0x3c3b687150ed2 0x1a44270868e801b) (w 0xd60ec802e8063 0xefa01ec0df0cf5 0x10434440a58656 0x91c1478aee8083)) (q (w 0xca426d40df849a 0xeba076c24301c7 0x145c23b822d071e 0x8ec06580ed1212) (w 0x80402840cb8486 0x32e00780cb01db 0x30606580c10e4d 0x27da071cb0301c5)))) (q (q (q (w 0x145c4d981db07d6 0x32c194800f01c6 0x32c3ee40e38182 0xd5407282e4820f) (w 0x32c194800f01cb 0x13ac39e411d81c6 0x19a406582ea824b 0x77a083c10704a6)) (q (w 0x1f3400dc0810036 0x65c0a284eb0da6 0xe040b58107012e 0x8c0718a79023a) (w 0x43204bc0cb001e 0x25c58641078886 0xe0204bc0cb0702 0x25c00780cb024a))) (q (q (w 0x93c08981da812f 0x119c23687410886 0x23d40b3858b0bfe 0x21cc32b81890d82) (w 0x29c406080cb0652 0x38c007867d0046 0x12bc14084da821b 0x94c388411383b6)) (q (w 0x1cdc00780cb021a 0x436007809b001e 0x38c089c3290225 0x47612980c10196) (w 0x1b2c0b681070bd1 0x41e33a83cd0d9a 0x1982092c4810d39 0x1e8a00dc1250036)))))))) (q (q (q (q (q (q (q (w 0x6e00d866f02a6 0x192c38f80810fe9 0x514083801b0d0e 0x32c01181970702) (w 0x25c245800f0182 0x29e408e816b021a 0x36c01e401b81c6 0x3c06580230036)) (q (w 0x10943d1401b821a 0x103c20883e50d0e 0x38c0608112812f 0x2a9a00dc0cb0036) (w 0x392060c68901b6 0xca400780e30036 0x6e06580030196 0x32e007847703d5))) (q (q (w 0x1ec204cc4890131 0x1dc2071c6b702e6 0x1a42df80e5869a 0x21943a189330b16) (w 0x2e409085b10f9a 0x1e4c36c80e3017a 0x1a609e88910612 0xc0418481b301c9)) (q (w 0x16ac2df829504b6 0x2d205ec58f0b16 0x16fc2c583070242 0x86c552834d04fa) (w 0x3960d987710612 0xbfa083c88f16dd 0x24c306806904d2 0x24607281070122)))) (q (q (q (w 0x2d2072c0e50609 0x2443a181c7017a 0x8ca048c0e50242 0x1a404889dd03ea) (w 0xc24448409181ca 0x1dc40bd807b1052 0x18343e180691486 0x19bc36c814d0126)) (q (w 0x712049c913011e 0x39c3c940b5847e 0x27ec072c743017b 0x7cc04980d1016a) (w 0x86c55240938db2 0x24c034889113c6 0x3441a080e480d3 0x2a9419580e30122))) (q (q (w 0x2d604987c30436 0x24604980bd0121 0xe40ba80f90ee1 0xcc01581150d26) (w 0x5ac07189710c1a 0x9ec13f87430122 0x24c3e18aa51582 0x1a405a830102be)) (q (w 0x24408387428057 0x8dc3b8866f02f6 0x57c118802b046a 0x1b6403480b50602) (w 0xce02086808057 0x37c0bc8a8b1545 0x4cc02a812d049a 0x14c511403982d6))))) (q (q (q (q (w 0xa1404c829e80d3 0x126a048c1bf0376 0x24e31c8abd090a 0xc0a05ac2590f61) (w 0x2f60df820905de 0x152c2a484d3152d 0xf9c3cb40df8386 0x10744fa85d681c7)) (q (w 0xd1c3cf40e58896 0x41e270874081f3 0x43612082530e4d 0x5c447d41138cae) (w 0x3b6076854c822b 0x1cba08ec01b0e89 0x1cdc0c581890226 0x5cc39b41138cfa))) (q (q (w 0x1532092c69f0d82 0x1cbc31882350476 0x44c09280030672 0x2d605a86b68227) (w 0x1eea092c33f1101 0x288a0a2c38109d2 0x90c01e41538476 0x4cc366403d8062)) (q (w 0x57e1fe83ec8267 0x232a0b0c5090d79 0x59e39b874f01b6 0x19241a582ed0a09) (w 0x18242ff84c50b8e 0x175c48a80ab09ee 0x320b8c41d07ca 0x110c08240018002)))) (q (q (q (w 0x16bc0b3400d8bd2 0x2504142805e820b 0x59e11f823909e6 0x17ac302846d0181) (w 0x5ce45287b08183 0x5420bac41f1161 0x24fa0bdc15709c2 0x13843dd418988ee)) (q (w 0x65627585028317 0x1efa0cbc1cb1641 0x22a403b418b8316 0x20940cb4077854e) (w 0x288c0e38b24832f 0x1edc37d849b0dde 0x6341a781cb0b7e 0x289424282450cce))) (q (q (w 0x1ea40e081c3037a 0x289414680770906 0x1de0e081c3037a 0x120c03b81970e75) (w 0x70c0e081bd090a 0x62c121818b028a 0x21742954077828a 0x4dc1ea4145881a)) (q (w 0x7fc3ed418b8fce 0x65e3f48770831b 0x19843b181a1166d 0x62c39641a18e6a) (w 0xaec2c941a38e6a 0x1c0404a80aa835f 0x6ce09d879f0efa 0x2682008c0770021)))))) (q (q (q (q (q (w 0x1dc22e41bd80ee 0x70e03b86388383 0x2b3a0e2c07711a1 0x1dc57041cb80ee) (w 0x74e03b8b58839b 0x52a08dc0770235 0x1dc045414b80ee 0x31603b80c48117)) (q (w 0xf5a012c0770049 0x1dc05041d580ee 0x75e03b89908143 0xfa085c0770215) (w 0x1dc0b4403f80ee 0x17e03b805e82d3 0x2cba03bc07702cd 0x6b407f41678486))) (q (q (w 0xb5a0d6c3a701fa 0x76e33a86c90136 0x54e11a863102a5 0x77622189ad0801) (w 0x6fc16281cb005d 0x77e12180ca8397 0x25620f0c2430275 0x1e0c352862112ba)) (q (w 0x112422585e70e92 0x5fc1d6818b0886 0x1de43ba80e70e46 0x7843af86c70eee) (w 0xd6c1ae835906ae 0xd3c3af41e18efa 0x102c2f685c70486 0x7ae1ad8357083a)))) (q (q (q (w 0x7d63bd84e70ef9 0x7e63bf84e50e2d 0x7fe1ad83570419 0x7843bf84e10ef9) (w 0x82609d877c83c3 0xb444fd84f303f1 0x104c20f87810d06 0x6d420581ff01a2)) (q (w 0x1cc41ad83570eea 0x88c10441b583c2 0x188449b8ade83f3 0x6d40f585e7054e) (w 0x1dfc25587810eea 0xd7423b882509c2 0x1d7c363817f06b6 0x7e438b8779001e))) (q (q (w 0x6d60f0873103ea 0x1df20f0c07b1139 0x6c3b241b5836a 0x107c06941eb8f66) (w 0x1f9c2c788550ec2 0xcac5a241f58ec6 0x6060c0864083f3 0x28dc51081f90385)) (q (w 0x1e320e1c303060a 0x107c238406580ca 0x295c0f8802e83ff 0xab43f541f1859e) (w 0x22604487268413 0x173a0bfc17f031d 0x6d41b0418f836a 0x83e0da886e841b))))) (q (q (q (q (w 0x153a10ac1b50ba9 0x6d40554217836a 0x8660da8b688157 0xe5a002c1b50009) (w 0x6d40b8421d836a 0x6b60da81ac82e3 0x16a0dac2e900b5 0x3c00041098212)) (q (w 0x4ce08881328003 0xc62049c10b0125 0xdb449941118222 0x39c4f5422181ce) (w 0x13840ab4223911a 0x97c10b820e82af 0xdea112c2910a16 0xabc4b3422783b2))) (q (q (w 0x29c00b82188457 0x872053c05701fe 0x11c41c38017088e 0x181407f80fd08da) (w 0x245c02b85ad0afa 0x35c0bc88af0522 0x5c09a81ac8433 0x58c410846d08e2)) (q (w 0x15f42b0860501fe 0x245200bc0d702f2 0x83409a844709fa 0x30c2b98575042e) (w 0xe2c00c80a907f6 0x9cc0bc80ff01fa 0x111c1c282248033 0x11b42388135003e)))) (q (q (q (w 0x162c30481631042 0xa4c00c85790afe 0x18d42d685b90a56 0x5e406b8219002e) (w 0xccc01340178856 0x660bc8a5f01ee 0x924318824f00d1 0x5f436b401f80aa)) (q (w 0x8ec0aa40698cda 0x1540be8631046a 0x7c03484e50702 0x1a4272838102a6) (w 0x19aa00fc055003e 0x90c09d86b3030a 0x13843354069803e 0x160a054c0690cda))) (q (q (w 0x7c03480a9030a 0x9fc08c401f903a 0x2a61098a3480d3 0x123203ac07513f5) (w 0x284153888f00f6 0x30e0ec82df1502 0x35e19f81c101bd 0x3de0b782cf034d)) (q (w 0x3f611b82351039 0x3f4087805302a5 0x282029c23b0482 0xc3a07ec23303e6) (w 0x1aca00fc01f021a 0x107409487d3142a 0x6c04a85e90326 0x3c39f80e7003e))))))) (q (q (q (q (q (q (w 0x1e3c3cf83e50daa 0xa9c49286b281ff 0xc2c02380950896 0x3fc3ab825d026e) (w 0x39c00f879f07ca 0x1b54007873f0f1e 0xdfc01080ae81ff 0x39c1d88a1308e2)) (q (w 0x17ac0238a1900ae 0x9744a485ad0c0a 0x34403a809a8043 0x1a142708a7e808f) (w 0x104c0598a7880af 0x1a2406a805702a2 0x17dc06882f080af 0x4dc17d83110616))) (q (q (w 0x11602281c8815f 0x48421e87eb0bf1 0xa9c1628aef1456 0xcc343853311e6) (w 0xdc022800f0d02 0xb1413a8b3081ab 0x4c4515410d850e 0xba087caef004a)) (q (w 0xc7452b82cf076a 0x14841b2810f01ee 0x141c12b8673021a 0x2bc0ad804501aa) (w 0x3c01b80330d02 0x112429b8a790826 0x1a141f280570d12 0x29fa06ac6750d0e)))) (q (q (q (w 0x2bbc17082350276 0x104c29988f30c86 0x2bba087c68514f2 0x48408784ed0152) (w 0x4a4339830b02b6 0x112434283e50326 0x35404d80570d12 0x22f2054c6750d0e)) (q (w 0x66c5468309054e 0x6e453c8251096e 0xda4283868102f6 0x13b42908405080e) (w 0x4840948673021e 0xc2c0ad85370326 0xf9402b84490136 0x1a2433a86870d0a))) (q (q (w 0x1f7206ac0a901aa 0x3540b2824f0476 0x15c29b8a790152 0x15c01c803280af) (w 0x33a02bc68914f2 0x43429940a98c86 0x8c16281cb04c6 0x21dc01a40cf80b6)) (q (w 0x80a01ac05b0046 0x16c0118109004a 0x1541208174804b 0xc840968b1281ab) (w 0xe0401a8b06821b 0xdc02d80590662 0x23458340358046 0x8c56d8141155e))))) (q (q (q (q (w 0x69402d86ef1456 0xd40228a2b0212 0x33c0f886ef006e 0x104c20f802300b6) (w 0xef202cc05714f2 0x104c1bb817503b2 0x2363c3805714f2 0xadc4d3818108b5)) (q (w 0x63c15985590bf6 0x162c1d185bf042a 0x3640c587e70616 0x162c18688c8819f) (w 0x1d9401387e7019e 0x1b3406c87a70dea 0xa9c3108084819f 0x1e1c3f381ab0b1a))) (q (q (w 0x1cdc12e86cd026e 0x104c067800f01aa 0xf9420c842314f2 0x15c36680d90f2e) (w 0x27ea042c0590f0e 0xe04032887704de 0x2cc3d784e509c6 0x104c53c81f10146)) (q (w 0xa4459819280cb 0x1940228a2b0242 0x23401b80271626 0x29e4209800f03e2) (w 0x1b3406c879707ca 0x2143a7878700ae 0x2cc1fb406580b2 0x2360df81bb0146)))) (q (q (q (w 0x83c2e483b706e5 0x64c1108015089a 0x1aac05481210052 0x104c04687b30506) (w 0x106421187a714f2 0x1b3406c879707ca 0x2143a7878700ae 0x5602c80650e6e)) (q (w 0xc2419783250221 0x15e36685511366 0x2a32046c1570f5d 0x29e404684b703e6) (w 0x1d3c03280571626 0x5600a8059010a 0x5ac01380b10219 0x164042874f002a))) (q (q (w 0x14ca00aca790826 0x48402bc643139e 0x11dc48e8b0680b3 0x16c08489b7004a) (w 0x9414486a6804b 0x16c3c283e90012 0x1d8415d82bd0f22 0x963c98787001e)) (q (w 0x20bc4ac825b02b1 0x48422181730d6e 0x18842f482bf032e 0x179c06c859511f6) (w 0x1e8c01686d90bda 0x54012800f0f62 0x361f2800c80cb 0x1e7c1b883b30275)))))) (q (q (q (q (q (w 0x241c42d840f08ee 0x21600082bb001a 0x23636281f50e8d 0x23415d800d0415) (w 0x572042c00f010a 0x5438f83ab10b6 0x10cc3d240a98576 0x5415d80a90e9a)) (q (w 0x54042808d0163 0x7bc2504085801e 0x235c205837108ee 0x1aec24581710886) (w 0x1b2c1f2800f0d8a 0x10cc36d408d94c2 0x2c6c36282bb011a 0x19404280d9001e))) (q (q (w 0x25a042c015004a 0xecc3f583710bda 0x82c23b879f0276 0x23600a82bb001a) (w 0x3c046800105a5 0x2360328015004a 0x15fc02780a711f5 0x23ac0c386370b2a)) (q (w 0x2a437886cb0f4a 0x1dca027c0150576 0x234027876300f2 0x19400a8025001e) (w 0x225a046c08505d2 0x1b540f7813b136a 0x364004c00905d2 0x54012808d01a2)))) (q (q (q (w 0xf944ab4085810a 0x2143cb86cd0eca 0x54012800f00ca 0x96c03f8218804b) (w 0x4843ad882f0036 0x1adc0b989330fce 0x17b409c85e90b2a 0x1d0c01686d901b6)) (q (w 0x543d187c10e12 0x1b2016c0250046 0x82c2b28371035e 0x8c006873508ee) (w 0x2c4174804e80cb 0x8c00a807d00ca 0x474396404f8136 0x4542f481370892))) (q (q (w 0xac403f86c10e6a 0x5a032c09b0046 0x4dc23e81a30dc6 0xafc08a81450872) (w 0x8203fc3e50bd2 0x181406081ff074e 0x1cd43a688cb0b5a 0x8603f86f10f32)) (q (w 0x1b2c36183990e3d 0x5a010c0210d82 0x1b9c3978767057e 0x5a03fc6c50ec6) (w 0xeac3a2870d0f8a 0x29c3fb4017857e 0x16542bf84551266 0x23ac284863709e2))))) (q (q (q (q (w 0x5c37887350f4a 0x1b2c462816c802f 0x1fc00d80170d82 0x13c032802105d2) (w 0x9401180150136 0xd3c0f54017805a 0x4dc095874f0b7e 0x5b404d82b102c2)) (q (w 0x1ec439b83e5022a 0x5400b87970d9a 0x41200bc0250046 0x2a9c1d585ed03d6) (w 0x3c08982b10f2e 0x1ec4013817701b2 0x5c1ee80190d9a 0x258c3924017802a))) (q (q (w 0x11241f285090156 0xf8c2ff864910b6 0x2154115840c8033 0x7ea010c7ef0b56) (w 0x1a3411f8adf0bde 0x1384273813b0d22 0xa9c03e86730886 0x54006819d0bd2)) (q (w 0x19d434786850d26 0x5c34380410d12 0x11c17389fa804b 0x4ec348868d047e) (w 0x34404d84e109ce 0x5c340868f004a 0xf8c0d88600804b 0x1a1c1f2802d8892)))) (q (q (q (w 0x14243478685002a 0x1a2402080170d26 0x5c34080250d2a 0x9400b803c804b) (w 0xa9c0c386a6802f 0x11451582a10212 0x5c00a80370f0e 0x963ca805b0046)) (q (w 0x2ec07782130689 0x266a01ec9fb15be 0x106085801101de 0x1163a680790eb9) (w 0x11e03a81e515bd 0x12ac10382bf0415 0x4c54d821f067e 0x145c04189ab00c6))) (q (q (w 0x4e00b82c5002a 0x13e24580470365 0x13c105810103d1 0x1041628013008a) (w 0xdc02d80d9002a 0x3dc57c4013802e 0x1d3a020c2cf0422 0x4c5538797019a)) (q (w 0x10402d80d9002a 0x51c16b4013802e 0x3743a7874d0eb2 0xe0409d84e50f3e) (w 0x5c00a803d0083 0x2bf2027c05b01b2 0x13c031c20b01ba 0x4c02d80d9002a))))))))) (q (q (q (q (q (q (q (w 0x7640f080fc809f 0x19600082a7037e 0x36400b80150082 0x54027806300b6) (w 0x4e009805b01b2 0x17b439682090e8d 0x10606c871f01ba 0x1d34156831f1195)) (q (w 0x36402087630e6a 0x4e00a805b0026 0x10541be80b90d35 0xb141318047039a) (w 0x74a020c017006e 0x3dc008c01101de 0x13e00b80370082 0x9201dc03b01dd))) (q (q (w 0xf2012c017006a 0xf044be403580ca 0x2241cd84ab00c7 0x36401a838109ca) (w 0x4027803b004a 0xef2012c017006e 0x294103820b057e 0xb1413182a101de)) (q (w 0xd600b8037002a 0xee01781cf0115 0xd401d82cf0021 0x4600b8b07006e) (w 0x2be201ac04b0bd1 0x9458380d90022 0x2be411c83ae8023 0x4600980250022)))) (q (q (q (w 0x10d42018267017d 0x15c07981a902be 0x3e2012c01713c6 0x25f442a84ab0e3e) (w 0x216447d83710b1e 0x11dc1ba80250242 0x2c2c0118017002a 0x4c0c4801101e2)) (q (w 0x75403d869c8097 0x12c23b8a6900de 0x440118017002a 0x5c0dd80f48097) (w 0x13e0088381029e 0x9440d085250d39 0xe040a7804f00be 0x8c00b80150096))) (q (q (w 0x7a2025c0111616 0x17a42218449135a 0x5c00a820b077a 0x4458580230026) (w 0x19611f81d4809f 0x82c1d7869d00f6 0x440118015009e 0x12e0258af90096)) (q (w 0x12c0df821b0159 0x1002008c0110026 0x139405586d703da 0x1b3435d83810276) (w 0xdc16280468027 0x77446586c2806f 0x17742f485ed0b5e 0xdc360809b055a))))) (q (q (q (q (w 0x1b3424581bf0026 0x2232023c6c907ca 0xf407e83c30736 0x3dc5118a5f03b2) (w 0x164c2ee403d802e 0x11c01e86c1055a 0x1b1436586cd07ca 0x4400b80150d92)) (q (w 0x46013801114c2 0x1b9419e82d50039 0x6c00b80dd023e 0x5438f85ed0b2a) (w 0x200a00ec00f0046 0x1b3400981db0482 0x26c0118015003a 0x4e00b8b03001e))) (q (q (w 0x13fc21a847306e9 0x12cc29885070a2a 0x1884009895305b6 0x541f2871f0bce) (w 0x26c2458023002e 0x98432c4013801e 0x3743a78759048e 0x8c38f885b0bfe)) (q (w 0x54009888d001e 0x5c581800f0136 0x5c58180f90036 0x31c02b872c8027) (w 0x9e022874e803b 0x12841c083790049 0x11cc0e382290962 0x2644e882950a62)))) (q (q (q (w 0x74191830304b6 0x16bc078801705aa 0x26c00a871f0bda 0x31200ec00f0046) (w 0x484013801d0126 0x59434e80dd11f6 0x17b42ca80170026 0x8c04d80150e3e)) (q (w 0x17a200ec011001e 0x1c9a012c6cd095a 0x9c0908a370196 0x9406e88fb003a) (w 0x5438f85ed0b2a 0x3c04d8023002e 0x5a009c0110026 0x4400980f903be))) (q (q (w 0x76031839a8027 0x6543d580350f39 0x8c00b80151606 0x441d7800f0136) (w 0x93418d40138026 0xe40998055025a 0x4c0b58011002e 0x19fc0bf86948023)) (q (w 0xdc02089ab0702 0x443438675002e 0x220434a4013837e 0x26c2f484430892) (w 0x1a1400b83f10026 0x4e00a80110d0e 0x112c34a81250ce5 0x138405584430892)))))) (q (q (q (q (q (w 0x5c00984ab0d22 0x1a1c342848b0cee 0xf3a009c0150022 0x26c32589190102) (w 0x5c00a80f704a2 0xd600886750d0a 0x12ac01a801d15dd 0x4c0188011002e)) (q (w 0x1a04344868707ca 0x60c00886850066 0x6c34a40138022 0x17a406e84490cfe) (w 0xe404d86870d0a 0x1a2400b80150cea 0x46009800f0022 0x15c009ca3703a9))) (q (q (w 0x5e3f98796802b 0x151c02d81e3004d 0x24438980d1112a 0x13e405080750086) (w 0x7dc1e3838f111e 0x76423b88250766 0x9a00ec0110006 0x4bc39680e7001a)) (q (w 0x1d340f1875b0e8e 0x2d40c940278046 0x64a018c121027a 0x2bb435b88a50252) (w 0x2a94133803103f2 0xf9401582011442 0x219c071841d01ce 0xc601180110006)))) (q (q (q (w 0x1cc2ca896b0385 0x1c7c006819d0bda 0x28ec48a400d8046 0x99c5768121027a) (w 0x28bc0cc80688067 0x2884122887b12e2 0x3406880330dc2 0x9c11f8031065a)) (q (w 0x440018477127e 0xf94063872f0e86 0x3600e80230e6a 0x3b2016c4a70059) (w 0xf940168745001a 0xc401187350e7e 0x11dc49f8027047e 0x3600e80110006))) (q (q (w 0x8642a80210245 0x110c07980bd13c5 0x180c0b1846d0242 0x34a019c32d0b1e) (w 0x6a2010c8550042 0x22cc01ac9e303f2 0x3cc301846d0066 0xc2c781630242)) (q (w 0x4e00980378022 0x58c3fb812100f6 0x3407380210b1e 0x24fc011823f0062) (w 0x9c008800308ee 0x107407d400d803a 0x28dc085403984aa 0x58c56e812103a2))))) (q (q (q (q (w 0xe4010858f006e 0x9c00689eb0446 0x740118477127e 0x632006c0110006) (w 0x1c4c0fe85471046 0xf1c061888f0122 0x11dc41283b309f2 0xba400181d90002)) (q (w 0x6d407181370022 0x17b200ec1b50072 0x37420787a5062a 0x24438980d10a8e) (w 0xf1c11c81d500ea 0xecc08184f906e2 0x7640da8477104a 0x40c55f402785d2))) (q (q (w 0x400e802708ee 0x617480110006 0xf94408809f0b1d 0x38c073801d84ba) (w 0x1d12013c1b510ce 0x67c016869f01ae 0xb639a873f07ca 0x52413b80d70f49)) (q (w 0x1e8c3b185c3055e 0xb407380dd0042 0x1532010c1b505d2 0x37416c402d8472) (w 0x238c010802d01ce 0xc23b823f004e 0x3400081b50022 0x88c06e80f88043)))) (q (q (q (w 0x6d400080210072 0x208c3d94001801a 0x8142a3874f002e 0x28402180910e26) (w 0x1ebc44784f903fa 0xecc27083c70286 0x76423b87ad104a 0x64a006c0110006)) (q (w 0x35c06f88a30886 0xd200bc7970146 0x95c355802901e6 0xc00b87b30a12) (w 0x39c3cb83e50022 0x2c4a00bc7870e6e 0x4400180170472 0x1d3c01380dc802f))) (q (q (w 0x1ebc11f88e3002e 0x11dc3d6893f09c2 0x1d94006873701ce 0x43c387b10f2e) (w 0x642000c0110006 0x89c1bb80f90016 0xbc54080d100b6 0x4416881d913f6)) (q (w 0x31c03b89ea8017 0x48404a8192801b 0x5e008805705c6 0x25419783430325) (w 0x79c10080511366 0x5e01183e5002e 0x48409f880d0325 0x2ec05b81168043))))))) (q (q (q (q (q (q (w 0x2bc4515804d065e 0x543038087011e 0x138401080f300ae 0xdd403b8191002e) (w 0x39c23b8a69127e 0x2c01183e5001a 0x5600880030002 0x17c26980370eb9)) (q (w 0x29a41cd894d037a 0x104c008800308ee 0x8400981908043 0x58c23881210796) (w 0x112403d85950bfe 0x24642f6885b10aa 0x54209871f0bd2 0x11dc534893f07ca))) (q (q (w 0x2c011800d01ce 0x4e00880030002 0xdc1b8885500d9 0x1dc02f84990826) (w 0x1d3407c82390956 0x11dc534893f0026 0x2c011800d01ce 0x4e00880030002)) (q (w 0xfc448d812100e1 0x12642098b1306e2 0x1ebc25580770472 0x4c3a787ad09c2) (w 0x29a40058023001a 0x4008800308ee 0x88c00e80f8801b 0x4e23b802313d6)))) (q (q (q (w 0x39c12e809d00d9 0x71c20980c706e2 0x12ac50480770932 0x8c23b800d0026) (w 0x4400180010016 0x2407588968003 0x26361801103b2 0x175c24c80610c05)) (q (w 0x2e072844b06e2 0x288c0db813d03f1 0x1a5c035823912e2 0x1b0c00486c10016) (w 0x8fc49f86cb0d92 0x1b6a004c477111a 0x1a5c52489bb01ae 0x22344718009033e))) (q (q (w 0xc36c841d08ee 0xf9436686c50022 0x2600086c90d96 0x384074805d0009) (w 0x185414d89cb1382 0xdc420086db004a 0x5a424c81c50a5a 0x104c21780c7037a)) (q (w 0x282403b84ab03de 0x2423b888d06ea 0x1b1436686c90d96 0x4400180010d76) (w 0xc12281268003 0x207418784e10022 0xc4437340018002 0x107428480190572))))) (q (q (q (q (w 0x260fd83b8800b 0x11241dc81fb0f9d 0x37448a80d10886 0x2e09b8b210022) (w 0x20c4428449015d 0x104c20e87cd0a6a 0x1d5459082c30016 0x1b4c3b5879d1126)) (q (w 0x22005c05b0022 0x3740f4844301a2 0x4420e8005122a 0x1609b83e503ce) (w 0x82c0f48095015d 0x35c0cf86b28013 0x26ac17984b50826 0xf9400287d30012))) (q (q (w 0x298457e820b03ce 0x400584e705a6 0xc16f805b09de 0x4400182390022) (w 0x2422002c001077a 0x81401540098352 0x19c004400b8c1a 0xb4402489c70076)) (q (w 0x3ac209841d0016 0x81a004c011007e 0xafc102814d03ae 0x3ac004820b1066) (w 0x2c1c003803f01a2 0xc11c80110006 0x400283bd0022 0x32407389e4800b)))) (q (q (q (w 0xbcc5b7400794c2 0x404209841d03d2 0x82c530800701ba 0x14000802315fa) (w 0x64a004c001077a 0x139c2248b2100b2 0x124179801703d2 0x8e4209841d16de)) (q (w 0xef400480110006 0x82c1f2800714c2 0x2e00280230002 0x1ec0f4803300c9) (w 0x1c7c48c844910aa 0x1c1f2800b0bd2 0x8e41de820b14c2 0xc00280230012))) (q (q (w 0x41d780010022 0xb34273801e800b 0x41de80050002 0x642002c2430003) (w 0x14000800f0026 0xc409c89ea800f 0x400780230b06 0x2e00781068013)) (q (w 0x17a4090841300ad 0x2400580e70326 0x3fc007802307ca 0x22cc07c80010022) (w 0x2004c0010036 0x2408d400b846a 0xc9c0a58ad68013 0x4400486311246)))))) (q (q (w 0x2c11d8001001e 0x11dc49f8005000e 0x59c029800102ce 0x4400180010022) (w 0x440028002800f 0x1400383ae800b 0x4008800308d6 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h88 h95 h97 h103 h111 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2067716 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1051,(R u98 Z2157 98),Z3759⟩,⟨Z308,(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z3925⟩,⟨Z592,(R (R Z1495 u95 95) u125 125),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4007 u117 117)⟩,⟨Z789,(R u34 Z1802 34),Z3445,Z4099⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z1121 82),Z2231,Z3835⟩,⟨Z401,(R (R Z1390 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3945⟩,⟨Z618,Z1525,(R Z3016 u121 121),Z4027⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z3505,(R Z4129 u109 109)⟩⟩,⟨⟨(R Z165 u2 2),(R u88 Z1216 88),(R (R Z2302 u47 47) u61 61),Z3875⟩,⟨(R Z483 u2 2),Z1421,(R u55 Z2703 55),(R Z3964 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),Z1546,(R (R Z3201 u61 61) u64 64),Z4046⟩,⟨(R u82 Z912 82),(R u111 (R u103 Z1989 103) 111),Z3615,Z4149⟩⟩,⟨⟨(R u65 Z226 65),Z1256,(R (R Z2376 u109 109) u112 112),(R Z3908 u109 109)⟩,⟨Z528,Z1441,(R u63 (R u55 Z2808 55) 63),Z3984⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),Z3337,(R Z4068 u107 107)⟩,⟨Z966,Z2065,Z3691,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1074 u117 117),Z2174,Z3764⟩,⟨Z329,(R u82 Z1334 82),(R u98 (R u82 Z2587 82) 98),(R Z3931 u112 112)⟩,⟨Z600,Z1500,(R u57 Z2966 57),Z4013⟩,⟨Z795,(R u34 Z1814 34),Z3458,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),(R u55 Z1148 55),Z2240,Z3849⟩,⟨(R u1 Z414 1),Z1395,Z2670,(R Z3951 u109 109)⟩,⟨Z622,Z1530,(R (R Z3094 u59 59) u64 64),Z4032⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),Z3572,(R Z4134 u112 112)⟩⟩,⟨⟨Z184,(R u88 Z1223 88),Z2332,Z3881⟩,⟨Z491,Z1426,Z2753,(R (R Z3970 u79 79) u107 107)⟩,⟨Z694,Z1606,(R (R Z3226 u125 125) u128 128),Z4051⟩,⟨Z934,(R (R u103 Z2007 103) u119 119),Z3620,(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1273,Z2446,Z3912⟩,⟨Z532,Z1447,(R u63 (R u55 Z2821 55) 63),Z3988⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1739 98),Z3357,Z4072⟩,⟨(R u18 Z985 18),(R u57 Z2080 57),Z3719,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1095 18),(R (R Z2196 u47 47) u59 59),Z3793⟩,⟨(R u103 Z342 103),(R (R Z1364 u31 31) u59 59),(R u55 Z2606 55),Z3936⟩,⟨Z609,Z1504,Z2978,Z4017⟩,⟨Z815,(R u98 Z1836 98),Z3464,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),(R u88 Z1161 88),Z2269,Z3860⟩,⟨(R u1 Z426 1),Z1404,Z2681,Z3955⟩,⟨Z631,Z1535,(R (R Z3119 u123 123) u128 128),Z4036⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3582,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),(R u88 Z1227 88),Z2341,Z3898⟩,⟨Z512,Z1430,Z2776,(R Z3974 u79 79)⟩,⟨Z701,(R u88 Z1643 88),Z3318,Z4057⟩,⟨Z950,Z2031,Z3637,(R Z4158 u117 117)⟩⟩,⟨⟨Z282,(R u18 Z1296 18),(R (R Z2460 u47 47) u64 64),Z3917⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1470 u31 31) u61 61),(R u55 Z2860 55),(R Z3997 u109 109)⟩,⟨Z780,Z1746,Z3395,Z4077⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3733,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1109 82),Z2227,Z3820⟩,⟨(R Z374 u24 24),Z1370,(R (R Z2641 u119 119) u123 123),Z3941⟩,⟨Z614,Z1515,Z3007,(R Z4023 u107 107)⟩,⟨(R (R Z827 u79 79) u112 112),Z1852,Z3491,(R Z4125 u109 109)⟩⟩,⟨⟨Z139,(R u88 Z1212 88),Z2285,Z3866⟩,⟨(R u65 Z443 65),Z1412,Z2693,Z3960⟩,⟨Z639,Z1540,Z3196,Z4042⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z3596,(R Z4143 u117 117)⟩⟩,⟨⟨(R u1 Z206 1),(R u88 Z1231 88),Z2354,Z3902⟩,⟨Z519,Z1437,Z2799,(R Z3979 u79 79)⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z3328,Z4061⟩,⟨Z961,(R u103 Z2043 103),Z3644,Z4164⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1308 18),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3921⟩,⟨Z569,Z1479,(R u88 Z2898 88),Z4003⟩,⟨Z784,(R u103 Z1791 103),Z3432,(R Z4085 u112 112)⟩,⟨(R u82 Z1011 82),(R u34 Z2135 34),Z3741,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1057,(R u98 Z2158 98),Z3760⟩,⟨Z314,(R u82 Z1325 82),(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z595,(R (R Z1496 u95 95) u125 125),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4008 u117 117)⟩,⟨Z790,(R u34 Z1810 34),Z3449,Z4101⟩⟩,⟨⟨(R u1 Z102 1),Z1129,Z2232,Z3837⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),Z2647,Z3946⟩,⟨Z619,Z1527,Z3071,Z4028⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z3540,(R Z4131 u109 109)⟩⟩,⟨⟨Z172,(R u88 Z1217 88),Z2329,Z3876⟩,⟨(R Z484 u2 2),Z1423,Z2706,(R Z3965 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),Z1548,Z3220,Z4048⟩,⟨(R u82 Z914 82),(R u111 (R u103 Z1993 103) 111),Z3616,Z4150⟩⟩,⟨⟨(R u65 Z227 65),Z1262,(R (R Z2377 u109 109) u112 112),(R Z3909 u112 112)⟩,⟨Z529,Z1442,(R u63 (R u55 Z2811 55) 63),Z3985⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1735 98),Z3339,(R Z4069 u109 109)⟩,⟨Z970,(R u57 Z2070 57),Z3706,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,(R (R Z2191 u47 47) u59 59),Z3765⟩,⟨(R u103 Z330 103),Z1337,Z2594,Z3933⟩,⟨Z603,Z1501,(R u57 Z2968 57),Z4014⟩,⟨Z796,(R u34 Z1815 34),Z3460,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1150 u24 24) u31 31),Z2242,Z3854⟩,⟨(R u1 Z417 1),Z1399,Z2678,(R Z3952 u112 112)⟩,⟨Z627,Z1532,(R (R Z3096 u59 59) u64 64),Z4033⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),Z3575,(R Z4135 u112 112)⟩⟩,⟨⟨Z185,(R u88 Z1224 88),Z2333,Z3895⟩,⟨Z497,Z1427,Z2755,(R (R Z3971 u79 79) u109 109)⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),(R (R Z3227 u125 125) u128 128),(R Z4054 u107 107)⟩,⟨Z935,Z2011,Z3632,Z4154⟩⟩,⟨⟨Z244,(R Z1285 u121 121),(R (R Z2456 u47 47) u64 64),(R Z3913 u117 117)⟩,⟨Z541,Z1452,(R u63 (R u55 Z2824 55) 63),Z3991⟩,⟨Z777,(R u98 Z1740 98),Z3375,Z4073⟩,⟨(R u88 (R u82 Z997 82) 88),Z2086,Z3722,(R u88 (R u82 Z997 82) 88)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u88 (R u82 Z1103 82) 88),Z2223,Z3794⟩,⟨(R u103 Z345 103),(R (R Z1366 u31 31) u59 59),(R u55 Z2607 55),Z3938⟩,⟨Z610,Z1510,Z2991,Z4018⟩,⟨Z817,(R u98 Z1837 98),Z3465,(R Z4122 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1181 u95 95) u119 119),(R (R Z2270 u107 107) u112 112),Z3861⟩,⟨(R u65 Z434 65),Z1406,Z2682,(R Z3956 u117 117)⟩,⟨Z632,Z1536,(R (R Z3120 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z3589,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),(R u88 Z1228 88),Z2343,Z3899⟩,⟨Z513,Z1432,Z2793,(R Z3975 u79 79)⟩,⟨Z713,(R u88 Z1646 88),Z3321,Z4058⟩,⟨Z951,(R Z2034 u39 39),Z3639,(R Z4160 u117 117)⟩⟩,⟨⟨Z287,(R u18 Z1297 18),Z2488,Z3918⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1471 u31 31) u61 61),(R u55 Z2862 55),(R Z3998 u109 109)⟩,⟨Z781,(R Z1769 u39 39),Z3412,Z4078⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u34 Z2125 34),Z3735,(R u88 (R u82 Z1007 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u88 (R u82 Z1113 82) 88),Z2228,Z3823⟩,⟨(R Z377 u24 24),Z1375,(R (R Z2642 u119 119) u123 123),Z3942⟩,⟨Z615,Z1516,Z3010,(R Z4024 u109 109)⟩,⟨(R (R Z828 u79 79) u112 112),(R Z1875 u39 39),Z3495,(R Z4126 u109 109)⟩⟩,⟨⟨Z146,(R u88 Z1213 88),(R (R Z2297 u47 47) u61 61),Z3868⟩,⟨(R u65 Z446 65),Z1413,Z2696,(R Z3961 u79 79)⟩,⟨Z643,Z1541,(R (R Z3198 u61 61) u64 64),Z4043⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3603,(R Z4144 u117 117)⟩⟩,⟨⟨(R u1 Z207 1),Z1235,Z2355,Z3903⟩,⟨Z522,Z1438,(R Z2802 u117 117),(R Z3980 u79 79)⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z3331,Z4063⟩,⟨Z962,(R u103 Z2044 103),Z3651,Z4167⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R u34 (R u18 Z2551 18) 34),Z3922⟩,⟨Z587,Z1481,(R (R Z2906 u119 119) u128 128),Z4004⟩,⟨Z785,(R (R Z1796 u97 97) u107 107),Z3434,Z4091⟩,⟨(R u82 Z1012 82),(R u34 Z2137 34),Z3745,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1063,(R u98 Z2160 98),Z3762⟩,⟨Z317,(R u82 Z1329 82),(R u98 (R u82 Z2583 82) 98),(R Z3929 u107 107)⟩,⟨Z597,(R (R Z1497 u95 95) u125 125),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4009⟩,⟨Z792,(R u34 Z1811 34),Z3452,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u1 Z103 1),(R u55 Z1142 55),Z2233,Z3840⟩,⟨(R u1 Z408 1),(R (R Z1393 u95 95) u123 123),Z2664,Z3947⟩,⟨Z620,Z1528,(R (R Z3092 u59 59) u64 64),(R Z4029 u117 117)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),Z3543,(R Z4132 u109 109)⟩⟩,⟨⟨Z175,(R u88 Z1218 88),Z2330,Z3878⟩,⟨Z486,Z1424,(R u55 Z2712 55),(R Z3966 u79 79)⟩,⟨Z671,Z1551,(R (R Z3224 u125 125) u128 128),Z4049⟩,⟨(R u82 (R Z916 u66 66) 82),(R u111 (R u103 Z1995 103) 111),Z3618,Z4151⟩⟩,⟨⟨(R u65 Z231 65),Z1264,(R (R Z2378 u109 109) u112 112),Z3910⟩,⟨Z530,Z1444,(R u63 (R u55 Z2815 55) 63),Z3986⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1736 98),Z3341,(R Z4070 u112 112)⟩,⟨(R u18 Z974 18),(R u57 Z2076 57),Z3716,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1093 18),(R (R Z2193 u47 47) u59 59),Z3767⟩,⟨(R u103 Z333 103),Z1341,(R u55 Z2595 55),Z3934⟩,⟨Z604,Z1502,(R u57 Z2971 57),Z4015⟩,⟨Z797,(R u98 Z1827 98),Z3462,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z125 65),(R u88 Z1156 88),Z2247,Z3858⟩,⟨(R u1 Z423 1),Z1400,Z2679,Z3953⟩,⟨Z628,Z1533,Z3111,Z4034⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1923 34),Z3578,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨(R Z190 u66 66),(R u88 Z1225 88),Z2337,Z3896⟩,⟨Z498,Z1428,Z2767,(R (R Z3972 u79 79) u112 112)⟩,⟨Z698,(R (R (R Z1630 u24 24) u31 31) u64 64),(R Z3229 u128 128),(R Z4055 u109 109)⟩,⟨Z940,Z2026,Z3633,Z4156⟩⟩,⟨⟨(R Z270 u2 2),(R Z1286 u121 121),(R (R Z2458 u47 47) u64 64),Z3914⟩,⟨Z546,Z1453,(R u55 (R Z2829 u39 39) 55),(R Z3995 u107 107)⟩,⟨Z778,(R u98 Z1742 98),Z3385,(R Z4074 u117 117)⟩,⟨(R u82 Z998 82),(R (R (R (R Z2111 u97 97) u107 107) u109 109) u121 121),Z3724,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1107 82),Z2224,Z3813⟩,⟨(R Z347 u79 79),(R (R Z1367 u31 31) u59 59),(R u55 Z2613 55),Z3939⟩,⟨Z612,Z1513,Z3003,Z4019⟩,⟨Z820,(R u98 Z1839 98),Z3467,(R Z4123 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1210 88),(R (R Z2271 u107 107) u112 112),Z3863⟩,⟨(R u65 Z437 65),Z1407,Z2690,Z3957⟩,⟨Z633,Z1538,(R (R Z3122 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),Z3591,Z4141⟩⟩,⟨⟨(R u1 Z200 1),(R u88 Z1229 88),Z2345,Z3900⟩,⟨Z517,Z1433,Z2794,(R (R Z3976 u79 79) u117 117)⟩,⟨Z718,(R (R Z1655 u95 95) u128 128),Z3325,Z4059⟩,⟨Z952,(R u103 Z2040 103),Z3641,(R Z4161 u117 117)⟩⟩,⟨⟨Z288,(R u18 Z1299 18),(R u57 Z2499 57),(R Z3919 u79 79)⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1473 u31 31) u61 61),(R u55 Z2865 55),(R Z3999 u112 112)⟩,⟨Z782,(R u103 Z1778 103),Z3417,(R Z4081 u107 107)⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u34 Z2126 34),Z3737,(R u88 (R u82 Z1008 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 (R u82 Z1115 82) 88),Z2229,Z3830⟩,⟨(R Z378 u24 24),Z1381,(R Z2643 u119 119),Z3943⟩,⟨Z616,Z1519,(R Z3013 u121 121),(R Z4025 u112 112)⟩,⟨Z830,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3496,(R Z4127 u109 109)⟩⟩,⟨⟨Z158,(R u88 Z1214 88),(R (R Z2299 u47 47) u61 61),Z3873⟩,⟨(R u65 Z449 65),Z1414,Z2699,(R Z3962 u79 79)⟩,⟨Z650,Z1542,(R (R Z3199 u61 61) u64 64),Z4044⟩,⟨(R u82 Z909 82),(R u98 Z1950 98),Z3613,Z4145⟩⟩,⟨⟨(R u1 Z212 1),(R u57 Z1248 57),Z2374,Z3904⟩,⟨Z524,Z1439,(R Z2804 u117 117),Z3982⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),Z3333,Z4064⟩,⟨Z963,(R u103 Z2047 103),Z3661,Z963⟩⟩,⟨⟨Z302,(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),Z3923⟩,⟨Z588,Z1490,(R u57 Z2922 57),Z4005⟩,⟨Z786,Z1799,Z3437,(R Z4093 u117 117)⟩,⟨Z1023,(R u98 Z2145 98),Z3756,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1072 u117 117),(R u98 Z2163 98),Z3763⟩,⟨(R Z323 u39 39),(R u82 Z1332 82),(R u98 (R u82 Z2586 82) 98),(R Z3930 u109 109)⟩,⟨Z598,(R (R Z1499 u95 95) u125 125),Z2965,Z4010⟩,⟨Z793,(R u34 Z1812 34),Z3456,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u1 Z104 1),(R u55 Z1145 55),Z2235,Z3841⟩,⟨(R u1 Z411 1),Z1394,Z2665,(R Z3950 u107 107)⟩,⟨Z621,Z1529,(R (R Z3093 u59 59) u64 64),Z4030⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),Z3561,(R Z4133 u112 112)⟩⟩,⟨⟨Z176,(R u88 Z1222 88),Z2331,Z3879⟩,⟨Z488,Z1425,(R u55 Z2713 55),(R Z3967 u79 79)⟩,⟨Z681,Z1552,(R (R Z3225 u125 125) u128 128),Z4050⟩,⟨Z917,(R u111 (R u103 Z2002 103) 111),Z3619,Z4152⟩⟩,⟨⟨(R u65 Z237 65),Z1267,(R (R Z2379 u109 109) u112 112),Z3911⟩,⟨Z531,Z1446,(R u63 (R u55 Z2817 55) 63),Z3987⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1737 98),Z3351,Z4071⟩,⟨(R u18 Z984 18),Z2077,Z3718,(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1094 18),(R (R Z2195 u47 47) u59 59),Z3773⟩,⟨(R u103 Z336 103),(R (R Z1363 u31 31) u59 59),(R u55 Z2601 55),(R Z3935 u117 117)⟩,⟨Z606,Z1503,Z2977,Z4016⟩,⟨Z814,(R u98 Z1828 98),Z3463,(R (R Z4119 u107 107) u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R u88 Z1158 88),Z2265,Z3859⟩,⟨(R u1 Z424 1),Z1401,Z2680,Z3954⟩,⟨Z630,Z1534,(R (R Z3118 u123 123) u128 128),Z4035⟩,⟨(R u18 Z896 18),(R u34 Z1924 34),Z3579,(R Z4137 u112 112)⟩⟩,⟨⟨Z194,(R u88 Z1226 88),Z2339,(R Z3897 u79 79)⟩,⟨(R Z510 u66 66),Z1429,Z2768,(R Z3973 u79 79)⟩,⟨Z700,(R (R (R Z1631 u24 24) u31 31) u64 64),Z3317,(R Z4056 u112 112)⟩,⟨Z948,Z2029,Z3635,Z4157⟩⟩,⟨⟨Z275,Z1288,(R (R Z2459 u47 47) u64 64),Z3916⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1469 u31 31) u61 61),Z2859,(R Z3996 u107 107)⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3392,Z4075⟩,⟨(R u82 Z999 82),(R u34 Z2119 34),Z3730,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1108 82),Z2226,Z3816⟩,⟨Z353,Z1369,Z2630,(R Z3940 u79 79)⟩,⟨Z613,Z1514,Z3004,Z4020⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1841 98),Z3488,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1211 88),Z2283,Z3864⟩,⟨(R u65 Z440 65),Z1411,Z2691,Z3959⟩,⟨Z634,Z1539,Z3177,(R Z4041 u112 112)⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),Z3595,Z4142⟩⟩,⟨⟨(R u1 Z205 1),(R u88 Z1230 88),Z2349,Z3901⟩,⟨Z518,Z1436,Z2795,(R Z3977 u79 79)⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),Z3327,(R Z4060 u117 117)⟩,⟨Z960,(R u103 Z2041 103),Z3642,Z4163⟩⟩,⟨⟨Z293,(R u18 Z1303 18),Z2511,Z3920⟩,⟨Z565,Z1478,Z2897,(R Z4000 u112 112)⟩,⟨Z783,(R u103 Z1779 103),Z3420,(R Z4083 u109 109)⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u34 Z2134 34),Z3739,(R u88 (R u82 Z1009 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1120 82),Z2230,Z3833⟩,⟨(R Z379 u24 24),(R (R Z1389 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3944⟩,⟨Z617,Z1520,(R Z3015 u121 121),Z4026⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z3498,(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨Z159,(R u88 Z1215 88),(R (R Z2300 u47 47) u61 61),Z3874⟩,⟨Z455,Z1418,(R u55 Z2701 55),(R Z3963 u79 79)⟩,⟨Z652,Z1545,(R (R Z3200 u61 61) u64 64),(R Z4045 u117 117)⟩,⟨(R u82 Z910 82),Z1955,Z3614,Z4146⟩⟩,⟨⟨(R u65 Z225 65),(R u57 Z1251 57),Z2375,(R Z3907 u107 107)⟩,⟨Z525,Z1440,Z2805,Z3983⟩,⟨Z723,(R u34 Z1719 34),Z3335,Z4065⟩,⟨Z964,(R Z2063 u112 112),Z3670,Z964⟩⟩,⟨⟨Z305,(R u82 Z1322 82),(R u34 (R u18 Z2560 18) 34),Z3924⟩,⟨Z590,(R Z1494 u95 95),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4006⟩,⟨Z787,(R u34 Z1800 34),Z3439,Z4095⟩,⟨Z1037,(R u98 Z2154 98),Z3758,Z1037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
