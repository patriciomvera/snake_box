import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2392707 : Store4 := (node (node (node (node (node (lf 90119) (lf 62126769446953) (lf 1585320401323032608) (lf 90119)) (node (lf 113811198697607) (lf 105565197271196) (lf 1974385) (lf 113811198697607)) (node (lf 17044376608787) (lf 1504246261309030414) (lf 3490079) (lf 17044376608787)) (node (lf 123705863938201) (lf 135804116164807) (lf 95667175669776) (lf 123705863938201))) (node (node (lf 13356032135) (lf 8855301943827363070096) (lf 9076870068535266394278) (lf 13356032135)) (node (lf 1812111379) (lf 56630151028807) (lf 679987) (lf 1812111379)) (node (lf 10805813397) (lf 123709085573325) (lf 3506497) (lf 10805813397)) (node (lf 96218610196615) (lf 66526963769369) (lf 126454038577176) (lf 96218610196615))) (node (node (lf 10403029131) (lf 1396146674501730326) (lf 1117024664621465768) (lf 10403029131)) (node (lf 30238650343447) (lf 1646665) (lf 1693419988130267224) (lf 30238650343447)) (node (lf 87971601760398) (lf 8855378520966094717072) (lf 3424599) (lf 87971601760398)) (node (lf 11879653513) (lf 136903761928345) (lf 131953073193006) (lf 11879653513))) (node (node (lf 43432789794823) (lf 106115288719513) (lf 16175177933) (lf 43432789794823)) (node (lf 100615985488007) (lf 1695947) (lf 16376496348) (lf 100615985488007)) (node (lf 35736342732817) (lf 14295916693) (lf 3244397) (lf 35736342732817)) (node (lf 1433647) (lf 15101305037) (lf 123159127523406) (lf 1433647)))) (node (node (node (lf 1204363) (lf 106114751783081) (lf 123709823844512) (lf 1204363)) (node (lf 7600842263877932630150) (lf 175926222913568) (lf 1657386792259289136) (lf 7600842263877932630150)) (node (lf 87421711769739) (lf 1071971074416656582) (lf 3457327) (lf 87421711769739)) (node (lf 123705863905425) (lf 1108004270019068102) (lf 123154966773776) (lf 123705863905425))) (node (node (lf 110510650499207) (lf 12416622771) (lf 1908841) (lf 110510650499207)) (node (lf 10403111059) (lf 127007486189767) (lf 16712114357) (lf 10403111059)) (node (lf 1302559) (lf 132505178595529) (lf 3227973) (lf 1302559)) (node (lf 100617059360903) (lf 123709622509769) (lf 1277980) (lf 100617059360903))) (node (node (lf 11476885643) (lf 1107986675685179542) (lf 16040960203) (lf 11476885643)) (node (lf 47832447049751) (lf 13490512009) (lf 136905775554777) (lf 47832447049751)) (node (lf 18144022470673) (lf 1728595) (lf 3244381) (lf 18144022470673)) (node (lf 15637749897) (lf 14832787659) (lf 1572928) (lf 15637749897))) (node (node (lf 96216999387275) (lf 136901614297241) (lf 16175177933) (lf 96216999387275)) (node (lf 7895918115861830975622) (lf 6241755211) (lf 3227907) (lf 7895918115861830975622)) (node (lf 53328528744465) (lf 16443482325) (lf 3506545) (lf 53328528744465)) (node (lf 97318524510351) (lf 1810637) (lf 123159664394326) (lf 97318524510351)))) (node (node (node (lf 4764852231) (lf 132504104607919) (lf 1892455) (lf 4764852231)) (node (lf 114909770817679) (lf 106115221553312) (lf 1085498367919587504) (lf 114909770817679)) (node (lf 10671579283) (lf 1071970524325265550) (lf 3424567) (lf 10671579283)) (node (lf 8265006124671490523280) (lf 1108003719927611542) (lf 85772107743256) (lf 8265006124671490523280))) (node (node (lf 92919001391241) (lf 12416622741) (lf 136905372803303) (lf 92919001391241)) (node (lf 14161240211) (lf 127008023109831) (lf 16712130775) (lf 14161240211)) (node (lf 1288047087694561294) (lf 123709085556881) (lf 3244363) (lf 1288047087694561294)) (node (lf 1035923583082487942) (lf 119311441666201) (lf 105563719991326) (lf 1035923583082487942))) (node (node (lf 918828891648401546) (lf 35737953558553) (lf 130857723248842) (lf 918828891648401546)) (node (lf 100615985504407) (lf 15638143177) (lf 1121531563521933528) (lf 100615985504407)) (node (lf 35736342749209) (lf 14295916691) (lf 3490145) (lf 35736342749209)) (node (lf 95669055742090) (lf 14765670554) (lf 1884262) (lf 95669055742090))) (node (node (lf 113809185431687) (lf 136901614182553) (lf 16175194319) (lf 113809185431687)) (node (lf 84628054252200188107210772) (lf 14027432139) (lf 3482023) (lf 84628054252200188107210772)) (node (lf 88521357631633) (lf 1761367) (lf 3424633) (lf 88521357631633)) (node (lf 1071953480082866318) (lf 15101305037) (lf 136354475212896) (lf 1071953480082866318)))) (node (node (node (lf 11208351879) (lf 132504104607913) (lf 1612345298024710182) (lf 11208351879)) (node (lf 7674638256168252850316) (lf 1745101) (lf 958515) (lf 7674638256168252850316)) (node (lf 10805813403) (lf 62128917192783) (lf 3350935) (lf 10805813403)) (node (lf 12081004712) (lf 53332287348761) (lf 105563317338136) (lf 12081004712))) (node (node (lf 1138699) (lf 16443154581) (lf 136904835915945) (lf 1138699)) (node (lf 954862087250813074) (lf 963883583378350214) (lf 16577650871) (lf 954862087250813074)) (node (lf 87421577519247) (lf 132505178546321) (lf 3457359) (lf 87421577519247)) (node (lf 12416524455) (lf 136903762026649) (lf 131951999451166) (lf 12416524455))) (node (node (lf 43432789811215) (lf 106115288719541) (lf 130857051963562) (lf 43432789811215)) (node (lf 118209782161559) (lf 181424519471114) (lf 1121530463204868280) (lf 118209782161559)) (node (lf 53330676293663) (lf 6241853525) (lf 3424615) (lf 53330676293663)) (node (lf 15906218155) (lf 53332555767837) (lf 123158187999296) (lf 15906218155))) (node (node (lf 113810124955787) (lf 1581229) (lf 1958063) (lf 113810124955787)) (node (lf 7969822186296669536392) (lf 15906513101) (lf 3244315) (lf 7969822186296669536392)) (node (lf 123705863954585) (lf 1540278906820018198) (lf 3383707) (lf 123705863954585)) (node (lf 35737416622097) (lf 14832738461) (lf 35737416622097) (lf 35737416622097))))) (node (node (node (node (lf 141838208024582) (lf 62126769446929) (lf 1585320401054597152) (lf 141838208024582)) (node (lf 113811198828687) (lf 1581121) (lf 1657386792527921232) (lf 113811198828687)) (node (lf 17044376608779) (lf 1504245711217672206) (lf 3522847) (lf 17044376608779)) (node (lf 123705863938193) (lf 118211661586583) (lf 1179664) (lf 123705863938193))) (node (node (lf 7305658333200028598407) (lf 3691405331) (lf 8781695141208057757862) (lf 7305658333200028598407)) (node (lf 10134659219) (lf 56630687948871) (lf 2007157) (lf 10134659219)) (node (lf 10805813389) (lf 132505178595533) (lf 3522881) (lf 10805813389)) (node (lf 127005338443943) (lf 123709622509781) (lf 131951596797976) (lf 127005338443943))) (node (node (lf 10403045515) (lf 828762948696850582) (lf 1080992019110232232) (lf 10403045515)) (node (lf 47830836387863) (lf 14027399367) (lf 1693419988130267192) (lf 47830836387863)) (node (lf 87421510402190) (lf 8855446076609906966672) (lf 3473751) (lf 87421510402190)) (node (lf 15637815465) (lf 9150593986187843240136) (lf 1490998) (lf 15637815465))) (node (node (lf 43433863536647) (lf 136902151184567) (lf 16175177901) (lf 43433863536647)) (node (lf 118208171532423) (lf 13893197963) (lf 2023663) (lf 118208171532423)) (node (lf 53328528777233) (lf 14832836821) (lf 3375473) (lf 53328528777233)) (node (lf 1360113478899417102) (lf 1843421) (lf 126457662455886) (lf 1360113478899417102)))) (node (node (node (lf 9799024774) (lf 97318524493969) (lf 123709823778976) (lf 9799024774)) (node (lf 114908697059469) (lf 1441187618644951072) (lf 132507057856721) (lf 114908697059469)) (node (lf 10671595675) (lf 936862535504150670) (lf 3506479) (lf 10671595675)) (node (lf 123708011454617) (lf 972895731106496662) (lf 126453501706256) (lf 123708011454617))) (node (node (lf 92919001325703) (lf 1482931) (lf 66528037642343) (lf 92919001325703)) (node (lf 12013723795) (lf 113812943986823) (lf 16443416757) (lf 12013723795)) (node (lf 17044242358287) (lf 114912858284177) (lf 3342661) (lf 17044242358287)) (node (lf 127005875364007) (lf 136904298930391) (lf 105563585773596) (lf 127005875364007))) (node (node (lf 13624369291) (lf 1107986125593821334) (lf 15906660555) (lf 13624369291)) (node (lf 87421443301523) (lf 14564335817) (lf 136905775554745) (lf 87421443301523)) (node (lf 35736342749213) (lf 5839167571) (lf 3375457) (lf 35736342749213)) (node (lf 1400875) (lf 14832722075) (lf 1687630) (lf 1400875))) (node (node (lf 113809185431691) (lf 106115288703129) (lf 16175177901) (lf 113809185431691)) (node (lf 7896026202252887867526) (lf 7315497035) (lf 3326211) (lf 7896026202252887867526)) (node (lf 53330676293657) (lf 14832803989) (lf 3539313) (lf 53330676293657)) (node (lf 792729753094504590) (lf 1810589) (lf 136353804124246) (lf 792729753094504590)))) (node (node (node (lf 9597689991) (lf 132503030849681) (lf 1612345848116297798) (lf 9597689991)) (node (lf 6493974569610265067656) (lf 178126521466952) (lf 1085498367919390896) (lf 6493974569610265067656)) (node (lf 10671579275) (lf 1712209) (lf 3473719) (lf 10671579275)) (node (lf 160532187676712) (lf 1777753) (lf 86871619387416) (lf 160532187676712))) (node (node (lf 110511187435657) (lf 16443187381) (lf 132506789404873) (lf 110511187435657)) (node (lf 14161436819) (lf 118211393151111) (lf 16712130743) (lf 14161436819)) (node (lf 88521357615255) (lf 132505178579089) (lf 3342667) (lf 88521357615255)) (node (lf 1035927981128999046) (lf 136903762043033) (lf 113260301500446) (lf 1035927981128999046))) (node (node (lf 918828892453707914) (lf 66524816023607) (lf 130857723248810) (lf 918828892453707914)) (node (lf 118208171548823) (lf 15638012041) (lf 1121531563521933496) (lf 118208171548823)) (node (lf 53328528793625) (lf 14430134419) (lf 3514795) (lf 53328528793625)) (node (lf 7315267629) (lf 14765605018) (lf 1966192) (lf 7315267629))) (node (node (lf 96217938927759) (lf 7084382990303170461848) (lf 16175194287) (lf 96217938927759)) (node (lf 84628054252200188107210760) (lf 14832738507) (lf 3514795) (lf 84628054252200188107210760)) (node (lf 123705863954589) (lf 1540279456911474758) (lf 3449251) (lf 123705863954589)) (node (lf 1071953480082833550) (lf 123709890863261) (lf 131956831289446) (lf 1071953480082833550)))) (node (node (node (lf 13355835527) (lf 132503030800529) (lf 135805324288227) (lf 13355835527)) (node (lf 7674638256168252850312) (lf 14228750536) (lf 7852417075) (lf 7674638256168252850312)) (node (lf 10537361557) (lf 53331750412305) (lf 3375425) (lf 10537361557)) (node (lf 1368103) (lf 66526426882073) (lf 113259898847256) (lf 1368103))) (node (node (lf 1812062219) (lf 1499191) (lf 136905372803273) (lf 1812062219)) (node (lf 954862087519248530) (lf 1035941177416278150) (lf 1117028512710705334) (lf 954862087519248530)) (node (lf 720663361889681550) (lf 132506252353681) (lf 3490127) (lf 720663361889681550)) (node (lf 11342766217) (lf 136904298930377) (lf 1425454) (lf 11342766217))) (node (node (lf 43433863553039) (lf 101717107974297) (lf 1941613) (lf 43433863553039)) (node (lf 100615985488019) (lf 13893214411) (lf 16443613405) (lf 100615985488019)) (node (lf 18143888220177) (lf 14564368595) (lf 3506535) (lf 18143888220177)) (node (lf 1450157) (lf 53332555702301) (lf 126456722931776) (lf 1450157))) (node (node (lf 113811198697611) (lf 1581213) (lf 16040911055) (lf 113811198697611)) (node (lf 7969822190145161576584) (lf 14027432077) (lf 3359007) (lf 7969822190145161576584)) (node (lf 106113677910161) (lf 135804250415315) (lf 83572547584016) (lf 106113677910161)) (node (lf 62126769446959) (lf 1843297) (lf 62126769446959) (lf 62126769446959))))) (node (node (node (node (lf 1138823) (lf 106114751783085) (lf 123709890961617) (lf 1138823)) (node (lf 6420178585566483398790) (lf 175926222979120) (lf 1657386792527921200) (lf 6420178585566483398790)) (node (lf 1270030489893355530) (lf 114912858300559) (lf 3326245) (lf 1270030489893355530)) (node (lf 123708011454621) (lf 135804116164759) (lf 105562780467216) (lf 123708011454621))) (node (node (lf 84122371432583) (lf 12081062034) (lf 9076870068535266164902) (lf 84122371432583)) (node (lf 10403094675) (lf 12027736550504451858438) (lf 8121131093) (lf 10403094675)) (node (lf 14832345237) (lf 114912858316945) (lf 3547567) (lf 14832345237)) (node (lf 100616656707719) (lf 136903762043093) (lf 136349643374616) (lf 100616656707719))) (node (node (lf 11476787339) (lf 1107986675685277862) (lf 1117020816129196200) (lf 11476787339)) (node (lf 47832447000599) (lf 14564270279) (lf 1693419988130136120) (lf 47832447000599)) (node (lf 1318945) (lf 8855446076609906933904) (lf 3490135) (lf 1318945)) (node (lf 12416524425) (lf 9150562459341049888920) (lf 105565330604086) (lf 12416524425))) (node (node (lf 43433863667727) (lf 101717107875993) (lf 1941709) (lf 43433863667727)) (node (lf 118209782210711) (lf 13893197963) (lf 2015470) (lf 118209782210711)) (node (lf 53330676293661) (lf 16443449557) (lf 3457393) (lf 53330676293661)) (node (lf 1360113478899384334) (lf 15101304989) (lf 131955220676686) (lf 1360113478899384334)))) (node (node (node (lf 1105927) (lf 132503030849705) (lf 123709555343520) (lf 1105927)) (node (lf 97316511015049) (lf 12953526433) (lf 132506789224625) (lf 97316511015049)) (node (lf 10537361555) (lf 1071971074416656526) (lf 3522863) (lf 10537361555)) (node (lf 123708011454609) (lf 1108004270019068054) (lf 131951059927056) (lf 123708011454609))) (node (node (lf 110511187370119) (lf 16443154611) (lf 62129454243913) (lf 110511187370119)) (node (lf 14161207443) (lf 127008023060679) (lf 136355885252788) (lf 14161207443)) (node (lf 1288047087694594070) (lf 123709085573265) (lf 3162439) (lf 1288047087694594070)) (node (lf 127005338427527) (lf 123709622509721) (lf 123155772080156) (lf 127005338427527))) (node (node (lf 13624500363) (lf 1515577) (lf 15906463915) (lf 13624500363)) (node (lf 118207768879251) (lf 15638077641) (lf 136905641238713) (lf 118207768879251)) (node (lf 53328528793629) (lf 5839151123) (lf 3440993) (lf 53328528793629)) (node (lf 11745468587) (lf 14161633435) (lf 1753174) (lf 11745468587))) (node (node (lf 87420906365063) (lf 106115288604825) (lf 1974511) (lf 87420906365063)) (node (lf 7896026205551422750854) (lf 6241787981) (lf 3350935) (lf 7896026205551422750854)) (node (lf 53330676293649) (lf 16443416725) (lf 3252619) (lf 53330676293649)) (node (lf 1071953480082866342) (lf 15101305045) (lf 126458870415456) (lf 1071953480082866342)))) (node (node (node (lf 11208302727) (lf 132503030833297) (lf 1612345848116297766) (lf 11208302727)) (node (lf 7674566190327676371080) (lf 1679561) (lf 958563) (lf 7674566190327676371080)) (node (lf 711654513434574986) (lf 62127843434573) (lf 3506487) (lf 711654513434574986)) (node (lf 1417385) (lf 53332287348809) (lf 100065759117336) (lf 1417385))) (node (node (lf 110512261177481) (lf 1482901) (lf 132506789404841) (lf 110512261177481)) (node (lf 99516339658901) (lf 127007486173319) (lf 16577781975) (lf 99516339658901)) (node (lf 88521357615247) (lf 132506252353737) (lf 3359055) (lf 88521357615247)) (node (lf 7046897705) (lf 136904298930389) (lf 123155906297886) (lf 7046897705))) (node (node (lf 1171471) (lf 66524279136281) (lf 130857723052202) (lf 1171471)) (node (lf 100615582834823) (lf 8560262142083443769480) (lf 1121531563521802424) (lf 100615582834823)) (node (lf 35736342749201) (lf 117661972979858) (lf 3539297) (lf 35736342749201)) (node (lf 11879686315) (lf 14094516378) (lf 2031736) (lf 11879686315))) (node (node (lf 113811198713999) (lf 9150449853405433594024) (lf 1958119) (lf 113811198713999)) (node (lf 6789122479188201341064) (lf 13758980237) (lf 3547567) (lf 6789122479188201341064)) (node (lf 88521357598865) (lf 1540279456911474710) (lf 3539321) (lf 88521357598865)) (node (lf 1071952929991475342) (lf 15101304989) (lf 1071952929991475342) (lf 1071952929991475342)))) (node (node (node (lf 11208417415) (lf 7084346957107568115856) (lf 135805189808295) (lf 11208417415)) (node (lf 7674638256168252833928) (lf 1630279) (lf 811091) (lf 7674638256168252833928)) (node (lf 121506572230805) (lf 62127843434513) (lf 3440961) (lf 121506572230805)) (node (lf 56628540203047) (lf 66526963769429) (lf 117657945423896) (lf 56628540203047))) (node (node (lf 5033287691) (lf 1396146674501828646) (lf 136905372803241) (lf 5033287691)) (node (lf 1237015) (lf 1035945575462789254) (lf 2039929) (lf 1237015)) (node (lf 87971601793174) (lf 8855446076609906966728) (lf 3539279) (lf 87971601793174)) (node (lf 15637749927) (lf 123709622395033) (lf 105564793733166) (lf 15637749927))) (node (node (lf 43432789794827) (lf 136901614297269) (lf 200118431744044) (lf 43432789794827)) (node (lf 118208171532435) (lf 13893214411) (lf 2007277) (lf 118208171532435)) (node (lf 35736342732825) (lf 14832804051) (lf 3539303) (lf 35736342732825)) (node (lf 1417357) (lf 1567303803253391388) (lf 131954281152576) (lf 1417357))) (node (node (lf 96217938911367) (lf 1482909) (lf 16040911023) (lf 96217938911367)) (node (lf 7969822190145161560200) (lf 1504246261309063238) (lf 3440927) (lf 7969822190145161560200)) (node (lf 123705863954577) (lf 119311441748119) (lf 85771570872336) (lf 123705863954577)) (node (lf 62125695688721) (lf 1585320401323098192) (lf 62125695688721) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 123709823844560) (lf 1204359)) (node (lf 7600770206283894702214) (lf 175926222979104) (lf 1657386792527724592) (lf 7600770206283894702214)) (node (lf 87421711769747) (lf 131405532684431) (lf 3359023) (lf 87421711769747)) (node (lf 106113677861009) (lf 135804116066455) (lf 113259361976336) (lf 106113677861009))) (node (node (lf 92918464454791) (lf 1482805) (lf 9076870067985174806694) (lf 92918464454791)) (node (lf 14161191059) (lf 118211393167559) (lf 16712114389) (lf 14161191059)) (node (lf 8117288054694580748428) (lf 123709085573321) (lf 3178821) (lf 8117288054694580748428)) (node (lf 127005875314855) (lf 119311441764505) (lf 86871887822876) (lf 127005875314855))) (node (node (lf 13624270987) (lf 1107986675685277846) (lf 1117024664621220008) (lf 13624270987)) (node (lf 47830836371475) (lf 15638012103) (lf 1693419987324829752) (lf 47830836371475)) (node (lf 18144022470681) (lf 8855446076609772716176) (lf 3539287) (lf 18144022470681)) (node (lf 15637881001) (lf 9150593986187708924056) (lf 136351656640566) (lf 15637881001))) (node (node (lf 87420906365067) (lf 136901614297257) (lf 1941677) (lf 87420906365067)) (node (lf 118209782145159) (lf 1663115) (lf 3162371) (lf 118209782145159)) (node (lf 35736342700049) (lf 14564368533) (lf 3482023) (lf 35736342700049)) (node (lf 1360112928808026126) (lf 1810645) (lf 136353267253326) (lf 1360112928808026126)))) (node (node (node (lf 4764803079) (lf 106114751783057) (lf 1884387) (lf 4764803079)) (node (lf 97317584773263) (lf 12953460897) (lf 1085498367919587536) (lf 97317584773263)) (node (lf 10537361547) (lf 1071971074416623758) (lf 3359031) (lf 10537361547)) (node (lf 8265006124671624773784) (lf 1108004270018969750) (lf 136349106503696) (lf 8265006124671624773784))) (node (node (lf 110512261111943) (lf 1515701) (lf 13282196222757367775272) (lf 110512261111943)) (node (lf 12013756563) (lf 118210990497927) (lf 16712130791) (lf 12013756563)) (node (lf 1288047087694594062) (lf 132506252353741) (lf 3162443) (lf 1288047087694594062)) (node (lf 127005875298439) (lf 136903762043081) (lf 1294366) (lf 127005875298439))) (node (node (lf 95118293082253) (lf 35737953558581) (lf 15235375275) (lf 95118293082253)) (node (lf 87421443301511) (lf 14027399305) (lf 136904835801273) (lf 87421443301511)) (node (lf 18144022437905) (lf 14430150867) (lf 3473761) (lf 18144022437905)) (node (lf 11745452171) (lf 14765670602) (lf 1835104) (lf 11745452171))) (node (node (lf 96216999387271) (lf 136902151184553) (lf 16175194343) (lf 96216999387271)) (node (lf 1253401) (lf 7315628109) (lf 3449251) (lf 1253401)) (node (lf 88521357631641) (lf 9003002018649834406036) (lf 3375481) (lf 88521357631641)) (node (lf 8781442908838841073806) (lf 123709890928797) (lf 131956428636256) (lf 8781442908838841073806)))) (node (node (node (lf 10134610055) (lf 106114751733905) (lf 1612345848116068390) (lf 10134610055)) (node (lf 7674638247921714299016) (lf 1745097) (lf 958547) (lf 7674638247921714299016)) (node (lf 1286173) (lf 53331750412361) (lf 3522871) (lf 1286173)) (node (lf 1482921) (lf 66526963769431) (lf 1245208) (lf 1482921))) (node (node (lf 110512261243017) (lf 2007221) (lf 136904835915977) (lf 110512261243017)) (node (lf 117108525703317) (lf 127008023044231) (lf 16577781943) (lf 117108525703317)) (node (lf 88521357582479) (lf 123709085524113) (lf 3440975) (lf 88521357582479)) (node (lf 11879653543) (lf 123709622493337) (lf 126454441230366) (lf 11879653543))) (node (node (lf 25840603766799) (lf 66524816023577) (lf 129757540335786) (lf 25840603766799)) (node (lf 118207768879239) (lf 1663051) (lf 1121531562716496056) (lf 118207768879239)) (node (lf 53328528793617) (lf 1744981) (lf 3359079) (lf 53328528793617)) (node (lf 1417387) (lf 1810525) (lf 113262583201856) (lf 1417387))) (node (node (lf 96217938911371) (lf 1581237) (lf 1958095) (lf 96217938911371)) (node (lf 7969714099905612644488) (lf 14832771277) (lf 3490073) (lf 7969714099905612644488)) (node (lf 106113677910169) (lf 1540279456911376406) (lf 3187075) (lf 106113677910169)) (node (lf 1450033) (lf 14832803997) (lf 1450033) (lf 1450033)))) (node (node (node (lf 13355901063) (lf 8855234388183685070992) (lf 9076870068535266394310) (lf 13355901063)) (node (lf 1204243) (lf 47834058006599) (lf 811059) (lf 1204243)) (node (lf 10537361549) (lf 62128917192721) (lf 3473729) (lf 10537361549)) (node (lf 100617059377319) (lf 66526963769417) (lf 123155503644696) (lf 100617059377319))) (node (node (lf 5033517067) (lf 1396146674501828630) (lf 136904835670185) (lf 5033517067)) (node (lf 17044108140563) (lf 1035945575865442438) (lf 66527500640313) (lf 17044108140563)) (node (lf 87971601793166) (lf 8265082710607389065360) (lf 3359063) (lf 87971601793166)) (node (lf 12416589993) (lf 136904298930329) (lf 123156980039726) (lf 12416589993))) (node (node (lf 43433863536651) (lf 106115288719529) (lf 1974509) (lf 43433863536651)) (node (lf 118209782145171) (lf 1679563) (lf 1941725) (lf 118209782145171)) (node (lf 53328528777241) (lf 16443416787) (lf 3342697) (lf 53328528777241)) (node (lf 1941677) (lf 15101305045) (lf 136352327729216) (lf 1941677))) (node (node (lf 113810124955783) (lf 1417373) (lf 16040714415) (lf 113810124955783)) (node (lf 1269787) (lf 1504246261309063182) (lf 3473695) (lf 1269787)) (node (lf 123708011454623) (lf 119311441649815) (lf 86871082516496) (lf 123708011454623)) (node (lf 62126769446957) (lf 1585320401323098144) (lf 62126769446957) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fe2c481fd0b7d 0x16f60fe82030b79 0x16f42c081fb0b09 0x16f618c82fc8b03) (w 0xc322fac2cb0535 0x155a2fbc3110586 0x15e427d45578af2 0x4b42fcc51b09f7)) (q (w 0x17f62bc851a8bf7 0x148a2ffc5f90511 0x13cc290452389ea 0x15c2300c5010516) (w 0x181628e86038ae6 0x141a303c3b10535 0x15cc2a645078af2 0x182620185718ae2))) (q (q (w 0x564201460b898a 0x183e21584c08c1b 0x4c4308c4fb0a95 0x18562bc854a8c27) (w 0x17ce2f9831f0b15 0x185e2dc831f0afd 0x111a30cc2e1079d 0xbc42fa461b837a)) (q (w 0x158a30fc30f0c3b 0xcac14d46218af2 0x13d42814325864a 0x14a42b685608a07) (w 0x158a22ec29308ba 0x7ec14545078a0e 0x14242b384fe8ac3 0x189606781408c47)))) (q (q (q (w 0x189e18f81690805 0xc42314c0d7071d 0x5542c4461f8c3e 0x12fc244462b82b2) (w 0x158c1458403097f 0x502316c51b0a96 0x3940a1462f82fa 0xb0c165838e8c63)) (q (w 0x18d628d82868c67 0x123a31bc17f0281 0xd6c30e463988be 0xf44204840b0c77) (w 0xecc26b463d87a6 0x18fe22f84508767 0x17e614485f90261 0x1392320c27b0b91))) (q (q (w 0x34c09e4643896a 0x191e06981408c8b 0x1542324c26501e9 0x1936290864b8aa6) (w 0xa4229cc5670a71 0xcd420645678432 0x14ee2a9853a8c9f 0x13bc288450b8a16)) (q (w 0x194630884008a23 0x194e086810f0015 0x195608381090015 0xfc41f683270535) (w 0x1966204840d0caf 0xa6a32dc2b10611 0x181a1f6c3f107da 0x13c428443f1874e))))) (q (q (q (q (w 0xa6a284c51f03ca 0x15e428743218642 0x197630284c48c0f 0x91a303c6070a35) (w 0x15cc2a0465f8972 0x14fa330c4fd0a83 0x19962b786638af2 0x1382333c51109f9)) (q (w 0x19a614d84ad05f2 0x19ae24484f50ad5 0x19b613080d101e9 0x79427ac4f50a19) (w 0x19c62a085368cdf 0x92a334c6690815 0xfa414d46738356 0x19de331854a8ceb))) (q (q (w 0x14fa279c4f30a01 0x149c14945018bfa 0x64c27685048a7f 0x13b605683d08327) (w 0x4f2282c077027d 0x5dc33645fd8196 0x19e632682888cdb 0xa2233dc3530719)) (q (w 0x44409e45098a12 0x14d233fc0db0cfb 0x1a062a585798af2 0x13fa341c559082d) (w 0x1a1e18086858a72 0x662277c4ef0d05 0x135426b82370386 0xa441df84b303b6)))) (q (q (q (w 0x2ea1dfc2610316 0x49611a836b024a 0xc3c18480470109 0x4960518124810b) (w 0x1a0e0d5847d0849 0x4c2344c1ab03e9 0x47405d46018c02 0x4c208ec0a506d6)) (q (w 0x1112345c1e50c46 0x11162498491059a 0x1a360cf820903e5 0x1152347c4f10ac9) (w 0xa641a346918096 0xad41874693852e 0x1a5e0b7813c8d2b 0xc4234cc34f0535))) (q (q (w 0x15dc273469b8566 0x129625284c489cf 0xaf234ec3670175 0x13b40a1469f8586) (w 0x1a7c18644ed8222 0x94c2d2469f8622 0x2040e846a184a2 0xa6a351c0450ca6)) (q (w 0x95426246a58652 0x1aa617084508d4f 0x50220cc19d0831 0x12c22c46ab80fe) (w 0xb3419f46ad8092 0x1162357c4910926 0x114a358c045008e 0x188429a46b388be)))))) (q (q (q (q (q (w 0x147a310c4890a6b 0x1382278c56509e2 0x11409f456588be 0x12bc20746b58092) (w 0x1ae625b840e8d6f 0xf3c33ac3e70ce9 0x181e303823e8d77 0xa9c33a46bd850e)) (q (w 0x1afe2718311079e 0x7c2360c23709c1 0xe0435f46c3836e 0x1b161af83548d7f) (w 0x123a0d1c1a30845 0x141c0f144338866 0x141e2bb852e83c7 0x2a297c17f0279))) (q (q (w 0x1fc31246c780fa 0x17040fc858c8c4b 0x1b260f081fb0b83 0x177a2e0c5810b81) (w 0xb1415d46cb84aa 0x1562366c391071a 0xac418845598ae6 0x11ec32d457388f6)) (q (w 0x1b3e1f0829a8cb7 0x50a368c0a90719 0x18ec1c746d38222 0xe8c1d4829a8c77) (w 0x1b5e0ed82808dab 0x102a36cc2b30721 0xb0c14d46db82e6 0x1b76203838f05e2)))) (q (q (q (w 0x103a36fc3bb0535 0xc82370c45708ea 0x78c2434321864e 0xc9e335850c83c7) (w 0x92c12381b90361 0x19ae11782908a1b 0xa4c00184e70a4d 0xcd619a829a89cf)) (q (w 0x1022293c067027d 0xa641e2840d05ee 0x76c14846e3852a 0x102c16584088dcb) (w 0x1ba61b284e08dcf 0xffa01ac0350535 0xc7c20146eb8cf2 0x1bbe2a985688ddb))) (q (q (w 0x1bc61f482df07a5 0xc22314c3f10c51 0xffa379c47705c2 0xebc26846f58732) (w 0x71c26a46f7887e 0x19841ba46f989a2 0xbcc1e846fb825a 0x30c09642f387aa)) (q (w 0x634198840a8dfb 0x1c0625a840e8dff 0x1c0e16682c30849 0x4c2382c1df09c1) (w 0xa1a383c23f0cce 0x60c1a0465d8cba 0xa6414b84070812 0x1c2e10c84908e13))))) (q (q (q (q (w 0x1c361bb86770805 0x1c3e1de83b70535 0xcd21dac3b50dbd 0x1844201432f865e) (w 0xc6c36fc12f066b 0x1824263471180b2 0x1642304c42b0742 0xe42389c57b0292)) (q (w 0x1b0c0fa47158562 0x12c021830c8d87 0x1c6623284508e2f 0x5d40a042dd85ba) (w 0x154637785508e37 0xbf2377c10b027d 0x8fa38ec4030d02 0xc64241471f8cce))) (q (q (w 0x1c8e18b84028e43 0xa4a392c1b70361 0x1854287452b8a56 0x3140b5870c8a1f) (w 0x15162a985448c2b 0xe3228bc5250a2d 0xc22292c389003e 0xff2393c30d0036)) (q (w 0xe22394c4830aa2 0xaf2395c5250576 0x121a15ec3090e4e 0x740d8472d8632) (w 0x4b2397c245048e 0x15041ba47318192 0x69c21047338a9a 0xa4e29482928e6b)))) (q (q (q (w 0x107e20f861b084d 0xf3a294c43109a1 0x110a30dc2df07c2 0x19dc1fe4737837a) (w 0x74c22e473986ee 0x11762b884c083a7 0xa1a260c0c9047d 0xd8c206473b8c0a)) (q (w 0xf7c30c473d8816 0x1cfe15185bc87bf 0xe223a0c1d703a1 0x16409747438562) (w 0x1d1e128828a8e8b 0x1a1e02c8687025d 0x1702341c4b70d05 0x12bc29442838506))) (q (q (w 0x170625a87148a53 0x1c2237bc4b10ded 0xe6430a470987de 0x13ae27580028c2b) (w 0x13da001c4e90005 0x15dc29644e98aa6 0xe2b6800289ef 0x13aa149c56d0525)) (q (w 0x12434844eb8a32 0x14b60ab87108a33 0x143600380ad0a19 0x121a2a9c5230511) (w 0x19941ba456d89e2 0xb6c15e4577898a 0x1a46342812e8ccb 0x11ec27247118606))))))) (q (q (q (q (q (q (w 0x38406d800a8e2b 0x1d2e34784868e93 0x49c05182350171 0x60c20540b9827a) (w 0xa223a6c3f30662 0x1814263456d8ada 0x7dc21486058516 0xbfa3a7c493091e)) (q (w 0x16418e86918d22 0x3fc1a483d08ea3 0x1d5606186fa8ea7 0x15da3abc47509c9) (w 0x14d417e4577818a 0x11dc27247598906 0x1d7622d84508eb7 0x120a3afc0c506e9))) (q (q (w 0x64005476188b6 0x15de12a85768ec7 0x1d962a38523050d 0x11bc3b3c4b709c9) (w 0x1dae17083d28ed3 0x130a3b6c06d0281 0x1444301823f0932 0x1dc6054800a8edf)) (q (w 0x1daa3b2c76506e9 0xc423b5c6fd01fe 0x2a3b9c2e108ee 0x1dd61e687170e4e) (w 0x126e11f849b0989 0x87e14881db043d 0x12223bbc4a709c1 0x1432278c28b09e2)))) (q (q (q (w 0x8dc256450d8166 0x44152477989c2 0xfdc1fc829a8023 0xfe61b186e887ef) (w 0x5ac14346e98ef2 0x9b413581988ef7 0xb1c161848e84d7 0x124c16684908efb)) (q (w 0xbfc00882fc8eff 0x1e06056800a8023 0x6623c1c45f0ef1 0x9e41488277042e) (w 0xa4c2a483dc8f0b 0x118416f845087bb 0xbf401e82d888c3 0xbd404a403d8602))) (q (q (w 0x1526236863885eb 0x120c24482ef03a5 0x64c2af41d38856 0xa1c32683fe85df) (w 0x18e617383d28abf 0x183a3c3c46d09c9 0x125c1ba4789892e 0x109c16384208f17)) (q (w 0x1cce39983fe884f 0xe3a3c6c4b50ead 0x4b23c7c4b5056e 0xb442a446518ca2) (w 0x2c41aa47918596 0xb7c30d879387a6 0x91a30dc29907c2 0xcbc2054795815e))))) (q (q (q (q (w 0x3ec09280fc8f2f 0x1e5c1d18408824b 0x1e6e23287788f33 0x3ec07e80a30175) (w 0x1e7625787568147 0x1e7e01e85070a7d 0x8923d0c2af071d 0x1e8e12582490452)) (q (w 0xde20d7c0e1035e 0xa6a063c34d018e 0x7421d2c3af074a 0xee414d47a58092) (w 0xbdc2fa43b98782 0x1e4c1e743c186c6 0x12a412e84d28beb 0x1c6616f87188f27))) (q (q (w 0x17403084eb0a65 0xa8c0638301007a 0x31e02c8600807b 0x135a299c2d70eb9) (w 0x11b421e8491037e 0xc407d475d88be 0x1e9e32684028063 0xa6a3d4c0c10259)) (q (w 0x13c04947ab85ee 0xc2416282bc809f 0x1eb61ad8618857b 0x74216dc2db0be9) (w 0xd7c30c47af83b2 0xe643af436986d2 0x19d43bb829a8ebf 0x1ec61fb83d28eef)))) (q (q (q (w 0x1eb23cdc79b0535 0xaa418447ad86c6 0xf4c05887748f67 0x1dd617084770c32) (w 0x6622b8c57107fd 0x1aa23dac27904ee 0x8040c946a988be 0x324098419383fe)) (q (w 0x1ede18985488403 0x1a923dcc2c70611 0xfe414d43238646 0x1c2a352c45f0f22) (w 0x1544201470b886a 0x100a3dec4830f77 0x2b43a147bf872e 0x1f0615884b5071e))) (q (q (w 0x1f0e05880a90b81 0x1de222ec45d0805 0xa6a234c29908d2 0x154424447c585f2) (w 0x1f2618f86ed0f8f 0x1e6a3e5c0db0279 0x12a426a479b87da 0x1f3e25884e48f9b)) (q (w 0x13923e8c26f09ad 0x3440a047d38966 0x704046821e8fab 0x135a046c0fb0282) (w 0x743c0421f8966 0x171e12b85c68f03 0xacc1c7835b0c3d 0x95c2af47d78db2)))))) (q (q (q (q (q (w 0xfbc14d455f8742 0x1bc0f943ef87e6 0x1f6e10381f08fb3 0x1f7608880cb0285) (w 0x1b3a3efc07b0621 0x2c41e746cf86c6 0x84c0f947e187a6 0x1f960b9813e8fc7)) (q (w 0x1f9e1b1835b07a1 0xbfa3f4c3d707fd 0x9b414847eb8d02 0x7ca3f7c2170fdb) (w 0x10ac30247f180ea 0x10740d9460583f6 0x7c1c380ea883b 0x1fce0ed8492870f))) (q (q (w 0x14609381dd00a1 0x120a256c35f0959 0x14ec18a82fd05d6 0xc562ab85630ab6) (w 0xc2a3fac1630b4d 0xf423fbc2b300e2 0x1e041c747f98cea 0x81c22247fb8712)) (q (w 0xc9c0f24207832a 0xa6c1b183d0864f 0x1ff6055800a86c7 0xf541e9835d0f55) (w 0x18ee31d830e8f57 0x1b3233ec0dd0cf9 0xbcc1b147ff86a6 0xd8e0d5824885e7)))) (q (q (q (w 0xe3a400c0e30281 0x1b6615986d906b6 0x114234ac47b0d29 0x17d23d7c4590f5e) (w 0xb4421246938d26 0x201606e800a9007 0xc4418682c30f55 0x2026089813e900f)) (q (w 0x65c0dc8225048d 0x160a405c7a30362 0x116c22a480d83fa 0xbde17b8346901f) (w 0x17023a3c1fb0e8d 0x18ee15885730c76 0x204616882c7071d 0x204e40580190f45))) (q (q (w 0xe441c682ad05e5 0x444056814285e7 0x42c1f583d2902b 0xf4c1ae8354902f) (w 0x206e18984869033 0x24075481d88b6 0x20641ea40eb800a 0x207e02a81429033)) (q (w 0x200e23d82a91005 0x123a115c22b0449 0x1a1a247c4710876 0x172c2c185af063a) (w 0x16c032857e8d0f 0x16cc02b85869043 0xc7424445b39042 0x1ef618c87bc9043))))) (q (q (q (q (w 0xc643f5c7eb0805 0x16c40ab85849047 0x32438348258bb2 0x20a618c82fe904f) (w 0xa8c39f84ef0a6d 0x104e24e841289df 0xa8c331855706e6 0x20ae03e8140893b)) (q (w 0x4442fe482d819e 0x7b40218762905f 0x11cc103476383e2 0x20c61a9838a840f) (w 0x131203bc0770d8d 0x6e40f645718ae2 0x5d43b64833837e 0x20de3408402906b))) (q (q (w 0x81a41cc0af0495 0x119c229483b88d6 0x109241ec479039a 0xc7c2f2442588ea) (w 0x2cc11245e58636 0x5a418f8608907f 0x210e0d487a29083 0x92a422c45f0921)) (q (w 0x50a423c4b90352 0x14a424c7fd0112 0x212e049809b05f6 0xac07d869d01e9) (w 0x70407a469d819e 0x1ce61cc8738909b 0x7ca427c26f0521 0x6843ec4851835a)))) (q (q (q (w 0x68403781ea90a7 0xcdc14d41eb8416 0x740f943318662 0x11e43ed401d802e) (w 0x135416887368fb7 0x43c1e944d389a6 0xa541a2473785ce 0xa6419f43438686)) (q (w 0x215618c8400868b 0x662242c42b0909 0xbf210ac2150436 0x100a10dc3730ce2) (w 0x8dc2b246718cf2 0x10ce23784328cf3 0x10c6218846f0921 0x45242bc46d0efd))) (q (q (w 0xcbc20348598096 0x216e133821e865f 0xa6a245c48b09c1 0xb44223485d8672) (w 0x792267c4cf038e 0xe6c2bb450b8a16 0x217e170830c8aef 0x21862ea839b0b2d)) (q (w 0x87a431c2cd088d 0xe6c2cf421f84c6 0xe642f84865872e 0x16722d2c8650b4a) (w 0xa422f4c5e90742 0x219e104886584be 0x20e606d88390f95 0xd02116c22d107d)))))))) (q (q (q (q (q (q (q (w 0x2a434c2970532 0x17aa435c1110226 0x1a222d2c5a50bd2 0xb1c39545e988fa) (w 0x1140f646898712 0x91405582248e57 0x11e4272486d8492 0x1cae39581f290df)) (q (w 0x21c614a870f0c9d 0x21ce0e181bd03e5 0x16d23d4c1470f51 0x18ae315857f02da) (w 0x100a43ac6d50819 0xea436748778632 0x32c067800a8d9f 0x1186236846090f3))) (q (q (w 0x20923c9c4b30f25 0x61c3f7462b8c56 0x1076010841c904b 0x123a385c46f0e15) (w 0x33c41a448f8652 0x1f6e0e687da906b 0x211a422c46d1089 0x1c0d7484781ce)) (q (w 0x1a760cb869c835f 0x1d0a332c2950cc9 0x12dc0d74743896a 0x18ee23d863a835f) (w 0x157a34ec0070d39 0x16c180455f82d6 0x45243dc2a30636 0x1f8243ec005000e)))) (q (q (q (w 0xb84403487f87c6 0x89400381b09103 0x6ac0cf84449107 0x8ac121488588e6) (w 0x1f2a443c007002e 0x2ac1154889820e 0x21b2055c249048a 0x111a115c4b304c6)) (q (w 0x1f2a210c421084e 0x101a06dc0db0f2a 0xa5c14c835d0682 0x109e068813c86bb) (w 0x7420d3c1a710d9 0x1362298451009a 0x21b2177c2ef085d 0xc742f0442f836e))) (q (q (w 0x1cc31747958b12 0xd8e25b83628c5f 0x222e00282e50d3d 0xc16249830508a1) (w 0x1b52446c0d90cbd 0xb3422143f387e6 0x1ee2447c4d9080e 0x130a3dcc443059a)) (q (w 0x11f432148918856 0x40c08084ea8c87 0x40e03781f48203 0x1162370c6e108a9) (w 0x7f42bf489388f2 0x10240e08124912b 0x922092c18b0522 0x6840f64897833e))))) (q (q (q (q (w 0x226e13c81989133 0x1ed410c843d1089 0x1ace23686b28433 0x15ea44ec4730b75) (w 0x173244fc16302be 0x22862cb85af0186 0x228e0a781530b11 0x229642a80650c25)) (q (w 0x1052181c0650605 0xa2220ac4c3092a 0x544143449583f6 0x10e43e848a784a2) (w 0x7e402b86008873 0x1b242c085dc8fa3 0x115c23c87a48d93 0x181c3a3445788a2))) (q (q (w 0xa8c180460784a2 0x217e23b885e8f4b 0x1dea454c1a103e5 0xb9c22c48ab84ae) (w 0xe7e1cf8722915b 0x4fa083c1070bf9 0x73c0f845fd80e6 0x22be17087e08e47)) (q (w 0x22c604081a903e5 0x2082459c2e10e4d 0x11cc27248b58406 0xa641f082da916f) (w 0xf8621a884485b7 0x1c3a21ac77f0ce9 0x128c2b248b985f2 0x102c1db83309177)))) (q (q (q (w 0xbdc18648bd8812 0x71c42242f78bee 0x1fb60bb87ec917f 0xc8a460c3190c11) (w 0x11b424948c3894e 0x22e437448c588be 0x22e61f1840b0812 0x11643588049100d)) (q (w 0xcce199885c900f 0x914395801d0ff9 0x22fa3fec1ab06c6 0x11843bb485d841a) (w 0x110c16884d4917f 0xb4625987930952 0x1cd625b81c70e69 0x21b219cc3390865))) (q (q (w 0x62445e4433833e 0x22f612982868f27 0x100a31ac4fb0c69 0x13e408246138c26) (w 0x188c0f340038006 0x7cc2dd41058262 0x13e6040885083cf 0xa20cc2a30831)) (q (w 0x10c2311c05d00c2 0x1c320efc1df03b6 0xa7e14f8395062e 0x163218bc08103e9) (w 0x10c62f285870632 0x1af2287c50f047d 0x171c2ca458d818a 0x1b2c2cc45958d42)))))) (q (q (q (q (q (w 0x99c44b45c78d42 0x1796032813084cf 0x67c0f946a18186 0x9c407c46cb8416) (w 0x7e60fc855290a3 0x19c60fd83190ce1 0x225e0fd83190ad9 0x1cb23a5c74b09fd)) (q (w 0xb9c22a472d83f6 0x21542a88720918f 0x2941b680ba8aa3 0xc643e388549193) (w 0x215432685608f8f 0xf6c1ec852a9197 0x23361eb84008a57 0x142e0ce850b0f49))) (q (q (w 0xa2c0cd824d0491 0x15404948cf83ca 0x2d605a80f491a3 0x15f2018c2650061) (w 0x49a132c16502da 0x2dc07e41278782 0x9fc13e819891a7 0xd2e1a584e691ab)) (q (w 0x662273c14d0b55 0x5342d448d783aa 0x174443d858291b3 0x5340ab857c90f7) (w 0x225644a85b891b7 0x13d428181e5025e 0x236c3fa857e91bb 0x172c03285ae8feb)))) (q (q (q (w 0x203640685d291bf 0x72e0e5845b03c5 0x2a0f1c1490b59 0x54c2cc48e185ce) (w 0x5ac2c948e382b2 0x5342c848e582b2 0x57c2d348e782a6 0x1c2a473c8e70b26)) (q (w 0x152c3f4470b88be 0x1a8418c83348fd3 0x1a862cb85d30b96 0x179e2cd83a10bcd) (w 0x1f22474c3a10ba9 0x9743e648eb8856 0x16440b4857c8f9b 0x10ac2ed489f913e))) (q (q (w 0x23a6474859691db 0x172a477c3990b2d 0x5a42c948f180ca 0x54c2bd415782ae) (w 0x159a0abc1570afe 0x9640cc456784be 0x16cc218861291e7 0x11b422f804c91eb)) (q (w 0x1da413c840f11ef 0x3bc0f086a111f3 0x222a350c39902a6 0xb843d788fb8d62) (w 0x1d6c27184b70d72 0x1a86350837103c2 0x1d5a35cc6b90eb5 0x12dc38a48fd896e))))) (q (q (q (q (w 0xe4401086cc8e2b 0x23c409848ff8492 0xf1e14c83c691e3 0x792480c3130cb5) (w 0x8440541e5901a 0xe341c7850d0f46 0x69a482c3931207 0x17aa0d3c197096e)) (q (w 0x184a2f5c4b90966 0xe3a309c0650632 0x78447c49078562 0x242e13b82249213) (w 0xf4c0218041012d 0x6ec0db800b11c2 0xc4c48582450e5e 0x152c1ff840307ae))) (q (q (w 0x37c47a88f109f6 0x12e40f080bd01ce 0x23fc286890a848b 0x12e40f08245048e) (w 0x96412f889a848b 0x9662e68245048f 0x6c439780070449 0x1354254886d037a)) (q (w 0x23a4131821f843e 0x9641c983a10bd6 0x1a840a980ef03c2 0x1732077c8fd1212) (w 0x1a84077875b0972 0x12742a540ef8b5e 0x165a12cc3190806 0x2cc40540ef81de)))) (q (q (q (w 0xe3c1c682490042 0x21b2010c0d9111a 0x1eba286c72f1106 0x11dc17084b91116) (w 0x1f222f5c7150eb6 0x6dc0cc46a183fa 0xa4437282770e5f 0x237c18c87a48dcb)) (q (w 0x1f262e985d10b96 0x1b940c385b303c9 0x23c405e82490336 0x79613084f50a06) (w 0x79429e87c90b99 0x796077890911fa 0x79401083930489 0x242413081e10eb6))) (q (q (w 0x1752010c8fd01de 0x1f220f2c0210966 0x173418c8397106e 0x1eba122c5d30b96) (w 0x9142f582e10d62 0x23e401084e30972 0x23f420781e503c2 0x5143c288da8043)) (q (w 0x3bc130827b0042 0x21ec2e540218b5e 0xe642e640ef8b9a 0x1ad40e841e58b2e) (w 0x19e0338808848b 0x2a2f5c0e10ed9 0x1ac602180890f86 0x1ad600381b11071))))))) (q (q (q (q (q (q (w 0x39435a88130281 0x8e446446b58972 0x1b260f086c88473 0x18ea21cc4af0871) (w 0x12c41d9463b896a 0xc5e23f83168767 0x222a372c019110d 0x9b4092478588ee)) (q (w 0x1f0e23e87fc824b 0x1f421aec35b06b9 0x12d417947c982aa 0x1f4625c88fe85e7) (w 0x1f0a3fec1770c8d 0x119422b47c3896e 0x202618d82fe88af 0x6621a2c2970689))) (q (q (w 0x7f447541d983b2 0x174c2e885d50b06 0x20de1af84e09017 0x78447c88fd1015) (w 0x21ee0bd81451073 0xfec01081770b4a 0x1694068808c9107 0x242a046c2910726)) (q (w 0x34409e8243014a 0x6dc0e0889f0cda 0x19b6148827b042e 0x9e40cc82171071) (w 0xfec010808d0522 0x236441827703c2 0x9dc046866d0331 0x23613c88830042)))) (q (q (q (w 0x9e4046825f11e5 0x3ba046c1e111f2 0xe4c201854b0af2 0x1e743ad821f0862) (w 0x12cc01081e102f6 0x3be046821904c6 0x19b613c872f10d9 0x98c259829104ee)) (q (w 0x1cbc0a280ee8e5f 0x85c432408d811a 0x241443d802081df 0x8407284b90eae) (w 0x1f42397c1e1011a 0x1f46146865f107e 0x21241c883070fa5 0x2405780b30c62))) (q (q (w 0x98c32f8225000e 0x5ec13b80e50972 0x8404681e10e5e 0x204c12f80da815f) (w 0x3940a084b90d6a 0x9e4077819881b7 0x9dc06d81af0d62 0x2bc072813d0282)) (q (w 0x860f08021011a 0x16bc010817f0b9d 0x2be01085ce811b 0xdd206dc3e3080d) (w 0x17542e985d10f12 0x13f4301854110c2 0x15c06183078262 0x23f42e685830b2e))))) (q (q (q (q (w 0x2bc0c6818b11f2 0x236046814503c2 0xeec26e861b0eed 0x12cc436821f09a6) (w 0x23410c827704c6 0x23647e81e1015e 0xd04206873d0789 0x384355421f8dc6)) (q (w 0x197e43085cc89a7 0x164a358c14f0af9 0x18742fa46b58e26 0x51c358461d8816) (w 0xedc3cb46b18d6a 0x1eb410f46e38812 0xf8c20486e70c3a 0x3be04680ef015e))) (q (q (w 0xef41db83ed0cd1 0x9dc05780ef024a 0x1ba420440ef811a 0x3bc0cc412587c6) (w 0x662077c27704f2 0x9dc07782790ace 0x19b414840ef811a 0x9dc07784b304c6)) (q (w 0xf8c205408d811a 0x6ac23e842081df 0xe5c2e7421f896e 0x1f0c2dd43b78b9a) (w 0x7cc09b82428843 0x16240f185b4826f 0x19ac0cc41e38fea 0x159e2b385bb0422)))) (q (q (q (w 0x1432334c1470b59 0x15ea0dbc86d036e 0x10ca336c3a1063e 0x97c0d34433832e) (w 0x1cbe12f81988e27 0x7f4203856b1039 0x174c1be88dd0ef2 0xf4c1e780ff06ba)) (q (w 0x16cc2c183e311c2 0x37c0cd85cf031a 0x1f4405580e501ce 0x1d6c0108145051a) (w 0x9dc2dd808d0972 0x1cbc0db82908043 0x12e413c82770042 0x15fa010c5bb011a))) (q (q (w 0x1ac435a85a702b6 0x217c17b8692811b 0x2ae23c808305c2 0x17542e988eb0ba1) (w 0xb5c40485ca836f 0x4d411280b307aa 0x67c346813700aa 0x6dc0fb82770332)) (q (w 0x100c2c1854b0af2 0x11e413c80ab0862 0x5fc0bd81770b4a 0x5fc2e78021028a) (w 0xa4410481988157 0x8413c80ab04ee 0x15418340ab848e 0x17342cb80c30d1a)))))) (q (q (q (q (q (w 0x51413b85af0332 0x84055827908f2 0x114426f83d2826f 0x21c09782e101fe) (w 0x1a3439580550dca 0x140c13b8199033e 0x6dc37681f70aaa 0x160c23c8279081e)) (q (w 0x842e785d30b5e 0x4dc0c382610156 0xedc2ea4137828a 0x22ba09bc137036f) (w 0x1b94043800b07c6 0x6640cf868d0e56 0x634147847904ee 0x9e40558021051a))) (q (q (w 0xc6438640ab826e 0xa4209bc5cb0546 0x219c0cc42098412 0x84055827704f2) (w 0x91e25c886e8157 0x23e4010c0210156 0xcfc0bf80868157 0x11443bf809105e2)) (q (w 0x1b9422f88c5060a 0x97c0cf868d0e56 0x9dc0cc8567081e 0x78410884731076) (w 0x8647e80210156 0x19ea034c0690e45 0x23942d8408781be 0x6ec0d8409191c6)))) (q (q (q (w 0x5a60b485848157 0x48e04d8123012d 0x180c2b088ed098d 0x100c2aa854d0a46) (w 0x17240b585968363 0x34403b814084bf 0x1cc38d4261828a 0x92c05987a2851b)) (q (w 0x64603981908497 0xe0c33a832b0615 0x1ac17183d507a6 0x1a8412b857a851f) (w 0x6c217bc42b0c0a 0xbdc2d085f304ae 0x16dc12b87c88363 0xbde17b85a10b16))) (q (q (w 0x18b4182c4fb0261 0xc1e0fd831900ca 0x9642cd806b0f09 0x181412b842b0b3a) (w 0x18b402b830484b3 0xe840fd866d0af6 0xc1c14785e6860b 0x1252182c593060a)) (q (w 0xcae09684fb0a36 0x17240d882590ba1 0xfec01080e50b4a 0xc1c2cd41b18b76) (w 0x181412b8593051e 0xc1212cc0bd05ee 0x178a182c0bd0742 0x9642db828f060e))))) (q (q (q (q (w 0x3a42e4830505ee 0x242dd80210362 0xf5c39940e9817a 0x6c61ea83d30692) (w 0xb8c2e88397026d 0x3642e683970362 0x1222074c0bd01d2 0x11dc18641378f76)) (q (w 0xc642e5806b05ca 0x1a842c181370626 0x240a12cc42b03f6 0xe4c1cb85cd0972) (w 0x17242e885bb04b2 0x15ea074c02101d2 0x5ac2d784270a4e 0x5142e4816d02b2))) (q (q (w 0x5a60b4859884b3 0xa3e0a284270a4e 0x3a6010825901d1 0x1eba12cc0210b91) (w 0x103c17bc2e108ee 0x7ec09b83190b96 0xc1e2dd83058856 0x173425c80870015)) (q (w 0x17441838393072e 0x16ba183c25901d2 0x5140ac800b0f96 0x3a60748259060e) (w 0x16ac068815f0b31 0x10c0a281090282 0xede27385b0860f 0x181412b832b0b25)))) (q (q (q (w 0x13ec3f483ce8657 0x16bc37d812d0692 0x2f419580d90b9a 0x1c9405580968657) (w 0x92627182488157 0x2ac124830d0b95 0xc4c18c832b1016 0x10ac3028137049a)) (q (w 0x10402581fb01fe 0x16ec2e480430226 0x1062e880e90042 0x12e448180d90b2d) (w 0xe4c1cb83a10b9a 0x12e41c640418082 0x12e1c983970b9a 0x2ae2dd83050ba1))) (q (q (w 0x1dc402580b10015 0x3a42e480410156 0x3442c840418042 0x10c0a080ab8212) (w 0x44400540d98b5e 0x5ac06c85af0493 0x1040a2816502b2 0x174c01080e90b92)) (q (w 0x21540c9852a8083 0x11e40e788ac81b3 0x64e020840f01d3 0x1ca2182c47f0621) (w 0x1d422d8583063e 0x1f8434f845107ae 0xcae207847905c2 0xa8c3de85330e39))))))))) (q (q (q (q (q (q (q (q (w 0x103c19585cb0632 0x17341cb832b88f2 0xb8436644e78856 0x12e406f835307aa) (w 0x14cc27385d08a67 0x139e0c980410016 0x1b32195c32b0b99 0x10ac19584b90eb6)) (q (w 0x2a405885d10096 0x1040c984e70016 0x5940ac85a68097 0xfac1e840b1876e) (w 0x5940b585908327 0x2413083070212 0x1f2c282800a84c3 0xcac13082488657))) (q (q (w 0x5642d74249828a 0x12c12485c904c3 0x1062e980410042 0x1752025c47900d1) (w 0x5bc21340418082 0x25602a809480d3 0x5be47b81d70d65 0x10d2043c4b9010d)) (q (w 0x1bac0fb824989be 0x19e4256432b87ae 0x5bc02043b78aca 0xedc1e84427881e) (w 0x12e40db85c90656 0x84213847309ca 0xc22195c04107f6 0x43414043098646)))) (q (q (q (w 0x81c1e5800b0cf2 0x117c0b786ad08a2 0x104010840f08da 0x5ac2bd42078656) (w 0x344293832b82da 0x4f40058145051e 0x2aa068c1450f96 0xc1c0a0816502d6)) (q (w 0x34400581450086 0x962055c1450cfe 0x8410380ab04c2 0x16ac0b185848157) (w 0xd341a540d184ca 0xb843d586f282d7 0x1ebc15a840e840f 0x1417084770ee6))) (q (q (w 0x12e4003884284b3 0x37c3ff426181ce 0x1c5c1e942658972 0x1f04005428f85c6) (w 0xd2e17383ce860f 0xeac36a82f90dd1 0x69e39a81a6869b 0xc2a1dbc44105a9)) (q (w 0x5842bd430b8792 0x10d6071876c884f 0xa32256c3a30f35 0x59c2be44df81a6) (w 0x109c2c844e782ba 0x149e0898638884f 0x2ea299c17f0811 0x159e07b80fb0462))))) (q (q (q (q (w 0x16a2213c4e7084d 0x1712273c59702ba 0x5c1c7459b8b8e 0x52c2be459d8036) (w 0x944063457d82aa 0x165c2c182030182 0x6140c081830b92 0x228c2da40c7828a)) (q (w 0x161a0abc1570b3e 0x161e2f085d702da 0x16ac2cc81470b61 0x16460a885908b43) (w 0x16de45380c10bf5 0xcac2cf81670b11 0x9160eb82448657 0x8222c8c14b0b21))) (q (q (w 0xcdc206420984da 0xcdc0c4840c8b8b 0x171e15786288313 0x17642d6814b0b69) (w 0x117c42b40b18162 0x178607387a08baf 0xa122f1c1970501 0x5a42ec428583f6)) (q (w 0x6342e241698656 0x164c0ae85a68657 0x1f620aec5a10b22 0x80c3004591835a) (w 0x16c19345a180b2 0x17742c286c9063a 0x169c0b0857e8b8b 0x4f40c881428b4f)))) (q (q (q (w 0x169e2be85a68323 0xb522eec66106f1 0x6ca2f3c01b0026 0x16409845f38032) (w 0x16410185f88bf7 0x8ce11982728c03 0x1082139c1f7109d 0x1254143824d03ee)) (q (w 0x1ac18744218512 0x63e0c7809280d7 0x110a187c6851051 0xd4c2e046059022) (w 0x18b623587f28b83 0xbba31cc6810801 0x28409641b5836a 0x233a050c0bf01e2))) (q (q (w 0x3da05fc52309ea 0x1b82078c409023a 0xc643d3411d85f2 0xbe612b863485df) (w 0x7ec03285ff025d 0x17fe0bb813c89eb 0x1bca280c5010ef5 0xbfa162c2cb058a)) (q (w 0x8bc26a45358a6a 0x1f6c0cc46358952 0x16562ca859a8cc3 0x1942cdc86f0b75) (w 0xfd40b984088cdb 0xb5c07f86908cf7 0x22fa340c3cf0ff2 0x12bc3ae468588be)))))) (q (q (q (q (q (w 0x8bc24584d88d1b 0x662245c4a9080e 0x14a4254868d03be 0x152421e819883bf) (w 0x75420786b2887b 0x11c422f8493087a 0x123c3bb41d58c6a 0x2c1a8836e887b)) (q (w 0x117c21e448f846a 0x77c0ea84b10cca 0x230c2b241d588e2 0x77c194867483bf) (w 0x12cc3e641d583aa 0x7560ea85ca83bf 0x110221ec1510b6d 0x30c1ba44418386))) (q (q (w 0x54437e40c38736 0x14a617083d48737 0x1b8a2dbc3e50811 0x1922332c87107de) (w 0x49a324c02b01aa 0xdac05d408b8116 0xae600d82b8824f 0x8ce268823309ad)) (q (w 0xdae0f885f303d9 0x622268c31f0801 0x6263c983ed077a 0x1fc218bc1ad062d) (w 0x60433243bd88fe 0x19961b485648be7 0x218a346c49706e5 0x1e74211848d10e6)))) (q (q (q (w 0x834454448d89c6 0x1f4400469389c6 0x12b61d484ac80fb 0x1a7e1e7885907a1) (w 0x1722339c4b70ce5 0x1762350c5d504a6 0x11ac22246ad91c6 0x73c44946b1832a)) (q (w 0x19d433246b585ca 0x2a191c3290646 0xb84147801b0fc2 0xb6200dc6f310be) (w 0x201a01cc5070072 0x14d4243428f85c2 0xbd617882f48653 0x35c016811b01ed))) (q (q (w 0x159417087088a6b 0x3e2332c35f0f62 0x60c39e46c9805a 0x19e410a88c48d9b) (w 0x1b342e783190ba6 0x101a366c31307d6 0xc742e785d30d4a 0xa6c36685830636)) (q (w 0x17d2366c31307d6 0xa6416f87190e02 0x6c2e546e389c6 0x1b8c27183130d9a) (w 0x82c04946cd87d6 0xd1c038802704b2 0x47c46a87270812 0xf4c2b286530232))))) (q (q (q (q (w 0x138c17083690f5a 0x24e1f586e30536 0x5441b4c2f90735 0x17342ea85af0dcb) (w 0xed42cb80ff0216 0x1c243c9863d0daa 0xcf443486410306 0xfac371829b0aca)) (q (w 0x234434046eb8126 0xcfc0ac8215004e 0x47c20485cf067a 0x172c36686410232) (w 0x16bc32983650126 0x1bac1af83d10216 0x65c1f586e30536 0x1c26384833c8ddb))) (q (q (w 0x1bac25586ed0331 0xfac371829b04fe 0x23140e185488957 0x23a412b860a8a93) (w 0x16bc07e81590b2e 0xf442ea810b0232 0x128c1af84a706da 0x7040df864107d6)) (q (w 0x514469436d91aa 0x148c45582890b2e 0x116c2ea84870ad6 0x173c1b684e109b2) (w 0x174c32083eb080e 0x7040df81f70a92 0x18320e0c8d50386 0x1cf42b485cf0c96)))) (q (q (q (w 0x42c08c84870b5e 0xe4c1fc87e708b6 0x174c32081f70382 0x16ea0e0c8d50a92) (w 0x173c3b1815909ea 0x1aec2d7873d089a 0x3fc085810d0232 0x138c1fc87e706b6)) (q (w 0x174c32080930b96 0x12ac0e088d50a92 0xfac371829b0d9a 0x160c0f2852c86db) (w 0x7cc009806f01ee 0x13d42dd81a1003a 0x16bc1b78159069e 0x3fc329810b0236))) (q (q (w 0x7ec194401d8c82 0x7ac04d85bb00aa 0x1134028800b004e 0xf4c1b0835105ae) (w 0x116c26e801d0326 0x15242e9864107d6 0x2642c1401d91aa 0x564340875100aa)) (q (w 0x42c08f82d70b5e 0xd7c1e886bb01fe 0x172c271801d09c2 0x15242e986410126) (w 0xa6c36681c111aa 0xdb420385cf0dc6 0x16ea00ec3eb0956 0x116c22688971132))))))) (q (q (q (q (q (q (w 0xd7c1a884e10016 0x51408c819307a6 0xdb420385cf003a 0x23542a485d30382) (w 0x1b8c14d84e30c82 0x24c2e586cd07d6 0x19b4194401d8956 0x186416b85cb0632)) (q (w 0x116c0fb83eb0d76 0x7ba049c45f0ba6 0x174204cc06f0342 0x86c14e82a3083e) (w 0x6dc2e785cb0632 0x112c22486f90b9a 0xd3c33282d705c2 0x64c1e9834906b6))) (q (q (w 0x26e22f85d307d6 0xcf42c180270139 0xa641fd80930a5a 0x165a049c5cb08be) (w 0x1c3c2e685d50dca 0x24c2e786d5076a 0xb841e6836f0726 0x194c07f829907d6)) (q (w 0x24e04d810b0b5e 0x165c05e802b01ed 0x173c0ac87550df6 0x102437c85cd036e) (w 0xf3c1a4835b069e 0x46408f85af0126 0x3fc329810b0236 0x19041f584dd0136)))) (q (q (q (w 0x3f42cb402b91aa 0x128c32e824d04ae 0x254411409386de 0x24c35285d3067a) (w 0xa642968583004e 0x5641fd86190b96 0xe4c29281b6804f 0xb5c2ea83fb004e)) (q (w 0x4942e740278d76 0x47c2d78837004e 0x194c085811b0232 0x1ddc46a864101fe) (w 0x9e14c83eb0056 0xac01388370325 0x3d2013c01d07d6 0x165c0e481c701ae))) (q (q (w 0x103c21e82b7084a 0x211c0d087190b86 0x16bc11281d108f2 0x46c08c85f50dc2) (w 0x3fc329810b021a 0xa6c23286f105be 0x9fc32088d5004e 0x761f5801d04fa)) (q (w 0xe440e883cd0dc1 0x10f42e180e7108e 0xa542e382af0b2e 0x1edc2e9402781fe) (w 0x172c46f84f50d22 0x1de421f859b0057 0x1b9c2e78159052e 0x3dc2cb40938b5e))))) (q (q (q (q (w 0xb5c1708092812b 0x3fc14b80270bea 0x10f42cb40278b5e 0x12cc07e80938b86) (w 0x13843bc84cb0992 0xbc2d78225004e 0x42c086811b0232 0xa5c13f80ff0ca6)) (q (w 0x190413e83eb003a 0x10f42e1402791aa 0x171c42380928137 0xa5400383550962) (w 0x10f404a4093852e 0x1b2c09185c30596 0x174c18c869100aa 0x14401a820b0bae))) (q (q (w 0x24c00580ad014e 0x10fc01585bb08f2 0xa542708779045a 0xb5c0c988d5052e) (w 0x9c1e982e10b96 0x1b9c2e781590252 0xd632083eb003a 0x99a04ac6cb0135)) (q (w 0x26e21e85c30966 0x165c01b83b910a1 0x24c00580ad0136 0x8b421f802b0b76) (w 0x51409084e10ef2 0x7414b8295006a 0xb5c0c988d50c82 0xfac01383d305c2)))) (q (q (q (w 0x29c07c402b8252 0x9c41d98355015a 0xa5c14a80370772 0x188c0984035887e) (w 0x146c35e84fb0446 0x54445380c104a2 0x27c31188228127 0x1e442e783550ba6)) (q (w 0x216c1c983bb075e 0x165c0a880930b86 0xa5c3bc843f006a 0x22ac326860c8137) (w 0x2762ea859711d2 0xa5400585c706a9 0x26c01540a7852e 0x2354320801d022e))) (q (q (w 0xb842e582d70326 0xae1f5802707a6 0x26e14b80350ef1 0x1fec2ce80e30045) (w 0xbc25882af074a 0xa5c14a800b06aa 0x934280875e805f 0x216c26b85cf0b86)) (q (w 0x97c33840f58cf6 0xeec3c885cf0ba6 0x21bc2dd80f50726 0x185207ac43f0b2e) (w 0x173c15185d70862 0x13422981e902e2 0x4f433d85d10b86 0x12bc25986b709da)))))) (q (q (q (q (q (w 0x173407a84e30992 0x1de40178353015a 0x9ec14b827f09c2 0xb842e583490c82) (w 0x16bc04d859707a6 0x235401381930056 0x1b9a013c3eb003a 0x11dc2fb402b8302)) (q (w 0x12d4483402f85c2 0x26e26e8026809b 0x3d614a83f10a69 0x7fc129824f0369) (w 0x1cfc3908289050e 0x172c34785390a36 0xb5c17084ff09f6 0x3d42e685f50e62))) (q (q (w 0x46c08c86490b86 0xb0414b80ff0ca6 0xac2e7815911aa 0x174207ac64107d6) (w 0x10a4215829d0346 0x3f618c87bd0e3a 0x7ac22083430bcd 0xabc25a81ed0046)) (q (w 0x2c05381a101ae 0x3f41c981b706a6 0x17542e588970b76 0xb84226844b0892) (w 0x64c1e9803505ae 0xac2e7815901ea 0xfac32088d5006e 0x117c2e9845b003a)))) (q (q (q (w 0xbb41ee402b804e 0x23a42af809d094a 0x95c143851d0c06 0x2762cb81510baa) (w 0x160c20382031035 0x173c37381830752 0xa1c28f868f013a 0x45c37b85d504ae)) (q (w 0x2762cb81510582 0x1b2c37e80930b85 0x237c28d85bb09f6 0x4a42fc828900aa) (w 0x252049c5cb02a2 0x170a04ac0550c46 0x229c21f839310b6 0x150428d85d506ea))) (q (q (w 0x4c427e84fb05f2 0x27c0c98349012a 0x16ec04c800b0ca6 0x160c04981f703f6) (w 0x113422485cb0c02 0x17342fa88a105c2 0x190446a8151013a 0x7414b83eb022e)) (q (w 0x9c22f85d308b6 0xac2cb81290136 0x24e0b986e68057 0x1542c182030651) (w 0x4ea04ac6c300e6 0x51412f805510f2 0x16ec0fd88970652 0x24c2e78319012a))))) (q (q (q (q (w 0x172c13d864111aa 0xb5c170844d0892 0xac2d7810b102e 0x9c22d845f0ba6) (w 0x114a00ec3eb003a 0x15da013c4e30d6e 0x1d7a015c4990942 0x181c28d84a10cc6)) (q (w 0x15c34540958e8e 0x15742ba841480af 0x26e16f86e08133 0x167c2da81510d59) (w 0xbc408e40918122 0x10c43ca85ee813b 0x29e05785ba813f 0x2be1cc80c506ed))) (q (q (w 0x17bc2df868b0b69 0x16bc450805681eb 0x183a02bc80d0b06 0xe5c1ff40fd872e) (w 0x45e331878a821b 0x46e14b834f0ff1 0x187208ec1a90b75 0x10240778365069a)) (q (w 0x171c014818e823f 0x1674292834f0536 0x80c3a587448053 0x48e23883088243) (w 0x5e4092c3e30811 0x1ae03580848277 0x16ec2be82830a11 0x16c40a48584810b)))) (q (q (q (w 0x1f7a0a4c5a70b56 0xfa4234418188fe 0x64e0038264831f 0x17820d1c47d0b21) (w 0x11ec27c41b58972 0x72614a85c68383 0x23ea0e8c2df08ad 0x11dc14741eb88ee)) (q (w 0x16002806a83df 0x1c22035c237091d 0xc7409041ff852e 0x86e33a86808243) (w 0x1682055c4bd0155 0x974168422582aa 0x8de1d584ac845b 0x4820ffc29903fd))) (q (q (w 0x10141a6412182aa 0xc01d8200849f 0xee08586968007 0x4c2100c3970ae1) (w 0x1f141864251861e 0x614204425d8bee 0x98c259842e830b 0x8aa132c1970042)) (q (w 0x15a115c02104ee 0x67c42d85bb0756 0x8ac0cc819b037a 0x9e40a2817f031a) (w 0xefc131829104ee 0x8b444d40578042 0x15e02b802104ca 0x9dc13c87130331)))))))) (q (q (q (q (q (q (q (w 0x66421980a700ae 0x98c259827704f2 0x8425987870042 0x10c02387aa8043) (w 0x15e12f85ce808f 0x29e47386690b3d 0x17520cfc1c704e9 0xdaa0e3c59704ae)) (q (w 0x1a842e141cd839a 0x8b612b86088457 0xdca131c2551181 0x76422c42658546) (w 0x3142cb41d988a2 0x99e1c983b906ee 0x8bc0cc826f0501 0x14e42de85d284df))) (q (q (w 0x1a941da85430b9e 0x1adc271871904ce 0x172c15182d70b86 0x12cc25885cd05c2) (w 0x97a138c4af0ba2 0x1c34243814504e6 0x150c18c80c50d1e 0xee413385cf0b2e)) (q (w 0x1c641c985d3076a 0x114422f845b0b86 0xa8c35b84e304e2 0x174425984b10b9a) (w 0xf042fa425f895e 0x12bc27187ad057a 0x1722133c2710962 0xc6430a827384ee)))) (q (q (q (w 0xed41dc85cf0b2e 0x117c2e187190ba6 0x12c42e682a308a2 0x76425785d10966) (w 0x1adc13385cb04be 0x5aa0ecc4e304e2 0x18c02f82eb085a 0x1cfc132849d0e5a)) (q (w 0x21bc2e885bb0f4a 0xc640ec83930f3a 0x1a3c2a586630af2 0x17e01085c90a9e) (w 0x1240eb801d0501 0xfa437886e10d82 0x21da031c2df08ca 0xe4c1fd805f00ae))) (q (q (w 0x18c1dc83a50b9a 0x173c35285d30042 0x17e0108063076a 0x15c06280950b35) (w 0x17342e785d30b2e 0xe941da86a50772 0x170c0ec85c900c6 0x1e742e8406380be)) (q (w 0x174c18c870d0546 0x1cdc00e40958432 0x11941d2401d87d6 0xd6c02485f50dc2) (w 0x5ae17383cf07a6 0xb7c23287410dc1 0x3140af809484bf 0xe941dc85cd0b2e))))) (q (q (q (q (w 0x18c02f85c30726 0x97a02fc01d0b52 0x173a031c3e902d6 0x21bc03183b500be) (w 0x21bc031405f83b2 0x172c3d682c50536 0x97a02fc1d900be 0x1b8c378804910de)) (q (w 0xb7c23286e107d2 0x25602f863480c7 0x742d4816504e5 0x75417087b882d7) (w 0x138c0cb805f0b96 0x1a120eac095095e 0x36414441d98876 0xde206cc51b0a96))) (q (q (w 0x36433185570826 0x18542cb80f9017a 0xb0416985a90b92 0x7642e984430632) (w 0x136421481d50546 0x5ac13b8235045e 0x12a41138197003a 0x1adc02f81df0b86)) (q (w 0x12c42e684af0ba2 0x122c44740d9812a 0x3642e783e3045e 0x65c2548095095e) (w 0x1dac2e6409580be 0x140c2d783410b2e 0x5fc0c6818b0962 0x120c14084d50ad6)))) (q (q (q (w 0x129c22d846704de 0xc4c166829b0eee 0xf8c2048407028a 0x25400e806300be) (w 0xbda06cc4290ba6 0xcf41a381eb077a 0xba42bc879e82d7 0x15443ac83950ac6)) (q (w 0xa8c18c87bd0e42 0x5140b5801b0b96 0x12c42e882910b9a 0x6f40e184e30d6e) (w 0x66414084d50872 0x129c22d846704de 0xa6c33a877706ae 0x25400e806300be))) (q (q (w 0x3642e784290ba6 0x138c0eb84528037 0x9a4477416b88ce 0x6742a585c307fa) (w 0x173439f84ef0af2 0xf5c16b83c90712 0x75c38284d50dc2 0x6f618c846700be)) (q (w 0x17142d785b30109 0x9e40ee80e30052 0x18141a9800b03b6 0x67427785cd0d12) (w 0xb5c173850d0b86 0x10a42e9801d0dc2 0x119c2e585d10b9e 0x103c0cc883d0b76)))))) (q (q (q (q (q (w 0x16c04b85828053 0x75c014408580aa 0x16ec0b581bd099a 0x1bcc0cc85cb107a) (w 0xb1c21f840f0ba2 0x173c00d8437059a 0x18c02f842901b2 0x232a00dc5d3012a)) (q (w 0x31439c402982ca 0x16a401485c881b3 0xf8c2e783d7003a 0x2540eb81988053) (w 0x1604042850a82d7 0x20d40ed81dd013e 0xa411984070d3e 0x6c2e9801d00be))) (q (q (w 0x16ec2e885c30b96 0xb24161840f107a 0xafc00383550b9a 0x1d5c0b586e105c2) (w 0x6642338777052e 0x66413c8063012a 0x14e41814029812a 0x37412085af0a26)) (q (w 0x2c1a9838d017a 0x17c14e8029055e 0xb9c16b80630eee 0x5ac37082e10b96) (w 0x20f42dd819d08ce 0x170c04a8199081e 0x8ca014c7570ba2 0xd4c005827901ae)))) (q (q (q (w 0x36a042c38f0712 0x1cfc17e85cf0626 0xb842e582a305ae 0x8f424f841881b7) (w 0x14f429b85170ab2 0xa404285cd01b6 0x174441e85bb033a 0x17c2e18757081e)) (q (w 0x172c173801b0ba6 0x119c0b586e105c2 0xa612680950332 0x2a042c2850b91) (w 0x36c2e68087036a 0x146c2bc879d0ba2 0x8443785bb010a 0x1ddc2e9805f0052))) (q (q (w 0x5ac37082e700c6 0x93404a819908ce 0x119c0b5802709ae 0x6c04a805f0332) (w 0x740ca826e804f 0xdc0514029804e 0x36442a8597028a 0x15e418c82a30a96)) (q (w 0x114417080db0b96 0xf5c1f184db0b9e 0x4cc2d74085803a 0x8e40a2873101f2) (w 0xdc1e880a301fe 0x14f4281801d006a 0xa6c04285f501b6 0x170c27186b700c6))))) (q (q (q (q (w 0x129c04a802710b6 0x173425785d109b2 0x6c01484d70962 0x16ea01ac05f0ba6) (w 0x172401187470342 0x4cc09a863711c2 0x160c2fd85af0222 0xf440a282cf0586)) (q (w 0xd243738407066e 0x31405783790b9e 0x140c2a080350b2e 0x14f429b82a30a46) (w 0x17d417080db0b96 0x17442e6829b010a 0x12bc35b84b1094e 0xa426b84d909c6))) (q (q (w 0x6c013885b0b86 0x254031805f0ba6 0x1ddc36b877e8037 0x6c10c846d08be) (w 0x6e031801d012a 0x16b42ec81610b11 0xc642e9402781a2 0x21dc33b82648053)) (q (w 0xde0c588b8806b 0xcb4198833b03fd 0x17e3a688750daa 0x21621586210f49) (w 0x21e02d81fd0a15 0x25607d823101ed 0xf82051c14b0515 0x5b42c740af841a)))) (q (q (q (w 0x1c3c09d40d18be2 0x36e23b888081b3 0xa6a07cc18f0d49 0x1162099c7ad058a) (w 0xfbc36d41358e02 0x23142a4821c8277 0x6860f0816e82d7 0x6f622881cb08b1)) (q (w 0x2420c0c2e50301 0x70e010814509a6 0x840a284d30c55 0x756259875a8397) (w 0x18a419282f50fed 0x51401280710566 0x76606a84b90db2 0x13a05ac25b0169))) (q (q (w 0xaac1e1404f83b6 0x19240188023016e 0x2d40278199034a 0x940ec84d30162) (w 0x840a281cb00e2 0x22c2011c0d503aa 0xc8c393403188fe 0x4da027c47105c2)) (q (w 0xc42dd407183f6 0x1a3c244807103ee 0x70a018c4030a9e 0x5142b640238046) (w 0x80c270865908b6 0x18642c1835f0f5a 0xc4c1f1832d0642 0x10ac0d785d080e3))))))) (q (q (q (q (q (q (w 0x6dc40c803110fa 0x175402785d3000e 0xb8401085c903aa 0x8e2e78023003a) (w 0x18cc103807f10f9 0x12e407382b30fae 0x172400e80710046 0x13c01083130ba6)) (q (w 0x11dc459402388ee 0x19bc2dd40238046 0x1a0c0cd85550406 0xb3438183fd0b06) (w 0x1bcc2e98313064a 0x12dc15481b70246 0xb140558055060e 0xf8c33a85cf005e))) (q (q (w 0x2c3f083d707ce 0x17542e4847705c2 0x8e00d80230042 0xc605680a90a51) (w 0x8e01186b903dd 0x1b82027c0e110f9 0x80c278407188c6 0x158205bc42b016b)) (q (w 0xac421240e185de 0x69606985fe826f 0x4fe09f85050d8d 0x17320e1c17d0bf9) (w 0x60c02f41cb8ebe 0x1ea412a871e80bf 0xae442541838182 0x133c0e281b90846)))) (q (q (q (w 0x85c27282910976 0xd2c0cc84490896 0x1b541ad8277079e 0x10242b284e10682) (w 0x47c07786e70f36 0xf8c00e806304f2 0xbda077c0210036 0x18e417f411f83de)) (q (w 0xf541e882d707ae 0x152c46683ce8373 0x4bc34884fb05ae 0x5aa0e2c1b901fe) (w 0x113c246416b8c5a 0xc5c34a84e5060a 0x2040e082b5035a 0x11cc3f141c188f2))) (q (q (w 0x766124856483ab 0x2aa0eec2290ce5 0xb620efc1a90356 0x141c15280110002) (w 0x74c29f879f09ee 0x10041cf839d07b6 0x15e4347864b0806 0xc6428d851f0a42)) (q (w 0xacc04083108003 0x17ea008c47905c2 0xc0964081829e 0x1e441fc83c48007) (w 0x19f400541d388be 0x7ae44f8067086a 0xf420fec0c10b2d 0x74437841ff87c6))))) (q (q (q (q (w 0x21e18e808683a3 0x4ac080829f0a55 0x5442bd406180c2 0x5542c9412b8afe) (w 0x160a095c12b02ce 0x172c0cc805b042e 0x5ec2c1415184f2 0x5562e588df00b6)) (q (w 0xbca0b3c083067d 0x121a10bc11106a6 0x8762dc85b50c2e 0xf1a0c5c18b03f9) (w 0xfa42fa4227852a 0x1652114c29905be 0x2e2117c17f02f2 0x14205cc29b05f6))) (q (q (w 0xe8c1b380eb0116 0x1f9409e80b90532 0x42c1f280930816 0x20ec0b7405182e6) (w 0x1392045c01b081e 0x12440eb84530836 0x76c045846f08d6 0x34606885de8117)) (q (w 0x17242e7816d0b05 0x16a40b285ce81d7 0x1cec261410b8b92 0x51c2cb416584a6) (w 0x76e47385b4828f 0x173c1f5815f0b51 0x160a118c59707c6 0x173a0b1c5a902c6)))) (q (q (q (w 0xf8c2d785a9029a 0x8d641a800a8467 0x66211cc1e10b02 0x20bc09f423d90e6) (w 0xc4c241424182ee 0x96e326828a8493 0x2b400b80790015 0x97e185840680f3)) (q (w 0x3b400b801f0ee5 0x872076c023015a 0x140c3478131112a 0x3d420085550a9e) (w 0x116c0cd83eb03c6 0xf4c22a870307ae 0x114023840f0b76 0x11dc0f781810086))) (q (q (w 0xc4c3b9805505c2 0x48c192800b0de6 0x1dcc17086f3002e 0xe1405680bd069e) (w 0x97a022c0ed0706 0x2a023c34f0642 0xe0c3b980ad002e 0xd3c190401781da)) (q (w 0x3d423b800481eb 0x3b402280170706 0x1403d8046800b 0xdf41c18045002e) (w 0x1e406d400581da 0x4e43b94017800a 0x2a022c017000a 0x5c0898045003e)))))) (q (q (q (q (q (w 0x187a002c005015a 0x13200bc37f074e 0x592022c743000a 0x175c21483f71176) (w 0x48a023c45f0922 0xb8402282b10f5a 0xbe01786ba809b 0xa5c1f18791065d)) (q (w 0x1141e0865a80f3 0x165c0c485ce80f7 0x16bc01e839b0632 0x140c18a80ff10d6) (w 0x156c2a2853b0aba 0x155c2b188b50b06 0x10ac0cd82a3082e 0x16ba01ec01b0baa))) (q (q (w 0x70c2cb83490186 0x6c2ea818903fe 0x6dc34680fc81db 0x160c01e80ed0b9e) (w 0x15142b1856f116a 0xa8c20b855b0aae 0x64c2ea85cd0856 0x2c00d85cb0b92)) (q (w 0x3a4010819b0352 0x117201ec411081e 0x173a01ac035092e 0x6c20884810082) (w 0x20cc047822081db 0x1de422681f503da 0x2b41a880b30486 0xf8c0ff863d0fc2)))) (q (q (q (w 0x84240800b01da 0x1134081408f8036 0x1b141aa84e106ba 0x7fc43783d30972) (w 0x2b6003847907c6 0xd618c842b0069 0x42c2d780770ddd 0x6dc01a814502b2)) (q (w 0x6c2ea85c90b9e 0xc7405a40b38b9a 0x160c21381c701eb 0x13c43e862f01b2) (w 0x1c05980ad003a 0x17242e5803d0902 0x104420787190042 0x6c2ea842b08f2))) (q (q (w 0xda42cb404f848e 0x16bc0a586870312 0x3fc32981110b52 0x13c005808f01da) (w 0x20f412385cd0546 0x6c2e585c90baa 0x103c07484790042 0x8c2e9803d0822)) (q (w 0xc4c348403d8ba2 0x22140f9849300aa 0x160c02c8710809f 0x13c2e682130546) (w 0x18fc22f82d7048e 0x6c2e585d1007a 0x23f423c8023081e 0xb5c0eb8070809f))))) (q (q (q (w 0xc4c33c86910332 0x175c1f084930cea 0x174c22f828903ee 0x4bc27d851b092a) (w 0x4a42e485cb11be 0x13c2dd80230042 0x1264287404f88ea 0x54c038c57107fe)) (q (w 0x1a6a047c2550182 0x1e3c20740ad88ee 0x2ce00d816f01f2 0x173c08580010ac1) (w 0x17242d4801b0baa 0x160c41a817d038e 0x5542e9805b0b92 0x16ec12c80b30b96))) (q (q (w 0x21ac00e801b06e2 0x16e02a8141103e 0x2ce2e882630b2d 0x7cc2c181ad09be) (w 0x8ac14581f70406 0x9842e184790b92 0xdc400e85a90002 0x442e5801b0baa)) (q (w 0x190c3fe80b281db 0x170c00d85d501da 0x2ce00885cb04c2 0x172418980b70ba1) (w 0x8bc203878f0b06 0xf8c11b817d0a66 0x6c2ea80b30b9e 0x2ce1308141028a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,794794079396658536124288073757),(1,5800984564835124148365597966745606),(2,14161666199),(8,118211392954503),(11,71939093122386155447443598),(13,249),(14,157),(16,1581239),(17,1695927),(19,1008911880117420065),(20,131947905556559),(21,544983387359043609),(23,115462614106254),(24,13892771987),(26,299615645461932316532146823200),(27,136354542919833),(28,213864340357195),(29,87421711753366),(30,131956831871151),(32,9150666050926625734753),(34,127008090284239),(35,596759036515781408549348237344),(37,96768768483467),(38,132506655056079),(39,1040432121384263706),(40,8302012214354667348120),(43,123158188458017),(45,968369588067811343),(47,123709487816849),(48,1967624014698570418168077723328527),(49,205),(51,87971601719435),(52,824246153520562329),(53,8117540287061850931334),(56,299610809352784938402857615382),(59,96217938935951),(60,16175079625),(61,1040453024387555530),(62,968370137890807943),(64,10551893411576533925905),(66,299615645461887276137289482254),(67,34155954825249060334985233),(69,1974445),(70,711654513233231905),(71,36573585126072380108824601),(72,1008911880251703329),(73,1013430875927601309),(74,7969808679346279465096),(76,15938531872421481742374),(77,15839371434),(78,14027432106),(79,1080987069696835665),(80,708186330525489717430808944659),(81,11806208971939439173661),(83,8264852999535111446559),(85,1035928528602734689),(86,968387732895285383),(87,132506654728361),(88,1008911880251736097),(89,64986219880866930138079345),(90,34155991687204313848086545),(92,4462655062553777987662172801679512),(95,8782892480194392264016174996783118),(97,12618117929806504124441),(99,68008017912041894759030815),(104,9150593972439249518625),(108,123708749635737),(109,13892796558),(112,279803768576604373966018437152),(116,15168037003),(117,123158188392481),(119,123708884132000),(120,557138306314228841378277933192),(122,34155991682700714220716049),(124,16644972761),(128,1841989291971141638),(130,14206428078128464511811598),(131,720663362091032723),(133,123158188490785),(134,12987052816778924843040),(139,1860050973440532502),(141,14430150810),(142,100616522227758),(143,15168299182),(144,34156139256653302219358225),(146,15101264032),(147,995394484165582994),(149,711652313672458273),(153,14564319436),(154,1112519964274278570),(155,9076843046386672459942),(157,1013424278790725789),(159,788217906391629970),(163,83565098557469),(164,864778000343892001),(168,7600927852064342925327),(171,1008893188151312417),(174,864778000343957537),(177,85771571437601),(179,554660311501097625746096128143),(180,1008911879848984609),(181,8892402614601413673104),(183,16175087790),(193,36572035410387666330664985),(194,1013430876934512797),(196,15100747921),(197,8301904116411758010391),(199,16644972749),(200,554655172496268449266531500182),(207,9150634504838647824564),(208,16175087663),(209,1040428282691068039),(210,968380033428308121),(211,1071983720075288745),(215,127005875232903),(216,61056435924611024069853206),(218,972895730502393991),(219,136354475982937),(220,63474287563835883835883534),(222,589327770461642793920592470030),(224,127007485976711),(225,1013406134097363089),(226,63472184558449734371762190),(227,136349642924089),(228,1108003719323263111),(229,12618536770069407916057),(230,71939572589096243238903976),(232,15168282796),(233,1117025213303406744),(234,1085463728604979342),(236,134156593774768),(237,8264852999535111446558),(238,8523229028602338467990),(239,824254950284402785),(241,1008893188419747873),(242,117657945514073),(243,1071953479478657070),(245,64985666478548018057191457),(247,15168299147),(252,1950094375933706257),(254,83566574952471),(255,15101214874),(256,36574286124867380379582496),(259,113812876869786),(260,869290946692645017),(266,132503232192657),(267,1040449722094108819),(268,16712081601),(269,63475984587728918539395086),(271,74962256293718160435437736),(274,34155069282441684479819793),(275,1117015867454496920),(276,1753293),(277,136352328237113),(278,299615645461932312132623532057),(280,14832304161),(281,121506639347745),(282,716156463190515850),(283,15101272279),(284,475417035532276995045563179055),(286,8781699616766715854990),(288,869290946021507225),(290,95668988543135),(291,14429905071),(292,1657439569421631592),(293,1108001519092154518),(295,123709622509777),(296,279803768244540444497489870862),(301,1589806406348177440),(302,8781717648759559110798),(304,118209782341767),(305,299615645461932311582196629529),(309,106115288629401),(321,1080959577744744497),(326,788217356233130129),(329,218258695880776),(365,123709421117645),(366,130857052004557),(401,16174948559),(403,34155991687194967395319822),(405,1013428676904624273),(408,123709286916241),(409,132505379938449),(410,1292586425275514912),(412,1085497268072161425),(417,1080987069898670224),(418,1008923428546789520),(433,1040432681274695830),(451,9113587888804125139090),(463,12987052816778052313120),(475,5030631862445675805811126671048840),(480,14832836817),(495,123709354033359),(496,132506654736553),(502,15101305032),(503,123709890822301),(504,119311441690777),(505,1013431426757615773),(507,14832697501),(526,1112498521582665895),(528,11806956639300933394464),(531,702645114417717281),(538,968361891486376071),(546,74962293218737005958398120),(560,16175087821),(578,13577348635934797389872),(589,931024605758134528723592339478),(607,111225640025567413313937456),(608,11437373169657520209951),(616,12987016787981905428497),(627,85772108046369),(628,3514649),(629,224851335921670),(632,34155991687204313848217632),(633,3514655),(637,3383583),(648,3449143),(651,3547447),(652,130857722667147),(657,3547457),(659,14765252747),(661,1837521980522823709),(663,1013416029702013078),(668,3481935),(671,213310893555784),(672,3449175),(674,3514711),(680,34156139369260889183739936),(681,238048629882912),(688,11806425149669892284448),(690,16376537308),(691,534854175943384603354314457224),(697,1040449725315760270),(700,3383631),(707,8265069192107898028065),(710,26296534905579585849786393),(717,2015278),(722,1117015867252736089),(731,123709554950301),(736,1040449725315334291),(747,16174882992),(750,1292580927314640918),(753,105564660375708),(754,10551893420373096783894),(756,1040432130981970062),(757,824246703410520199),(761,132506251927705),(765,10551893412126692392977),(766,788217906391629969),(769,3449209),(776,2892063),(777,279803768576604364068803043350),(780,14765670607),(781,15101247693),(786,932333094467477639),(787,12987016787981636935697),(789,1008911880251637793),(792,968374535870169230),(797,1040449725315334286),(798,123709823385754),(799,132507124908234),(801,15503909039),(802,968361891486449817),(803,968361891486441614),(805,3514721),(806,2892097),(807,1085491219751575712),(808,29319845686869884500394006),(810,87421711769734),(811,123709890896079),(812,123709555335328),(813,1040449725382910154),(815,136353804386393),(816,1085466477988216974),(817,3383639),(819,2547999),(821,106115020226720),(826,1810632),(828,16175038645),(829,123709554942109),(830,118208238706835),(831,100616052662419),(839,3481969),(841,9113777036141324779655),(844,118211661627592),(846,55616823422433217888854151),(847,990907377346904210),(849,7637726759670443630735),(851,13872496542762075086873),(852,132507124908239),(853,932333094467453063),(855,596759038729692485308101558416),(856,9150670558927454077101),(857,16175087786),(858,124258706907275),(863,9113659960145414250638),(864,15839494325),(868,65289410679054060817121415),(871,123709890961623),(872,9076770979996205539475),(873,87421241942158),(874,123709622509772),(875,105565197312156),(878,609134509523300706304889806998),(879,29319698112917294823981070),(884,136355281338585),(888,1679514),(889,13960339654),(890,12986944727638752886809),(895,1013430876196315281),(896,16577749207),(897,9076870067984033980582),(899,16926990841650492131688462),(901,132506654875817),(903,123709622419609),(906,15503843511),(908,15973761229),(920,10551929453568162258970),(932,100615985488010),(935,4888650045273050160963861810184224),(937,14764630043),(941,2015439),(944,1657454962584387664),(946,26599578134321574636158998),(947,15973802167),(948,16175128759),(951,15532703502796717482006),(953,13893157006),(954,14765654223),(956,136355281338580),(958,1085498367919333575),(960,116009685147786),(961,136355616882900),(963,2015473),(966,1892567),(972,1085491220020125856),(973,136354543075528),(974,2040039),(977,1107986124788383890),(985,8781690624962771632329),(986,1581224),(991,12987052816778589241376),(995,34155991763780352463994912),(997,824246703410593939),(999,16712057047),(1002,824246703410585742),(1006,87421443268750),(1008,14765605011),(1013,29319698112943136232964110),(1014,869291496448450713),(1015,869287647553724561),(1020,14094499994),(1025,9076838535089926774950),(1026,968361341193633926),(1028,12322861933837510909966),(1030,131951059410991),(1031,130855441088621),(1034,116009148244110),(1036,117661301424274),(1039,87421510402063),(1040,13577312602188029493265),(1042,106114214731921),(1043,26296202859679909463449614),(1044,12322934001327489499150),(1045,788217906391597191),(1046,788217906391621767),(1047,87971601784979),(1048,972895730300797075),(1050,87421443252359),(1053,1117025214175502509),(1054,15168037037),(1056,36574175471427282584936465),(1058,16175136944),(1062,55617118610871343442477204),(1065,8781442908838773792903),(1070,132503567720617),(1071,13960339598),(1072,136349643120727),(1077,10671579270),(1079,2015407),(1081,1071984816164249742),(1083,12987016787981637378080),(1086,86871888846983),(1087,15101149331),(1092,824246703410618515),(1096,13872496542763753201720),(1102,16175194158),(1106,279803768724178316658479456278),(1115,16510754991),(1116,136354542649497),(1118,1441218405574565920),(1122,16174940336),(1123,130857722790027),(1126,1585388571379499040),(1131,98967926169768),(1132,85768416796703),(1135,113260301246479),(1139,711654513232846881),(1140,136349643186265),(1150,1892535),(1152,1040449725315760209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2392707,get4 s2392707 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2392707 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x198405bc3cb0d81 0x1e1c38086930c7e 0x11e405985d308be 0x15440f886b00b6) (w 0x2114439844480b7 0x172c02c85830426 0x1e34380863f05c2 0x6c02a845f0f0e)) (q (w 0xaec1c540b388f2 0x3b63bc86e9052e 0x19d41e082c30715 0x6ec1a9809701da) (w 0x82c42981f30016 0x20f4029878d0036 0x11441708063003a 0x3b6437870108f2))) (q (q (w 0xfc40f9841d0715 0x98c3e3859703ee 0xf8c1e482330b9e 0x3b40cc86c107ae) (w 0xb842e580590b06 0x11e400e805508a2 0x20f412385c300c6 0x1744215886f0e02)) (q (w 0x174c00d85d50f1a 0x3b602d85af0166 0xf5c11985510b9d 0xf4c04b833101fb) (w 0x21f400a85cb0236 0x7cc22681b3015a 0x10ac23c801d03e2 0x116c00d85d50ba2)))) (q (q (q (w 0x15ac29180a2802b 0x83c24285c90456 0x17542d7801503ee 0x174400e85a90036) (w 0x1afc188401588b6 0x21fc07e409785c2 0x7c4005844d0fc2 0x160c00a820b10a6)) (q (w 0x116c04b85cb00b2 0x20f4215805301da 0x1e3403187010ba2 0x175402a824710de) (w 0x174c23c801d0036 0x5602d85af0166 0x14e1e987e10229 0xb8408f8573081d))) (q (q (w 0x28e02a85bb11be 0x23a00ac05b002a 0xf5c2e7808f8742 0x7fc2e185af0b2e) (w 0x37c06e80cd07a2 0x175400583530152 0x2b600a80a98036 0x26a059c34f0661)) (q (w 0xcc4203409b88ca 0x13ac1118182819b 0x14ac04740df8202 0xf8c11b80cc81db) (w 0xb0406f80ed0b9e 0x16402e829b0b06 0x172c2d4811b0de2 0x21f42e185af0b2e))))) (q (q (q (q (w 0x1dcc00d85d5003a 0x39c071801f01ae 0x15400a80ad001a 0x101c059869e801b) (w 0x5600483e3046e 0x11e40e7813510dd 0x7e00682e70146 0x9542e788e900e1)) (q (w 0xf5c1f182310b86 0x149c31880bd0b2e 0x7c089805b01a6 0x3402a801b0baa) (w 0x7e0ca81cc801b 0x16642c2814f0b61 0x96c268405b8256 0x1bfc36a405d82da))) (q (q (w 0x904416886a80e3 0x8fc333812c8147 0x2ce0b885fc815b 0x4da053c129014d) (w 0x29c0ed40cd896a 0x7e23c801e814f 0x1cc206fc4e30f45 0x7ba073c0c90bba)) (q (w 0xf4c03d80ed881e 0xb8c004881905c6 0x53432c85ce81fb 0x12404d85a90266) (w 0x16bc07e810f028a 0x16ba04dc0fd0226 0x173a080c0fd0226 0x18641ef83d70ca2)))) (q (q (q (w 0x3fc06480e70692 0xc341898311053a 0x15cc2e681010136 0xb8c024845504ba) (w 0x3b423d80fd0086 0x612024c0230b86 0x94c24d409b87ca 0x1be03781d481cf)) (q (w 0xa076c3e30cf1 0x3cc0508377001e 0x145427484f30a8a 0xa32001c0c10982) (w 0xc640e2400f8196 0x32e1cb83348143 0x85a079c1cf118d 0x30405640dd81ba))) (q (q (w 0x7741b140ad84aa 0x35c012809481fb 0x40e46c85ae8203 0x7aa087c27b11cd) (w 0x173c0a2810f04f6 0x51421a886a821f 0x48c402852e8247 0x19c0a28435021e)) (q (w 0x56c2d44123828a 0x48e09185970b06 0x48c04d802100a1 0x17c0874051821e) (w 0x43e1d4832a8137 0x5141f680710811 0x14404d80a7021e 0x55c1fa808c80e3)))))) (q (q (q (q (q (w 0x102a046c05100e2 0x23404dc409049e 0x514028807102ae 0x1c61d6812480a3) (w 0x142046c14500a2 0x9e40cc81450fde 0x5c02240a784ee 0xab414d40178c76)) (q (w 0x29c13d81e2821f 0x9b4426408d811a 0x29605281990fda 0x191c02186250015) (w 0x9ec34e40a7834a 0x29c044826b0332 0x191c02180d3014a 0x9dc13c80a7834a))) (q (q (w 0x48e0a28051011a 0x48c13c82090331 0x48e0a2805104ee 0x10d413c80a50015) (w 0x10c06982770246 0x2340d281450c8e 0xeb4078404380a2 0x9c071803a80a3)) (q (w 0x3aa01dc04300da 0x4c03680510086 0x1460a280e3027a 0x14404a83ad0075) (w 0x4e00980e3028a 0x176c2c5816d0bd9 0x51400981408077 0x8c404d401381c6)))) (q (q (q (w 0x1b40218169028a 0x38c0a281410026 0xb54258819e8027 0x724157810101f6) (w 0xfdc01283b1036a 0x244058862b01ae 0x1460098043028a 0x51402886cf0819)) (q (w 0x1440a2840a80a3 0x23600e80b080a3 0x146021801300a2 0x26e0ae805f00b5) (w 0x5241d683ef0811 0x10c0a2805b0c56 0x14602882cf0026 0x94048805f02b9))) (q (q (w 0x96009804300a2 0x14600980430135 0x7cc0fa81bf11ad 0x1441d685b680b7) (w 0x49c204405f828a 0xeb404a80f700be 0x1c0a2805101ae 0x10c009808d004a)) (q (w 0x4c43581fe8027 0x146009886a804b 0x51433e80130015 0x1914033842680bf) (w 0x161202fc14500be 0x19142cb815b00ce 0x10c02f85ab0016 0x4e0a2867d0026))))) (q (q (q (q (w 0xf9404980b90275 0xd3c02880130c8a 0x16ba009c145004a 0x16ea012c5a90296) (w 0x7408540518426 0x4e009804300bf 0x9600e80250b91 0x502009c0430026)) (q (w 0x152a002c083000a 0x10e37a8201022e 0xc05680610e0d 0x16bc015808f04aa) (w 0xe2e785cb0b86 0xdd2030c3130e9d 0x180c288854101ce 0x84102801e811b))) (q (q (w 0x23e0d3821e803f 0x17ea02dc05b06c5 0x16a048c31b0196 0x17ea02dc1ab01fa) (w 0x24e28d858309f6 0x2561c98045036d 0x1b7a04dc44f0bd1 0x11400b839300aa)) (q (w 0x11f402d401788f6 0x2961af87f880b7 0x63c2eb829b03b2 0x10041eb87788163) (w 0x160c0b5831b068a 0x2e622f85cb0b9e 0x66432588cd0cf1 0x22f4057808b0a42)))) (q (q (q (w 0x148432580b88197 0x160c18d88bd0196 0x172c2ea85c30b9e 0x662065c76908ea) (w 0x19d433c821507c2 0x34e22f808b0672 0x192c3df40cb8196 0x1084000c5210002)) (q (w 0xc642ea801d0b52 0x35e2e985cb0b9e 0x22f4000c3190001 0x35c2e1801d0b52) (w 0x174c2e585cf0baa 0x26c04740cb8196 0x11d402a80650b76 0xb5c29e882880cb))) (q (q (w 0x237c0fd81bd0aa6 0x32a047c3190252 0x19d43ba409b8e2a 0x32404640d78646) (w 0xe5c086854d0b86 0xb841eb807b0b9a 0x39e00e805281c7 0x124170812901c6)) (q (w 0x32c04d85d50b9e 0x3fc00b409b8b92 0x196c1d882070626 0x5e17080450562) (w 0xf8c1e980ff009d 0x159407f80a48197 0xf8c02780790f06 0x32c04d40a58136))))))) (q (q (q (q (q (q (w 0x165c38784068197 0x151c17f80c30626 0xd240fd85530a7a 0x3fc43783d10b76) (w 0x174c03283e3009e 0x175430d84b70b96 0x26c3c685cd014a 0x24a027c0cb05ae)) (q (w 0x170c06488bd01a6 0x1e342ea85cd0b96 0x1e043814065809e 0xf4436e879b05ce) (w 0x12d423a811b07a6 0x160a049c237080e 0x146400a845b0242 0x1b4200ac0ff0252))) (q (q (w 0x540298115079a 0x8dc20480c70126 0xf8c25a812908ea 0x26c2e585d30b86) (w 0x2b200ac04f00ca 0x165c3b2802b0ea6 0x160c064818910c2 0x8ac06483e3044a)) (q (w 0x17342e585d30b86 0x13c03285d5002a 0x46402940158136 0xb841f1865907a6) (w 0x195c3d9404f8092 0xb8402480e707da 0x4a404d8475002a 0x4a401240158b92)))) (q (q (q (w 0x168a00ac015004b 0x16ec0fd82830312 0x16418d87ea80cb 0x1bc25c8583036e) (w 0x170c05581df10de 0xb5c2e585d50b9e 0x117c0b7846d08a2 0xa02037c015081e)) (q (w 0xccc1e5887d00d6 0x117c46280b10d5e 0x2022035c0f908da 0x1ac109858300b2) (w 0x22f428d8579003a 0x4a42e585d50b9e 0x3cc037808b03a2 0x117c22882d702de))) (q (q (w 0x1ae00a840f08da 0x11c400a840f0d51 0x984020406b80d6 0x23c0cd80de8083) (w 0x35446f81fb064e 0xf405585bb000e 0x165c215840f0252 0x17442e58319045a)) (q (w 0x22f42e140078ba6 0x742d48001000e 0x1ac2e985d50b96 0x80c02e4007802a) (w 0xf9c12e80750b06 0x8c029822b07ae 0x1241708451003a 0x174c0038477023e))))) (q (q (q (q (w 0x540358129081e 0x116c12440078b9e 0x13e099804e80bb 0x11b436b86b10501) (w 0x174203406b81da 0x131c251839309c2 0x147c301868f1122 0x17621582870a3a)) (q (w 0x160c0fc856b1041 0xf40c485bb00ca 0x17411581c704ae 0x172c03585d30856) (w 0x17441f18063009e 0x5409485d5003a 0x2d2003c5c9000e 0x11c2f1403d863e))) (q (q (w 0x22c22f8213088a 0xc4c3ba404788f2 0x17608687bf07ae 0x19609680ff0361) (w 0x172a003c025000d 0xa8414940258052 0xb6429c85310602 0xa6098825109fe)) (q (w 0x1aba037c01b000d 0x160a03ac45f0e32 0x164047c63d031a 0x954056882701fe) (w 0xf8c01b85970056 0x1e342e685d50b96 0x16600d80210b86 0x24e0c382090f69)))) (q (q (q (w 0x43a04dc0590b9d 0xfc41c6838f069e 0x173425a859700c6 0x29605e80c90182) (w 0xc2cb80930b05 0x190c2e681b70122 0xe2ea81290042 0x9418d80d30b05)) (q (w 0x14fc01c80528123 0xf5c1ed83d905ae 0xe7c048840105fe 0x13fc27d85390a96) (w 0xc2dd85e511be 0x2942ea801d0b52 0x172c02c81290136 0xe01085c30036))) (q (q (w 0x14c04e81950d45 0x4cc223820700f6 0x200c02682e10de6 0x17040058019019a) (w 0x114158863b0092 0x2f406485cd096a 0x173a00cc0030252 0x89a01cc045046e)) (q (w 0xe41fd8133002e 0x13a00bc003008a 0x19201cc5cf05b6 0xb8402e80458c22) (w 0xe202cc5d5036e 0xe600b80030252 0x173401c83fb00b1 0x6c0018019002e)))))) (q (q (q (q (q (w 0x112001c0210b86 0x5e170805d072e 0x173c00cc01d0205 0x51a01cc0030252) (w 0x11600e85a9006e 0xe00d80390006 0x8410c84bb10dd 0x4cc15388308073)) (q (w 0x4416e86750016 0x7435a82e100a6 0x1734029c479081e 0xc09480bd0192) (w 0x2a202cc0210b86 0x5c2e680530022 0x1754094840f0d6a 0xc2e780590036))) (q (q (w 0x65c1a183b68023 0x1b242b380bb030e 0xa6c005802d04d6 0xdec1a9834f0702) (w 0x3a405081d110de 0x7c207801d001a 0x442e582630b2e 0x174400d85d50ba6)) (q (w 0x173405e85cf0006 0x5e01085c30192 0xb5c347876108a1 0x34098825109fe) (w 0x84207886f0976 0x442e584790b9e 0x175400185d10856 0x4401280170036)))) (q (q (q (w 0x159a00bc5d30b9e 0x203414d81870066 0xc9c1f88353069e 0x172c01280630142) (w 0x103c00e800d023e 0x17542e9842b0b9e 0x5c2dd819d0036 0x173405e80030ba2)) (q (w 0x170c06085970192 0x103c08f401f8042 0xba401f8028805b 0x184c082825106b2) (w 0x172c01288df114a 0x173c094801f005a 0x5c2dd819d0ba6 0xc2e880210b86))) (q (q (w 0x5e2e781290032 0x4600180110059 0x84403a88250889 0x6c207845f02de) (w 0xc4c3f5401f88da 0x84400682d7118a 0x5bc01c863f11d2 0x6c2e7840f003e)) (q (w 0xc00885cb08da 0x173c0948019002e 0x62c03885cc8023 0x170c00880c903fa) (w 0x18c02740178042 0x23a00cc0110252 0x13f4096808101fe 0xdc2cb82550ede))))) (q (q (q (q (w 0x842e1801107c6 0x172c00b801b0baa 0x6c2ea842b0032 0x5e00185d10ba6) (w 0xc4c2e5800d0435 0x101c02780390d32 0x18c0b7807901f2 0xc094840f07c6)) (q (w 0xe00d80170022 0x6c00180450021 0x172c04385828007 0x20c01740118ba2) (w 0x4f2002c2e1000a 0x1dca00bc1110062 0x1894355807f070e 0x843ad80170016))) (q (q (w 0xc2d740178092 0x1bca00cc0170007 0xc8c06b845f0efa 0x19ac42e8198803f) (w 0xa60b782110522 0x16ec00880a70b99 0x9dc0cc8209104a 0x175413c82630b2e)) (q (w 0x6c2e585d10ba6 0x462e780190006 0x103c008808b0051 0x4f4415886a8023) (w 0x1a9c05185968053 0xa405e8375092e 0xb5c40784868053 0x15403682ff101a)))) (q (q (q (w 0xb609e814110d6 0x33c0a8886b0371 0x9342cb829104ee 0x128424b823f0d4e) (w 0xb405e83750692 0x180c01485bb048a 0x145c2bc86630d1e 0x15542a5854f0a9a)) (q (w 0x17540db809110ee 0x1e7400185cb0ba6 0x443c685cd08ea 0x1ed200cc5cf0032) (w 0xb9c40c40298e16 0x62004c0090226 0x21aa008c0110052 0x6633e813f00fa))) (q (q (w 0x4600880210b85 0xb60f287cf11d1 0x174424b878d0395 0x198c3018841098a) (w 0x17542a5854d04aa 0x160c01686270036 0x25a016c5d30b2e 0x103c25d811f0106)) (q (w 0x11dc016402f88ee 0x44001817b02ee 0x11d42e840318b9e 0x17542cb802d04c6) (w 0xc400d85cb0ba6 0x44001817b02ee 0x11840b3402d8b9e 0x23142eb8845047a)))))))) (q (q (q (q (q (q (w 0x11b40b7821104ee 0x5ec016808b081e 0xb401480110006 0x5e0bf80168023) (w 0x1e641f9864f07dd 0x5fc00b80ee8053 0xb60f08088802f 0x16ea018c20d0b75)) (q (w 0x20c2dd403380e6 0xe60f485ba806f 0x16ea01fc82d0b75 0x78408f40459076) (w 0x12e02585ba8093 0x16ea027c1910b75 0x68c2dd4053916e 0x1962fe85ba80b3))) (q (q (w 0x16ea036c1c10b75 0x190c2dd40718386 0x1e60ef85ba80e7 0x16ea03bc0770b75) (w 0x3cc2dd407b8166 0x3e00785ba80fb 0x16ea020c0410b75 0x2bc2dd4005800a)) (q (w 0x2060f080b880ff 0x16ea023c0470b75 0x642dd405b80b6 0x20e00985cc8033) (w 0x57c2cb882f0469 0x742e781630b52 0x4400981450012 0x5c01085c30006)))) (q (q (q (w 0x1c2d740038006 0x1242cd40078006 0x1c11d840f005e 0x5e00185c88023) (w 0x20d40ba886b00c9 0x158401e85970b06 0x16a4085800104c6 0x174c2e5842b003a)) (q (w 0x94c00185cf0ba2 0x17540088007002e 0x44236801e8023 0x15e40068808803f) (w 0x22f4023851b0b06 0xc2e785d50b96 0x4c236863f05ae 0x103c0d080530976))) (q (q (w 0x4400f80170476 0x4e02a81b88023 0x7e1cb80610f7d 0x74a010c107004d) (w 0x19ec0b980290be6 0x13c4189885e8053 0x174c2c1842b0406 0xdc002817d0ba2)) (q (w 0x5c1298011000e 0x8ec00c84ba800b 0x3d200cc0070b36 0x174c2e585830856) (w 0x640be802f8ba2 0x1c00b8253000a 0x148c04c40058022 0x6742e9842b0ac2))))) (q (q (q (q (w 0x142e8801704a6 0x14014806a800b 0x1600380110006 0x18c00e80d909cd) (w 0x1c00880170033 0x1600d85d5000a 0xfc2c1865500f5 0x172402b810b02da)) (q (w 0x460a280030b9e 0xdc06d806d10d5 0x1400180150b5e 0x2f41eb8042806f) (w 0x16942cb85cd07a2 0x3c06e8815009e 0x12c02c800b10d6 0x7dc10185830066))) (q (q (w 0x742d480010516 0x8ac2e985cb0b5e 0x542e785d50b92 0x8ec00280370006) (w 0xc00a85ae801f 0x1cc0024037800a 0x165c015858c807b 0x1724115822901b2)) (q (w 0x173400780030baa 0x3e01b823b007a 0xae0078011006d 0x5842c1886b00e1) (w 0x7427385a9007e 0x51401b80030b92 0x7a007c02b001e 0x1e3400fc5cd0c9a)))) (q (q (q (w 0x8ac23a845f117a 0x8ec2e785d50b92 0x440078003000a 0x3b40cc4011806e) (w 0x3c002808b00fe 0x24042e6400f8022 0x25402e82e10806 0x17542e780010b96)) (q (w 0x232008c5210c96 0x1e342e6865f018a 0x4403180d90b2e 0x158400e851d0b52) (w 0x17542e4822b0ba6 0x5400785af0476 0x17a008c003000a 0x64008802b8006))) (q (q (w 0xc00280150b5e 0x202008c0170022 0x134290864b01a6 0xc0028475117a) (w 0x22f400f85d5001e 0x175411585cf08be 0xc00284750476 0xa02007c0170022)) (q (w 0x44045802901da 0x1400a85af001e 0x46015800f8006 0x1400a80190b5d) (w 0x4400780030b92 0x3c3ce8004801f 0xc03785ae800b 0x1dc0108168801f)))))) (q (q (q (q (w 0x170a008c033028a 0x7e0118015800a 0x15c085865500d1 0x8600285c30006) (w 0x4a011c0730081 0x1d24435805b0496 0xd42e884b7035e 0x172c03c80250012)) (q (w 0x173400f85d5036e 0x174c00780150046 0x21da009c5cf0036 0x15542b58561097e) (w 0x942d480bf0002 0x175400e85cb001a 0x7c009801703f6 0x5400780e50972))) (q (q (w 0x7c2e540018036 0x6dc01a85d0801b 0x400685cd0baa 0x5d401687dc8047) (w 0x24435800b0f96 0x6dc07081c7003e 0x3c01181af001a 0x5c00080150026)) (q (w 0x62e785d30036 0xbc0e381791171 0x2600f80010baa 0x19fc03385eb0015) (w 0x400a800f02fa 0x6c00780170012 0x447e80148003 0x4411c80848003)))) (q (q (q (w 0x1a43ea810900aa 0x34401d809f1112 0xc2c3802702d2 0x170c0418145003e) (w 0x82004c0050002 0x170c0a280090bd6 0x260008007000a 0x2400b80190001)) (q (w 0x142e188fd000e 0x2a000c01b0ba6 0x47402587490da6 0x3c01981e7002a) (w 0x16000889d00a2 0xc40cc80b70285 0x1f403a80390e92 0x11422f863f0d66))) (q (w 0x444e800f003e 0x160028015081e 0x1420781a10001 0x11bc3b38014800b) (w 0x1aa002c001000a 0x54001801d11fa 0xd80050002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h57 h59 h61 h93 h94 h95 h97 h109 h111 h117 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u121 := (R u57 Z2912 57)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u126 := (R (R (R Z4064 u29 29) u62 62) u93 93)
  have good : Claims4 f s2392707 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1200,(R (R Z2459 u47 47) u64 64),(R u1 Z8 1)⟩,⟨Z345,(R u94 (R Z1547 u93 93) 94),Z2859,Z345⟩,⟨Z619,(R (R Z1983 u47 47) u55 55),Z3465,Z619⟩,⟨Z816,Z2210,Z3900,Z816⟩⟩,⟨⟨(R u65 Z130 65),Z1234,Z2642,(R u65 Z130 65)⟩,⟨(R u1 Z411 1),Z1752,(R u61 (R u57 Z2931 57) 61),(R u1 Z411 1)⟩,⟨(R u94 Z709 94),Z2039,Z3618,(R u94 Z709 94)⟩,⟨Z949,Z2242,Z3934,Z949⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1366 u31 31) u59 59),(R Z2695 u114 114),(R u65 Z225 65)⟩,⟨Z518,Z1799,(R (R Z3092 u59 59) u64 64),Z518⟩,⟨(R (R Z775 u95 95) u111 111),Z2060,Z3719,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1008 82),Z2269,Z4030,(R u82 Z1008 82)⟩⟩,⟨⟨Z318,Z1426,(R u117 Z2782 117),Z318⟩,⟨Z555,(R u117 (R u109 Z1892 109) 117),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z555⟩,⟨Z791,(R u98 Z2152 98),Z3813,Z791⟩,⟨Z1129,(R u109 Z2357 109),Z4105,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1213,(R (R Z2484 u111 111) u128 128),(R u65 Z28 65)⟩,⟨Z349,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z349⟩,⟨Z646,(R Z2005 u111 111),Z3540,Z646⟩,⟨Z821,(R Z2217 u111 111),Z3909,Z821⟩⟩,⟨⟨Z174,(R u82 Z1316 82),Z2647,Z174⟩,⟨(R u65 Z443 65),Z1778,(R u126 Z3004 126),(R u65 Z443 65)⟩,⟨Z724,Z2043,Z3635,Z724⟩,⟨Z960,Z2254,(R (R Z3945 u29 29) u93 93),Z960⟩⟩,⟨⟨(R u65 Z237 65),(R Z1392 u95 95),(R u117 Z2729 117),(R u65 Z237 65)⟩,⟨Z531,(R u98 Z1829 98),Z3100,Z531⟩,⟨Z779,Z2064,Z3745,Z779⟩,⟨(R u82 Z1012 82),(R u109 Z2307 109),(R (R Z4050 u29 29) u93 93),(R u82 Z1012 82)⟩⟩,⟨⟨Z329,Z1430,(R u126 Z2793 126),Z329⟩,⟨Z560,(R u34 Z1910 34),Z3321,Z560⟩,⟨Z795,(R u98 Z2160 98),Z3831,Z795⟩,⟨Z1158,(R u126 (R u109 Z2363 109) 126),Z4115,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1217,Z2594,(R u1 Z101 1)⟩,⟨Z388,(R (R Z1657 u95 95) u128 128),(R Z2907 u128 128),Z388⟩,⟨(R u109 Z657 109),(R Z2010 u111 111),Z3575,(R u109 Z657 109)⟩,⟨Z829,(R Z2222 u111 111),Z3918,Z829⟩⟩,⟨⟨Z184,(R u82 Z1328 82),Z2678,Z184⟩,⟨(R u65 Z450 65),Z1789,(R u127 Z3050 127),(R u65 Z450 65)⟩,⟨(R (R Z749 u31 31) u47 47),Z2052,Z3665,(R (R Z749 u31 31) u47 47)⟩,⟨(R Z966 u81 81),Z2258,Z3966,(R Z966 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1400,(R (R u117 Z2747 117) u125 125),(R Z296 u66 66)⟩,⟨Z544,(R u98 Z1839 98),(R Z3118 u128 128),Z544⟩,⟨Z783,(R u109 Z2097 109),Z3762,Z783⟩,⟨(R (R Z1070 u81 81) u93 93),(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z4059 u29 29) u93 93),(R (R Z1070 u81 81) u93 93)⟩⟩,⟨⟨Z333,Z1440,(R u127 Z2840 127),Z333⟩,⟨Z588,(R u98 Z1932 98),Z3335,Z588⟩,⟨Z805,Z2170,Z3860,Z805⟩,⟨(R Z1179 u95 95),(R u126 Z2369 126),Z4139,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1226,(R (R Z2620 u55 55) u59 59),(R u65 Z126 65)⟩,⟨Z403,(R u98 Z1739 98),(R u61 (R u57 Z2919 57) 61),Z403⟩,⟨(R u94 Z700 94),Z2019,Z3613,(R u94 Z700 94)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2230,Z3925,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z194,(R u82 Z1334 82),Z2682,Z194⟩,⟨(R Z509 u66 66),(R Z1794 u97 97),(R u127 Z3063 127),(R Z509 u66 66)⟩,⟨Z761,Z2056,Z3684,Z761⟩,⟨(R u82 Z998 82),Z2265,Z3977,(R u82 Z998 82)⟩⟩,⟨⟨Z309,Z1421,(R (R u117 Z2752 117) u125 125),Z309⟩,⟨Z548,(R (R (R Z1877 u33 33) u45 45) u53 53),(R Z3123 u128 128),Z548⟩,⟨Z787,(R u34 Z2128 34),Z3787,Z787⟩,⟨(R u82 Z1109 82),Z2342,Z4070,(R u82 Z1109 82)⟩⟩,⟨⟨Z341,(R u126 (R u94 Z1541 94) 126),(R u127 (R u117 Z2847 117) 127),Z341⟩,⟨Z615,(R u98 Z1943 98),Z3445,Z615⟩,⟨Z810,(R (R Z2196 u47 47) u59 59),Z3881,Z810⟩,⟨Z1190,(R u126 Z2375 126),Z1190,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1202,(R (R Z2460 u47 47) u64 64),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z346,Z1606,(R (R Z2880 u55 55) u64 64),Z346⟩,⟨Z620,(R (R Z1984 u47 47) u55 55),Z3467,Z620⟩,⟨Z818,Z2211,(R (R Z3902 u29 29) u93 93),Z818⟩⟩,⟨⟨Z139,(R u57 Z1251 57),Z2643,Z139⟩,⟨(R u65 Z434 65),Z1763,Z2965,(R u65 Z434 65)⟩,⟨(R u94 Z711 94),Z2040,Z3619,(R u94 Z711 94)⟩,⟨Z950,Z2250,Z3936,Z950⟩⟩,⟨⟨(R u65 Z231 65),(R Z1388 u95 95),(R Z2696 u114 114),(R u65 Z231 65)⟩,⟨Z519,(R u98 Z1826 98),(R (R Z3093 u59 59) u64 64),Z519⟩,⟨(R (R Z776 u95 95) u111 111),Z2061,Z3721,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),Z2270,(R (R Z4034 u29 29) u93 93),(R u82 Z1009 82)⟩⟩,⟨⟨Z319,Z1427,(R u117 Z2783 117),Z319⟩,⟨Z556,(R u109 Z1893 109),(R u127 Z3257 127),Z556⟩,⟨Z792,(R u98 Z2154 98),Z3826,Z792⟩,⟨(R (R Z1153 u31 31) u55 55),(R u126 (R u109 Z2358 109) 126),Z4108,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1214,(R (R Z2485 u111 111) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z383,(R (R Z1631 u31 31) u64 64),Z2897,Z383⟩,⟨(R u109 Z648 109),(R Z2006 u111 111),Z3542,(R u109 Z648 109)⟩,⟨Z822,(R Z2218 u111 111),Z3912,Z822⟩⟩,⟨⟨Z175,(R u94 (R u82 Z1319 82) 94),Z2652,Z175⟩,⟨(R u65 Z446 65),Z1779,(R u126 Z3010 126),(R u65 Z446 65)⟩,⟨Z735,Z2044,Z3641,Z735⟩,⟨Z961,Z2255,Z3946,Z961⟩⟩,⟨⟨(R u65 Z238 65),(R Z1393 u95 95),(R u117 Z2732 117),(R u65 Z238 65)⟩,⟨Z539,(R u98 Z1836 98),Z3101,Z539⟩,⟨Z780,(R u57 Z2067 57),Z3758,Z780⟩,⟨Z1023,(R u109 Z2311 109),(R (R Z4053 u29 29) u93 93),Z1023⟩⟩,⟨⟨Z330,Z1432,(R u126 Z2794 126),Z330⟩,⟨Z562,(R u34 Z1911 34),Z3327,Z562⟩,⟨Z796,(R u98 Z2161 98),Z3832,Z796⟩,⟨(R Z1176 u95 95),(R u126 (R u109 Z2365 109) 126),Z4122,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1218,(R (R Z2615 u55 55) u59 59),(R u65 Z115 65)⟩,⟨Z400,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2909 u128 128),Z400⟩,⟨(R u109 Z659 109),Z2011,Z3577,(R u109 Z659 109)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2223,Z3919,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z185,(R u82 Z1329 82),Z2679,Z185⟩,⟨(R u65 Z452 65),Z1790,(R u127 Z3051 127),(R u65 Z452 65)⟩,⟨Z751,Z2053,Z3670,Z751⟩,⟨(R Z967 u81 81),Z2259,Z3969,(R Z967 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),Z1401,(R (R u117 Z2748 117) u125 125),(R Z298 u66 66)⟩,⟨Z545,(R u98 Z1841 98),(R Z3119 u128 128),Z545⟩,⟨Z784,(R u109 Z2103 109),Z3763,Z784⟩,⟨(R u18 Z1089 18),(R (R (R u109 Z2326 109) u111 111) u125 125),(R (R Z4061 u29 29) u93 93),(R u18 Z1089 18)⟩⟩,⟨⟨Z334,Z1441,(R u127 Z2841 127),Z334⟩,⟨Z590,(R u98 Z1936 98),Z3337,Z590⟩,⟨Z807,(R (R Z2191 u47 47) u59 59),Z3861,Z807⟩,⟨(R Z1180 u95 95),Z2370,Z4154,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1227,Z2622,(R u65 Z127 65)⟩,⟨Z404,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u57 Z2922 57),Z404⟩,⟨(R u94 Z703 94),Z2020,Z3614,(R u94 Z703 94)⟩,⟨Z917,Z2233,Z3928,Z917⟩⟩,⟨⟨(R u1 Z205 1),Z1341,Z2690,(R u1 Z205 1)⟩,⟨(R Z510 u66 66),(R Z1795 u97 97),(R Z3068 u121 121),(R Z510 u66 66)⟩,⟨(R Z772 u111 111),Z2057,Z3686,(R Z772 u111 111)⟩,⟨(R u82 Z999 82),Z2266,(R (R Z4018 u29 29) u93 93),(R u82 Z999 82)⟩⟩,⟨⟨Z310,Z1423,Z2753,Z310⟩,⟨Z550,(R u109 Z1880 109),(R u126 Z3220 126),Z550⟩,⟨Z788,(R u98 Z2145 98),Z3791,Z788⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2344,Z4073,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z342,(R u126 (R u94 Z1542 94) 126),(R u127 Z2849 127),Z342⟩,⟨Z616,(R u98 Z1944 98),Z3460,Z616⟩,⟨Z811,Z2199,Z3895,Z811⟩,⟨Z1191,Z2435,Z1191,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1210,Z2472,(R u65 Z24 65)⟩,⟨Z347,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z347⟩,⟨(R (R Z643 u29 29) u45 45),Z1988,Z3496,(R (R Z643 u29 29) u45 45)⟩,⟨Z819,Z2212,Z3903,Z819⟩⟩,⟨⟨Z172,(R (R (R Z1286 u81 81) u93 93) u121 121),Z2645,Z172⟩,⟨(R u65 Z437 65),(R Z1770 u33 33),(R u57 Z2968 57),(R u65 Z437 65)⟩,⟨(R u94 Z716 94),Z2041,Z3620,(R u94 Z716 94)⟩,⟨Z951,Z2252,Z3938,Z951⟩⟩,⟨⟨(R u65 Z232 65),(R Z1389 u95 95),(R Z2697 u114 114),(R u65 Z232 65)⟩,⟨Z522,(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),Z522⟩,⟨Z777,Z2062,Z3722,Z777⟩,⟨(R u82 Z1010 82),Z2273,Z4035,(R u82 Z1010 82)⟩⟩,⟨⟨Z320,Z1428,(R u126 (R u117 Z2787 117) 126),Z320⟩,⟨Z557,(R u117 Z1894 117),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z557⟩,⟨Z793,(R u98 Z2157 98),Z3829,Z793⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 Z2359 109),Z4110,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1215,(R (R Z2486 u111 111) u128 128),Z88⟩,⟨Z385,(R u94 Z1644 94),Z2904,Z385⟩,⟨(R u109 Z651 109),(R Z2008 u111 111),Z3543,(R u109 Z651 109)⟩,⟨Z823,(R Z2219 u111 111),Z3914,Z823⟩⟩,⟨⟨Z176,(R u82 Z1323 82),Z2653,Z176⟩,⟨(R u65 Z447 65),Z1780,(R (R Z3015 u114 114) u121 121),(R u65 Z447 65)⟩,⟨(R (R Z747 u31 31) u47 47),Z2046,Z3642,(R (R Z747 u31 31) u47 47)⟩,⟨Z962,Z2256,Z3952,Z962⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R u117 Z2736 117),(R u65 Z239 65)⟩,⟨Z542,(R u98 Z1837 98),Z3112,Z542⟩,⟨Z781,(R u57 Z2080 57),Z3760,Z781⟩,⟨(R u117 Z1053 117),(R u109 Z2320 109),(R (R Z4054 u29 29) u93 93),(R u117 Z1053 117)⟩⟩,⟨⟨Z331,Z1437,(R u127 (R u117 Z2834 117) 127),Z331⟩,⟨Z564,(R u34 Z1916 34),Z3328,Z564⟩,⟨Z797,(R u98 Z2163 98),Z3854,Z797⟩,⟨(R Z1177 u95 95),(R u126 Z2367 126),Z4135,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1224,(R (R Z2616 u55 55) u59 59),(R u65 Z117 65)⟩,⟨Z401,(R u98 Z1735 98),(R u61 (R u57 Z2917 57) 61),Z401⟩,⟨(R Z665 u93 93),Z2014,Z3578,(R Z665 u93 93)⟩,⟨(R u82 Z906 82),Z2228,Z3923,(R u82 Z906 82)⟩⟩,⟨⟨Z186,(R u94 (R u82 Z1331 82) 94),Z2680,Z186⟩,⟨Z497,Z1791,(R u127 Z3061 127),Z497⟩,⟨Z752,Z2054,Z3680,Z752⟩,⟨(R u18 Z985 18),Z2261,Z3972,(R u18 Z985 18)⟩⟩,⟨⟨Z300,Z1404,(R (R u117 Z2750 117) u125 125),Z300⟩,⟨Z546,Z1850,(R Z3120 u128 128),Z546⟩,⟨Z785,(R (R Z2114 u97 97) u121 121),Z3764,Z785⟩,⟨(R u82 Z1103 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z4063 u29 29) u93 93),(R u82 Z1103 82)⟩⟩,⟨⟨Z336,Z1442,(R u127 (R u117 Z2843 117) 127),Z336⟩,⟨Z612,(R u98 Z1938 98),Z3339,Z612⟩,⟨Z808,(R (R Z2193 u47 47) u59 59),Z3864,Z808⟩,⟨(R Z1181 u95 95),(R u126 Z2371 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1229,Z2640,(R u65 Z128 65)⟩,⟨Z405,Z1746,(R u61 (R u57 Z2929 57) 61),Z405⟩,⟨Z704,Z2021,Z3616,Z704⟩,⟨Z935,Z2235,Z3929,Z935⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),Z2691,(R u1 Z207 1)⟩,⟨Z512,(R Z1796 u97 97),Z3071,Z512⟩,⟨(R (R Z773 u95 95) u111 111),Z2058,Z3688,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),Z2267,Z4019,(R u82 Z1000 82)⟩⟩,⟨⟨Z315,Z1424,(R (R (R Z2778 u50 50) u53 53) u62 62),Z315⟩,⟨Z551,(R u117 Z1881 117),(R u126 (R u94 Z3221 94) 126),Z551⟩,⟨Z789,(R u98 Z2148 98),Z3792,Z789⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2354 u45 45) u62 62),Z4075,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z343,(R u126 (R u94 Z1545 94) 126),(R u127 Z2850 127),Z343⟩,⟨Z617,(R (R Z1979 u47 47) u55 55),Z3463,Z617⟩,⟨Z812,Z2200,Z3896,Z812⟩,⟨Z1192,(R (R Z2456 u47 47) u64 64),Z1192,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,(R (R Z2482 u111 111) u128 128),(R u65 Z25 65)⟩,⟨Z348,(R (R (R Z1629 u30 30) u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z348⟩,⟨Z645,Z2003,Z3536,Z645⟩,⟨Z820,Z2216,Z3906,Z820⟩⟩,⟨⟨Z173,Z1288,Z2646,Z173⟩,⟨(R u65 Z441 65),Z1777,(R u126 Z3003 126),(R u65 Z441 65)⟩,⟨Z719,Z2042,Z3632,Z719⟩,⟨Z952,Z2253,Z3940,Z952⟩⟩,⟨⟨(R u65 Z233 65),(R Z1390 u95 95),(R Z2699 u114 114),(R u65 Z233 65)⟩,⟨Z525,(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),Z525⟩,⟨Z778,Z2063,Z3724,Z778⟩,⟨(R u82 Z1011 82),Z2275,Z4048,(R u82 Z1011 82)⟩⟩,⟨⟨Z328,Z1429,(R u126 (R u117 Z2788 117) 126),Z328⟩,⟨Z558,(R u117 (R u109 Z1898 109) 117),Z3317,Z558⟩,⟨Z794,(R u98 Z2158 98),Z3830,Z794⟩,⟨(R (R Z1155 u31 31) u55 55),(R u126 (R u109 Z2361 109) 126),Z4112,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1216,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R u1 Z92 1)⟩,⟨Z387,(R u94 Z1646 94),(R Z2906 u128 128),Z387⟩,⟨(R u109 Z653 109),(R Z2009 u111 111),Z3572,(R u109 Z653 109)⟩,⟨Z826,(R Z2221 u111 111),Z3916,Z826⟩⟩,⟨⟨Z177,(R u94 (R u82 Z1325 82) 94),(R Z2671 u50 50),Z177⟩,⟨(R u65 Z449 65),Z1781,(R u127 Z3049 127),(R u65 Z449 65)⟩,⟨(R (R Z748 u31 31) u47 47),Z2051,Z3661,(R (R Z748 u31 31) u47 47)⟩,⟨Z963,Z2257,(R (R Z3965 u29 29) u93 93),Z963⟩⟩,⟨⟨Z287,Z1395,(R u117 Z2745 117),Z287⟩,⟨Z543,(R u98 Z1838 98),Z3117,Z543⟩,⟨Z782,(R u109 Z2091 109),Z3761,Z782⟩,⟨(R u117 Z1065 117),(R (R (R u109 Z2323 109) u111 111) u125 125),(R (R Z4056 u29 29) u93 93),(R u117 Z1065 117)⟩⟩,⟨⟨Z332,Z1438,(R u127 Z2837 127),Z332⟩,⟨Z565,(R u34 Z1922 34),Z3333,Z565⟩,⟨Z804,Z2166,Z3858,Z804⟩,⟨Z1178,Z2368,Z4137,Z1178⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1225,(R (R Z2619 u55 55) u59 59),(R u65 Z125 65)⟩,⟨Z402,(R u98 Z1736 98),(R u61 (R u57 Z2918 57) 61),Z402⟩,⟨Z671,Z2016,Z3579,Z671⟩,⟨(R u82 Z907 82),Z2229,(R (R Z3924 u29 29) u93 93),(R u82 Z907 82)⟩⟩,⟨⟨Z187,(R u94 (R u82 Z1332 82) 94),Z2681,Z187⟩,⟨Z498,Z1792,(R u127 Z3062 127),Z498⟩,⟨Z755,Z2055,Z3683,Z755⟩,⟨(R u82 Z997 82),Z2262,Z3975,(R u82 Z997 82)⟩⟩,⟨⟨Z308,Z1413,(R (R u117 Z2751 117) u125 125),Z308⟩,⟨Z547,Z1852,(R Z3122 u128 128),Z547⟩,⟨Z786,Z2117,Z3784,Z786⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2329,Z4067,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z340,(R u126 (R u94 Z1539 94) 126),(R u127 (R u117 Z2846 117) 127),Z340⟩,⟨Z613,(R u98 Z1942 98),Z3437,Z613⟩,⟨Z809,(R (R Z2195 u47 47) u59 59),Z3866,Z809⟩,⟨Z1182,(R u126 Z2374 126),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1231,Z2641,(R u65 Z129 65)⟩,⟨Z406,Z1751,(R u61 (R u57 Z2930 57) 61),Z406⟩,⟨(R u94 Z705 94),Z2031,Z3617,(R u94 Z705 94)⟩,⟨Z948,Z2240,Z3931,Z948⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1364 u31 31) u59 59),Z2693,(R u1 Z213 1)⟩,⟨Z513,(R Z1798 u97 97),Z3091,Z513⟩,⟨(R (R Z774 u95 95) u111 111),Z2059,Z3716,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),Z2268,Z4025,(R u82 Z1007 82)⟩⟩,⟨⟨Z316,Z1425,(R u126 (R u117 Z2781 117) 126),Z316⟩,⟨Z554,(R u117 (R u109 Z1886 109) 117),(R u126 (R u94 Z3223 94) 126),Z554⟩,⟨Z790,(R u98 Z2151 98),Z3800,Z790⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u109 Z2356 109),Z4077,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z344,(R u126 (R u94 Z1546 94) 126),(R u127 Z2852 127),Z344⟩,⟨Z618,(R (R Z1982 u47 47) u55 55),Z3464,Z618⟩,⟨Z813,Z2205,Z3897,Z813⟩,⟨Z1197,(R (R Z2458 u47 47) u64 64),Z1197,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
