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
private def s2520818 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981347) (lf 90119) (lf 90119)) (lf 1859747) (lf 15638012103) (lf 1974511)) (node (node (lf 43433863667727) (lf 16913268832) (lf 43433863667727) (lf 43433863667727)) (lf 7315267629) (lf 132505178595473) (lf 1121530463204868280)) (node (lf 47832447049751) (lf 819754100241744018) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 10551681742394114621454) (lf 1581229) (lf 126459139874978) (lf 136349106503696))) (node (node (node (lf 4765048839) (lf 105565330604086) (lf 4765048839) (lf 4765048839)) (lf 56628540203047) (lf 13893197963) (lf 132507192074417)) (node (lf 113811198828687) (lf 1360112928808026126) (lf 5839151123) (lf 3514795)) (node (lf 118209782145159) (lf 101717107957911) (lf 136903761928345) (lf 3244381)) (node (lf 18144022470673) (lf 1581121) (lf 135805189808295) (lf 16912678936))) (node (node (node (lf 92919001325703) (lf 15369502784) (lf 92919001325703) (lf 92919001325703)) (lf 8486322024707362447522) (lf 15906480269) (lf 1666395640378834994)) (node (lf 6493974569610265067656) (lf 62125695688721) (lf 16443416725) (lf 3178789)) (node (lf 7969822190145161576596) (lf 66524816023607) (lf 53332555702301) (lf 3244397)) (node (lf 53328528744465) (lf 1745101) (lf 136904835915945) (lf 10940039198))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 12416524425) (lf 53331750412361) (lf 1117028512710705334)) (node (lf 12013756563) (lf 106114751733905) (lf 135804116066455) (lf 3506487)) (node (lf 10671579283) (lf 136901614280857) (lf 139103053717661) (lf 3219847)) (node (lf 123708011454621) (lf 127008023109831) (lf 130857723248842) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 100067235512366) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 14027399305) (lf 1958119)) (node (node (lf 87420906365063) (lf 16108003440) (lf 87420906365063) (lf 87420906365063)) (lf 1450157) (lf 132506252353737) (lf 16980484317)) (node (lf 87421443301511) (lf 1515701) (lf 123709622509769) (lf 3359055)) (node (lf 1288046537603203086) (lf 2072757) (lf 1908965) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (lf 88859811120682653817520134) (lf 7315497035) (lf 1085498367919587536)) (node (lf 7600842271574581174410) (lf 792729753094504590) (lf 14430134419) (lf 3293449)) (node (lf 7896026205551422750854) (lf 135801968418983) (lf 9150593986187708924056) (lf 3473761)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 9076870068535266164902) (lf 100066027552796))) (node (node (node (lf 110512261243017) (lf 16913006656) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 1504246261309030414) (lf 139104933028053)) (node (lf 7674638256168252850312) (lf 62126769446929) (lf 1540279456911474710) (lf 3162407)) (node (lf 1269787) (lf 66524816023577) (lf 16980386013) (lf 3441009)) (node (lf 88521357631633) (lf 1630279) (lf 136904835670185) (lf 10603749406))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 62127843434513) (lf 1693419988130267192)) (node (lf 86321931657363) (lf 7084346957107568115856) (lf 1108004270018969750) (lf 3440961)) (node (lf 1269907) (lf 136901614182553) (lf 53332555800609) (lf 86871082516496)) (node (lf 123708011454609) (lf 963883583378350214) (lf 130857051963562) (lf 1335363)))) (node (node (node (node (lf 89070240874630) (lf 117659421818926) (lf 89070240874630) (lf 89070240874630)) (lf 1876137) (lf 8560262142083443769480) (lf 16040911023)) (node (node (lf 113810124972175) (lf 131956831289446) (lf 113810124972175) (lf 113810124972175)) (lf 1941677) (lf 8855446076609906966728) (lf 3162371)) (node (lf 118207768879239) (lf 2007221) (lf 119311441666201) (lf 3539279)) (node (lf 720663361889681550) (lf 12953493661) (lf 1612345848116297798) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 14027432139) (lf 1085497268139327664)) (node (lf 82209907429036952849072140) (lf 1071953480082833550) (lf 14564368595) (lf 3522833)) (node (lf 48932092846089) (lf 1107986675685277846) (lf 14161633435) (lf 3359079)) (node (lf 53330676293663) (lf 581699) (lf 66527500755017) (lf 117658213859356))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 7046897705) (lf 1071971074416656582) (lf 1117027413064843444)) (node (lf 1812127763) (lf 106114751783081) (lf 135804250415315) (lf 3359023)) (node (lf 87421711769747) (lf 106115288719529) (lf 16980353229) (lf 3539313)) (node (lf 106113677910169) (lf 56630151012359) (lf 9150666052578913616040) (lf 10604027934))) (node (node (node (lf 43431850270731) (lf 131955757547606) (lf 43431850270731) (lf 43431850270731)) (lf 1417387) (lf 123709085573325) (lf 136905775325369)) (node (lf 1237015) (lf 8855301943827497287824) (lf 53332287348809) (lf 3547567)) (node (lf 121506572230805) (lf 9150449853405433495704) (lf 1585320401054597152) (lf 105562780467216)) (node (lf 8265006124671624773776) (lf 1646665) (lf 16175177933) (lf 14362632278)))) (node (node (node (node (lf 2617368583) (lf 126455514972206) (lf 2617368583) (lf 2617368583)) (lf 1026919682631073954) (lf 13893214411) (lf 1657386792527921232)) (node (node (lf 113811198697611) (lf 16913399920) (lf 113811198697611) (lf 113811198697611)) (lf 25841409253391) (lf 8855446076609906933904) (lf 3326211)) (node (lf 118209782145171) (lf 1396146674501828630) (lf 136903762026649) (lf 3490135)) (node (lf 87971601760398) (lf 16980123805) (lf 135805324288227) (lf 15369175064))) (node (node (node (lf 9740205152083657170950) (lf 113262583201856) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005875364007) (lf 15906513101) (lf 7852417075)) (node (lf 97317584773263) (lf 62125695688749) (lf 14832836821) (lf 3440927)) (node (lf 101715631349911) (lf 35737953558581) (lf 120960373571738) (lf 3539303)) (node (lf 35736342732817) (lf 11953940565911115726914) (lf 136905372803303) (lf 131951865233436))) (node (node (node (lf 10403045515) (lf 117661569302606) (lf 10403045515) (lf 10403045515)) (lf 15637749927) (lf 1071970524325265550) (lf 16712130743)) (node (lf 14161191059) (lf 132503030849681) (lf 135804250415255) (lf 3522863)) (node (lf 10537361555) (lf 136901614297257) (lf 123709890928797) (lf 3424633)) (node (lf 123708011454623) (lf 127007486189767) (lf 15906463915) (lf 136350046027806))) (node (node (node (lf 25840603750411) (lf 15369764960) (lf 25840603750411) (lf 25840603750411)) (lf 1400971) (lf 132505178595529) (lf 1121531563521933528)) (node (lf 30238650327059) (lf 3691405331) (lf 66526426882073) (lf 3260741)) (node (lf 14832345229) (lf 1400987) (lf 123709823844512) (lf 123154966773776)) (node (lf 417827) (lf 5973286921) (lf 15906480301) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644333688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 368681) (lf 13490512009) (lf 16175194343)) (node (node (lf 87420906365067) (lf 15435874405) (lf 87420906365067) (lf 87420906365067)) (lf 11879686315) (lf 132506252353741) (lf 139104664527069)) (node (lf 87421443301523) (lf 1482931) (lf 123709622509781) (lf 3162443)) (node (lf 1288047087694594070) (lf 1581213) (lf 860261) (lf 16912613392))) (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 56628003266567) (lf 1663115) (lf 132507057856689)) (node (lf 6420178585566483398790) (lf 97318524477583) (lf 14430150867) (lf 3547567)) (node (lf 6715326495144419672198) (lf 135802102669491) (lf 9150593986187843240136) (lf 3318163)) (node (lf 35736342749213) (lf 175926222979120) (lf 9076870068535266394310) (lf 86871887822876))) (node (node (node (lf 110511187370119) (lf 126456722931776) (lf 110511187370119) (lf 110511187370119)) (lf 8486285992611741450374) (lf 1695823) (lf 2007157)) (node (lf 7674566190327676371080) (lf 62126769446957) (lf 1761367) (lf 3195173)) (node (lf 7969822186296669536392) (lf 66524279136297) (lf 1567303803253391388) (lf 3342701)) (node (lf 53330676293657) (lf 1876173) (lf 136905372803273) (lf 95668115193886))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 15637881001) (lf 62127843434569) (lf 2039929)) (node (lf 14161240211) (lf 132504104607913) (lf 1108004270019068102) (lf 3522871)) (node (lf 10671579275) (lf 106115288604825) (lf 139103053652125) (lf 3383707)) (node (lf 106113677861009) (lf 118211393151111) (lf 130857723248810) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 15638143177) (lf 1958095)) (node (node (lf 96216999387271) (lf 16644874360) (lf 96216999387271) (lf 96216999387271)) (lf 11879686285) (lf 123709085524113) (lf 139104597410012)) (node (lf 100615985504407) (lf 12416622741) (lf 136904298930391) (lf 3440975)) (node (lf 88521357615255) (lf 1417373) (lf 1941733) (lf 95667712540696))) (node (node (node (lf 10134610055) (lf 12214640694) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 6241787981) (lf 1085498367919587504)) (node (lf 7600842271574581174406) (lf 1071953480082866342) (lf 117661972979858) (lf 3326217)) (node (lf 1253401) (lf 135801968418967) (lf 14832787659) (lf 3490145)) (node (lf 53328528793625) (lf 12953526433) (lf 9076870067985174806694) (lf 105563585773596))) (node (node (node (lf 900812294115631238) (lf 13825065027) (lf 900812294115631238) (lf 900812294115631238)) (lf 2751782921) (lf 1504245711217672206) (lf 139104933028021)) (node (lf 7674638256168252833928) (lf 106114751783085) (lf 1540279456911376406) (lf 3309863)) (node (lf 17044376608787) (lf 106115288719541) (lf 15101304989) (lf 3457393)) (node (lf 106113677910173) (lf 47834058006599) (lf 9150666052579048063176) (lf 113260301500446))) (node (node (node (lf 112710479126669) (lf 14362124374) (lf 112710479126669) (lf 112710479126669)) (lf 1342096881098178570) (lf 62128917192781) (lf 1693419988130136120)) (node (lf 117108525703317) (lf 8855301943827497320616) (lf 1108003719927611542) (lf 3473729)) (node (lf 1269899) (lf 7084382990303170461848) (lf 1585320401323098192) (lf 10939924496)) (node (lf 7084274890716363292816) (lf 1035941177416278150) (lf 1941613) (lf 13825064995)))) (node (node (node (node (lf 1105927) (lf 123156980039726) (lf 1105927) (lf 1105927)) (lf 1482925) (lf 1663051) (lf 16040714415)) (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 15906218125) (lf 8265082710607389065360) (lf 3187075)) (node (lf 118209782161559) (lf 1499191) (lf 136903762043033) (lf 3359063)) (node (lf 720663361889681550) (lf 16980123829) (lf 1612345848116297766) (lf 113259898847256))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 14832738507) (lf 958563)) (node (lf 82209907429036952849072136) (lf 1071952929991475342) (lf 14832804051) (lf 3522841)) (node (lf 84628054252200188107210772) (lf 1107986675685179542) (lf 14765670602) (lf 3424615)) (node (lf 18143888220177) (lf 614467) (lf 66527500754985) (lf 123155772080156))) (node (node (node (lf 5033385995) (lf 16107044931) (lf 5033385995) (lf 5033385995)) (lf 11879653543) (lf 936862535504150670) (lf 1135041811574325428)) (node (lf 10134659219) (lf 97318524493969) (lf 119311441748119) (lf 3440943)) (node (lf 87421711769739) (lf 106115288719513) (lf 14832738461) (lf 3359091)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 16040960203) (lf 15369224222))) (node (node (node (lf 25840603766799) (lf 136353804124246) (lf 25840603766799) (lf 25840603766799)) (lf 11745452171) (lf 132505178595533) (lf 136905641238745)) (node (lf 30238650343447) (lf 8855301943827363070096) (lf 66526963769431) (lf 3178821)) (node (lf 10537361549) (lf 9150449853405299277976) (lf 12986944727638820388896) (lf 9664225296)) (node (lf 8265006124671490523280) (lf 4899528713) (lf 16175177901) (lf 15033172003)))) (node (node (node (node (lf 4764852231) (lf 131953073193006) (lf 4764852231) (lf 4764852231)) (lf 1368103) (lf 1679563) (lf 1657386792527921200)) (node (node (lf 96217938911367) (lf 16913465464) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899417126) (lf 8855446076609772716176) (lf 3350935)) (node (lf 100615985488007) (lf 1396146674501730326) (lf 136904298930377) (lf 3539287)) (node (lf 87421510402190) (lf 16980025501) (lf 128108608643239) (lf 126454038577176))) (node (node (node (lf 84122371432583) (lf 117660629778496) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 14027432077) (lf 811091)) (node (lf 114909770817679) (lf 35737416622121) (lf 16443449557) (lf 3473695)) (node (lf 119307817394327) (lf 66524279136309) (lf 14094516378) (lf 3178857)) (node (lf 53328528777233) (lf 1679561) (lf 132506789404873) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 123159127523406) (lf 11476787339) (lf 11476787339)) (lf 12416589993) (lf 1712209) (lf 16577781975)) (node (lf 10403111059) (lf 106114751766673) (lf 135804116164807) (lf 3359031)) (node (lf 10537361547) (lf 136901614297241) (lf 139103322218701) (lf 3449251)) (node (lf 88521223381137) (lf 127008023060679) (lf 16040878251) (lf 16912728094))) (node (node (node (lf 43432789794827) (lf 126458870415456) (lf 43432789794827) (lf 43432789794827)) (lf 1417261) (lf 114912858284177) (lf 1121531563521933496)) (node (lf 47830836371475) (lf 12282405043) (lf 66526963769429) (lf 3293509)) (node (lf 8117288054694580748428) (lf 12013887643) (lf 123709823778976) (lf 15369109520)) (node (lf 1368227) (lf 7047028745) (lf 139104396091597) (lf 15436374118))))) (node (node (node (node (node (lf 1138823) (lf 2064419) (lf 1138823) (lf 1138823)) (lf 10773348927599370633250) (lf 14564335817) (lf 16175194319)) (node (node (lf 96216999387275) (lf 15436914790) (lf 96216999387275) (lf 96216999387275)) (lf 1417387) (lf 123709085556881) (lf 16980549869)) (node (lf 100615582834835) (lf 12148170901) (lf 136903762043093) (lf 3244363)) (node (lf 1288047087694594062) (lf 2072769) (lf 893029) (lf 85772107743256))) (node (node (node (lf 10134560903) (lf 113261912113206) (lf 10134560903) (lf 10134560903)) (lf 88858040197222780681601030) (lf 5436448843) (lf 132507057660081)) (node (lf 7600770206283894702214) (lf 96218744414351) (lf 118211795902611) (lf 3383707)) (node (lf 7895918115861830975622) (lf 101717107859607) (lf 8265118743802991411352) (lf 3375457)) (node (lf 53328528793629) (lf 175926222979104) (lf 9076870068535266394278) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 8486322021408760414342) (lf 1504246261309063238) (lf 8121131093)) (node (lf 7674638247921714299016) (lf 62125695672337) (lf 48934106587159) (lf 3309861)) (node (lf 7969822190145161576584) (lf 66524279136281) (lf 15101305045) (lf 3285391)) (node (lf 53330676293649) (lf 1876181) (lf 136905372803241) (lf 100066161770526))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637749897) (lf 62128917192783) (lf 66527500640313)) (node (lf 14161436819) (lf 132503030800529) (lf 972895731106496662) (lf 3350935)) (node (lf 10671579275) (lf 136902151184553) (lf 9298167940976408625308) (lf 83572547584016)) (node (lf 123705863905425) (lf 127007486173319) (lf 130857723052202) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 14564270217) (lf 1958063)) (node (node (lf 113809185431687) (lf 2064485) (lf 113809185431687) (lf 113809185431687)) (lf 15906250925) (lf 132505178546321) (lf 2023663)) (node (lf 118208171548823) (lf 16443187381) (lf 123709622509721) (lf 3457359)) (node (lf 88521357615247) (lf 2072749) (lf 2007269) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 15369420854) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 7315628109) (lf 1085498367919390896)) (node (lf 7600842271574514024582) (lf 8781442908838841073806) (lf 6241853525) (lf 3457297)) (node (lf 31337759301641) (lf 828762948696850582) (lf 14832787611) (lf 3514795)) (node (lf 35736342749201) (lf 12953460897) (lf 1908841) (lf 10469531676))) (node (node (node (lf 900812294652502150) (lf 14362001475) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825606697) (lf 114912858300559) (lf 136905641074869)) (node (lf 1204243) (lf 97318524526737) (lf 1540278906820018198) (lf 3162411)) (node (lf 17044376608779) (lf 101717107974297) (lf 16980353237) (lf 3482023)) (node (lf 123705863954589) (lf 56630687948871) (lf 8855486620552901755048) (lf 117658348077086))) (node (node (node (lf 918828892453707914) (lf 15369683030) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745468587) (lf 62128917192777) (lf 1693419987324829752)) (node (lf 954862087250813074) (lf 8855234388183685070992) (lf 1777753) (lf 3506497)) (node (lf 1286173) (lf 9150449853405433594024) (lf 1585320401323098144) (lf 95667175669776)) (node (lf 8264866511433774596240) (lf 1035945575462789254) (lf 1639370194458083372) (lf 13825761358)))) (node (node (node (node (lf 2617319431) (lf 11677769774) (lf 2617319431) (lf 2617319431)) (lf 1876141) (lf 1486229663507824650) (lf 1974385)) (node (node (lf 96217938911371) (lf 16913317990) (lf 96217938911371) (lf 96217938911371)) (lf 1433647) (lf 8855378520966094717072) (lf 3227907)) (node (lf 100615985488019) (lf 30239992635415) (lf 136904298930389) (lf 3424599)) (node (lf 87971601793174) (lf 12953428125) (lf 1612345848116068390) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 16912924726) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 15906480331) (lf 958547)) (node (lf 114908697059469) (lf 1450033) (lf 16443416787) (lf 3244315)) (node (lf 84628054252200188107210760) (lf 1107986125593821334) (lf 14765670554) (lf 3457383)) (node (lf 35736342732825) (lf 680003) (lf 66528037642281) (lf 15369207836))) (node (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (lf 12416524455) (lf 1071971074416656526) (lf 16712130791)) (node (lf 10403094675) (lf 132503030849705) (lf 135804250415303) (lf 3457327)) (node (lf 10671595675) (lf 136902151184567) (lf 16980353181) (lf 3252619)) (node (lf 106113677910161) (lf 98531217821732469624815622) (lf 15906660555) (lf 126454441230366))) (node (node (node (lf 43432789811215) (lf 16913186902) (lf 43432789811215) (lf 43432789811215)) (lf 1433771) (lf 114912858316945) (lf 136905641107641)) (node (lf 47830836387863) (lf 1466419) (lf 53332287348761) (lf 3195205)) (node (lf 14832378013) (lf 1466539) (lf 123709890961569) (lf 113259361976336)) (node (lf 319523) (lf 5436416009) (lf 16980484301) (lf 15033720928)))) (node (node (node (node (lf 2617434119) (lf 136351119769646) (lf 2617434119) (lf 2617434119)) (lf 30239724216359) (lf 1695947) (lf 1657386792527724592)) (node (lf 113810124955783) (lf 1360113478899417102) (lf 1728595) (lf 3449251)) (node (lf 118208171532423) (lf 1396146124410372118) (lf 123709622395033) (lf 3211609)) (node (lf 1318945) (lf 16979959965) (lf 135805190037703) (lf 131951596797976))) (node (node (node (lf 92918464454791) (lf 123158187999296) (lf 92918464454791) (lf 92918464454791)) (lf 127005875298439) (lf 15906611405) (lf 811059)) (node (lf 114910844559503) (lf 35737416622097) (lf 16443482325) (lf 3490079)) (node (lf 119309428072601) (lf 35737953558569) (lf 1810525) (lf 3211625)) (node (lf 53330676293661) (lf 1745097) (lf 132506789404841) (lf 16912711708))) (node (node (node (lf 13624270987) (lf 13825253454) (lf 13624270987) (lf 13624270987)) (lf 11879653513) (lf 53331750412365) (lf 16577781943)) (node (lf 12013723795) (lf 132504104607917) (lf 118211661586583) (lf 3424567)) (node (lf 1286299) (lf 106115288703129) (lf 123709890863261) (lf 3539321)) (node (lf 123705863938201) (lf 118210990497927) (lf 16040681643) (lf 11677319203))) (node (node (node (lf 43433863536651) (lf 131956428636256) (lf 43433863536651) (lf 43433863536651)) (lf 3020251149) (lf 132506252353743) (lf 1121531563521802424)) (node (lf 30238650327047) (lf 12148170899) (lf 66526963769417) (lf 3342661)) (node (lf 1302559) (lf 11946770586) (lf 123709555343520) (lf 126453501706256)) (node (lf 1400995) (lf 14027399367) (lf 139104396091565) (lf 16107044899))))) (node (node (node (node (node (lf 1204359) (lf 2064547) (lf 1204359) (lf 1204359)) (lf 1384611) (lf 15638077641) (lf 16175194287)) (node (node (lf 113809185431691) (lf 16107044965) (lf 113809185431691) (lf 113809185431691)) (lf 15906218155) (lf 132505178579089) (lf 16980549853)) (node (lf 118207768879251) (lf 16443154611) (lf 119311441764505) (lf 3342667)) (node (lf 1288047087694561294) (lf 1482909) (lf 1876195) (lf 86871619387416))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 88859811084653856798556166) (lf 6241755211) (lf 132506789224625)) (node (lf 7600842263877932630150) (lf 131403384971407) (lf 14295916691) (lf 3178761)) (node (lf 7896026202252887867526) (lf 100617327796375) (lf 9150562459341049888920) (lf 3440993)) (node (lf 18144022437905) (lf 175926222913568) (lf 8781695141208057757862) (lf 95667980976156))) (node (node (node (lf 110512261177481) (lf 136352327729216) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 1504246261309063182) (lf 8121131061)) (node (lf 7674638256168252850316) (lf 62126769446953) (lf 1540279456911474758) (lf 3326245)) (node (lf 7969822190145161560200) (lf 66524816023605) (lf 15101305037) (lf 3375473)) (node (lf 88521357631641) (lf 125358554317000) (lf 132506789159081) (lf 105563719991326))) (node (node (node (lf 86321394720907) (lf 16913121358) (lf 86321394720907) (lf 86321394720907)) (lf 8560118009301034123400) (lf 53331750412305) (lf 1693419988130267224)) (node (lf 7748434236364146507923) (lf 132504104607889) (lf 1108004270019068054) (lf 3375425)) (node (lf 1302683) (lf 136902151184537) (lf 1843297) (lf 85771570872336)) (node (lf 123708011454617) (lf 127008023044231) (lf 129757540335786) (lf 12886237248)))) (node (node (node (node (lf 1335443) (lf 113261375242286) (lf 1335443) (lf 1335443)) (lf 1482921) (lf 15638012041) (lf 16040911055)) (node (node (lf 96217938927759) (lf 2064613) (lf 96217938927759) (lf 96217938927759)) (lf 1417357) (lf 132506252353681) (lf 2015470)) (node (lf 100615582834823) (lf 1482901) (lf 136903762043081) (lf 3490127)) (node (lf 88521357582479) (lf 2072733) (lf 1892455) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 6241755149) (lf 1085498367650955440)) (node (lf 1187857) (lf 1071953480082866318) (lf 6241820693) (lf 3490065)) (node (lf 48929945346057) (lf 1107986675685277862) (lf 14832722075) (lf 3539297)) (node (lf 53328528793617) (lf 106115221553312) (lf 66528037642343) (lf 113260167282716))) (node (node (node (lf 5033287691) (lf 15033172035) (lf 5033287691) (lf 5033287691)) (lf 7046832169) (lf 113813078204559) (lf 139104664330421)) (node (lf 1812111379) (lf 132503030849709) (lf 119311441748167) (lf 3309867)) (node (lf 1270030489893355530) (lf 136901614297269) (lf 14832803997) (lf 3506545)) (node (lf 88521357598865) (lf 47834057990151) (lf 9150634525732254580904) (lf 123155906297886))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 11745468587) (lf 62128917192721) (lf 136905775554777)) (node (lf 954862087519248530) (lf 8855301943827497320592) (lf 53332287348821) (lf 3522881)) (node (lf 51129237069837) (lf 9150449853405433594008) (lf 1585320401323032608) (lf 100065222246416)) (node (lf 8265006124671624773784) (lf 1035945575865442438) (lf 16980517101) (lf 14362001443)))) (node (node (node (node (lf 1543626759) (lf 15369355310) (lf 1543626759) (lf 1543626759)) (lf 1876149) (lf 13893214411) (lf 62129454063665)) (node (node (lf 113810124955787) (lf 136355548954736) (lf 113810124955787) (lf 113810124955787)) (lf 26941189316623) (lf 8855446076609906966672) (lf 3293443)) (node (lf 118208171532435) (lf 1396146674501828646) (lf 123709622493337) (lf 3473751)) (node (lf 87971601793166) (lf 16980123821) (lf 1612345298024710182) (lf 123155503644696))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059360903) (lf 14832771277) (lf 958515)) (node (lf 88520417992841) (lf 35737416622125) (lf 14295916693) (lf 3359007)) (node (lf 119307280507029) (lf 1515577) (lf 14765605018) (lf 3506535)) (node (lf 53328528777241) (lf 811075) (lf 108807456308923179341512744) (lf 126454307012636))) (node (node (node (lf 11476770955) (lf 2064451) (lf 11476770955) (lf 11476770955)) (lf 11342766217) (lf 1071971074416623758) (lf 16712130775)) (node (lf 12013707411) (lf 132504104607919) (lf 119311441649815) (lf 3506479)) (node (lf 10671595675) (lf 101717107875993) (lf 139103322218709) (lf 3375481)) (node (lf 123705863954577) (lf 118211393167559) (lf 15906660523) (lf 131951999451166))) (node (node (node (lf 43433863553039) (lf 15033213024) (lf 43433863553039) (lf 43433863553039)) (lf 11745452171) (lf 123709085573321) (lf 136904835801273)) (node (lf 47832447000599) (lf 3691421747) (lf 66526426882121) (lf 3227973)) (node (lf 14832345237) (lf 1466523) (lf 123709823844560) (lf 117657408552976)) (node (lf 352291) (lf 7047159881) (lf 16980484269) (lf 1876131)))) (node (node (node (node (lf 4764917767) (lf 16912859182) (lf 4764917767) (lf 4764917767)) (lf 30239724199943) (lf 13893197963) (lf 1657386792259289136)) (node (lf 113811198697607) (lf 1360113478899384334) (lf 5839167571) (lf 3482023)) (node (lf 118209782210711) (lf 101717107957927) (lf 136904298930329) (lf 3277145)) (node (lf 18144022470681) (lf 1135012671294636188) (lf 135805190037671) (lf 136349643374616))) (node (node (node (lf 110510650499207) (lf 12885729344) (lf 110510650499207) (lf 110510650499207)) (lf 6715398561535624495238) (lf 14832738445) (lf 679987)) (node (lf 114910844690577) (lf 62126769446959) (lf 14832803989) (lf 3522847)) (node (lf 7969714099905612644488) (lf 35737953558553) (lf 53332555767837) (lf 3309929)) (node (lf 35736342700049) (lf 1876169) (lf 136904835915977) (lf 10603487262))) (node (node (node (lf 11476885643) (lf 15369617486) (lf 11476885643) (lf 11476885643)) (lf 15637815465) (lf 62127843434573) (lf 16577650871)) (node (lf 14161207443) (lf 132503030833297) (lf 135804116164759) (lf 3473719)) (node (lf 10671579283) (lf 136902151184565) (lf 139103322218653) (lf 3187075)) (node (lf 123705863938193) (lf 127007083520135) (lf 15235375275) (lf 11678277678))) (node (node (node (lf 43432789794823) (lf 136354475212896) (lf 43432789794823) (lf 43432789794823)) (lf 7315234859) (lf 123709085573265) (lf 1121531562716496056)) (node (lf 47830836371463) (lf 12282388627) (lf 66526963769369) (lf 3162439)) (node (lf 10551681742394114621454) (lf 1581237) (lf 1013430876934635680) (lf 131951059927056)) (node (lf 1466531) (lf 14564270279) (lf 9298240007367613317292) (lf 16107462768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22763bc82c11025 0x202a44fc5850bd9 0x1dc2450c2c10592 0x2286450876d057e) (w 0xf1a451c4650889 0xff422a48a5880a 0xb243c048a788b2 0x22ae450861e9153)) (q (w 0x1cc2456c0730539 0x1d8c35b48af8ec6 0x60c458c6e70d6f 0x22d63ad86d29167) (w 0x22de43d85af10fd 0x1b9a45cc4ff0f35 0x22c41d348bb8ec6 0x21f427f879c917b))) (q (q (w 0x11d422a48bf912e 0x230e35186ee9183 0x22e644988b910f5 0x1af41d486a10dd9) (w 0x231e3ad8758918b 0x101429448c98dd2 0x233628883c69197 0x1c9a467c7630da1)) (q (w 0x234e3ac88d18eb6 0x235e33588d58ae2 0x199a46cc1b10ae1 0x1adc39248db8b5e) (w 0x1d5a46fc18711bb 0x1d6433548e18ec6 0x11bc3be47598d3a 0x11bc3b448e39122)))) (q (q (q (w 0x1a7c39a48e58fae 0x22ee45d86d091cf 0x14ca470c8e10db5 0x10c445248e9883a) (w 0x1d1a476c45711d7 0x11ec1e348ef8ec6 0x1a8c35f447588ea 0x1bdc3aa87408d7f)) (q (w 0x1aba2f6c3b90bda 0x9d415946af8e5a 0x23c6110829a8e83 0xea2479c8cf0e8d) (w 0x1d3435d48f5857e 0xf2422c48f78daa 0x11bc0e0857091f3 0x23f608884e891f7))) (q (q (w 0x22aa476c8ed08b1 0x6b43bc48ab8b5e 0x199430f48ff8362 0x1c943a383a90ae2) (w 0x75c0cc46658dce 0x240e08f819a9203 0x13a2482c341062d 0x1cc2483c3fd080a)) (q (w 0x23dc0c2473191de 0x242e37383a49213 0x61a352c6d10d4a 0x2122368c1ab01e6) (w 0x18a2486c83d0a92 0x12c4475490f8bde 0x14d42bc857b1223 0x144c33f49138a6e))))) (q (q (q (q (w 0x245e2f785e0922b 0xe9c48cc8b1030d 0x24761c188489237 0x196c347491f871e) (w 0x248e08681949243 0x2042492c10d0331 0x42491c7c31246 0x28441249278fe2)) (q (w 0x25400849299012 0x1caa495c8090fc6 0x24be376892d8e5a 0x1d3438649318ade) (w 0x24ce17183ae8e1b 0x1c3a49ac4890af9 0x24de36b870f8e5a 0x220234ec69d0db9))) (q (q (w 0x24c41d34939871e 0x24ee40380109263 0x423f3c7e70021 0x1a6c37e47f58fea) (w 0xf1a49ec6c70772 0x156c2ab893f88ee 0x11424a0c5790afa 0x151c49f494387c2)) (q (w 0x156c238857a927f 0x250428e8517078e 0x156c2ab83c69283 0x154420b8536928b) (w 0x233628388cc928f 0x1b524a4c5491225 0x1bac14f86d58d3e 0x253623883c69297)))) (q (q (q (w 0x424a7c8411072 0x1b6a3fbc3c70fee 0x232433546db8ec6 0x254e36d86e692a3) (w 0x197c19849558636 0x1b8635086e092af 0x1a2a4acc6bd0636 0x1c524adc58b0b1a)) (q (w 0x257e35c895d8eb6 0x1d8c38949618996 0x1ae24b1c7570e27 0x1a8c3a849658d3a) (w 0x1b8418e49678c3e 0x1a8c38d49698d7a 0x42377c6ef099a 0x1a8c36c47e38fc6))) (q (q (w 0x1c2a4b5c29f0d47 0xd04439496d92ba 0xcd24b7c83b104e 0x15441e349718472) (w 0x209c279883292e7 0x1c4c39249759052 0x1a8635086bc92ef 0x20a441e834110fd)) (q (w 0xdfc16882188d7b 0xa2443687f11022 0x58c04b819692f3 0x207c165821892f7) (w 0xaba4bec88f100e 0x58c008497f8142 0x6064b081809303 0x25f64be82d1103d)))))) (q (q (q (q (q (w 0x260e43687f10431 0x8624c2c6f30771 0x1b1a403c88f100e 0x14d234dc2050d36) (w 0x2540cb46c781be 0x26260818194930f 0x1fc44c0498b82be 0x260646787248fe3)) (q (w 0x66a4c6c92f074d 0x12a4273498f82ce 0x264e04b87e69323 0x26560fd81ff0669) (w 0x66a4cbc2750555 0x20e24ccc163012a 0x9d42f249939326 0x2676050819a9337))) (q (q (w 0x6524cfc94b074d 0x268e08a89a182c2 0x1c944d2c7630e11 0x25124d4c449134f) (w 0x25940bf49ab8912 0x1f6c4d587d682ff 0x1c3435d49ab8fa6 0x1b724d7c449135b)) (q (w 0x195c33f46dd916a 0x12fc0bb80ee916b 0x26bc0c349b1861e 0x28a4d7c7c3101e) (w 0x26ce22b845100ba 0x26c24b0c961030d 0x1d6c38549b581a6 0x26e62d78594936f)))) (q (q (q (w 0x424ddc8c5030d 0x265400849bd8fbe 0x5c407749958cbe 0x4206ac0d5097e) (w 0xc1407741718fda 0xa7c47b8186860b 0x90e0fd82428fdb 0x18b431584070b9d)) (q (w 0x16242c6867a937f 0x41417f83309383 0x1014205862e9387 0x271e34f874a938b) (w 0x272640884f31039 0x272e14282910bc9 0x27362c584390bfd 0x126e1de83c10935))) (q (q (w 0xdbe1b8820f06dd 0x186a1b8c2bd0751 0x1d8c3a949cf91e6 0x1d8e0e381948ea7) (w 0x96c17449d1821a 0x275612a824093a7 0x11624ebc4a3078d 0x234c2b949d987c6)) (q (w 0x276e13184108ae7 0x277608e81170021 0x1a424efc6dd0541 0x13fc33549e18ebe) (w 0x224c32d887293c7 0x195432b886e93cb 0x22ec1d349e593ca 0x1a4400149e7853a))))) (q (q (q (q (w 0xff41f646918d26 0x55c0e581968d27 0x584363819a93d3 0xc6c470866c8d8f) (w 0x1164349845491c3 0x27ae25985648d27 0x27b619f83410f3d 0x202a120c1fb0481)) (q (w 0x27c640489ef8682 0x13924f9c1670a69 0x11e41e349f58792 0x10f422885ff13ef) (w 0x14ec29b84db0946 0xd1433549f98d1a 0x216432b886493f7 0x27fe20e85e093fb))) (q (q (w 0x15cc4f1c34513c5 0x3c40cd457389fe 0x280e11085969403 0x281610085870b01) (w 0x17a236fc69f0dbd 0x178a503c05f00c2 0x1162504c2690bd6 0xa1c4fc4a0b883a)) (q (w 0x1a3420e85e90bc2 0x124a4fcc65b140a 0x1a34315862d080e 0x16c02e85e8941b) (w 0x28461a083a8941f 0x1c22509c5ef0bc5 0x23be30f870991de 0x1a2a34fc69f0dd5)))) (q (q (q (w 0x1a7c3a54a158c86 0x1d2e2f7868a8d3f 0x209a50bc3410f8d 0x178250cc6590cae) (w 0x19542c04a1b8d12 0x287e32e8580943b 0x14cc4b9c54d12e5 0x273e4e7829c9443)) (q (w 0x5a4511c4a90a75 0x16c0468011144b 0x28a625d8650944f 0xe94515c9530631) (w 0x3cc0bf8318945b 0x41c272417f868a 0x17ac50a4a2f919a 0x28c60b48534942b))) (q (q (w 0x116429983d712e5 0xc443454a338d1a 0xa1414482ae946b 0x28e612982ae946f) (w 0x28ca51dc3070ca1 0x1b7c39a4a3389b6 0x1cd62f5868a8dbf 0x14ea51ec53d1429)) (q (w 0x12aa51fc19b09be 0x16ec3144a41896a 0x2916479829c9487 0xdf2523c2570b4d) (w 0x190c3354a4982ce 0x1c0e3af87029497 0x24fa526c1d90329 0x11f42bb493f8a8a))))))) (q (q (q (q (q (q (w 0x27405089bc949f 0x294e2d6866c94a3 0x1dfa52ac40d0195 0xafc52bc81b057a) (w 0x228452b4a59852a 0x296e1a2884694af 0x139c52ec3ff07d5 0x8341cf4a5f89d6)) (q (w 0x1d6e3ad873294c3 0x298e30783e108b1 0x253a4a1c60f1285 0xf1a4a7c83908ee) (w 0xd42754a658a8e 0x12e41e34a678062 0x20e404e899294d3 0x29ae0b0819a9327))) (q (q (w 0x13a2536c21305e5 0x97c2e749119222 0xf1a2e7c6290c5a 0xf1a537c4bb081a) (w 0x2082538c5030a12 0x29ce19b83450666 0xf1a53ac6050d1d 0x1d5c5254a778a36)) (q (w 0x29e610683729497 0x179c53dc6091409 0x19fc186865294fb 0x15145324a7f8cf2) (w 0xbc410682ee9503 0xbc62d6826685df 0xc6a541c2f506f9 0x17322cac5950dbe)))) (q (q (q (w 0x1b7e33c867d04c6 0x14ea542c2770565 0x11dc4a64a878846 0x2536522861c88ef) (w 0x90a36cc9670db1 0x2916198896784aa 0x6540708a89866a 0x1e240084a8b822a)) (q (w 0x2a3618483ae8f13 0xee400189e10de5 0x139c25985788de7 0x81e103801093c3) (w 0x29fa547c489078d 0x65a548c6790b1a 0x10dc2bc4a938106 0xf042938a958afa))) (q (q (w 0x24f41024a978776 0x2a6614483ae927b 0x2a6e2bd84050af1 0x1e2a54ec4bb0d15) (w 0x19e254fc809067e 0x65a550c68d0b92 0xf1a551c08303ae 0x15b2552c211008e)) (q (w 0x11bc2b84aa7931a 0x2aae396874e9553 0x2ab62a8841b0a6d 0x262a47ec8cd11f9) (w 0x10742284aaf83a6 0x13d42b64ab18c16 0x172428786789567 0x19e4131867c956b))))) (q (q (q (q (w 0x13ac1ff84e6956f 0x10dc21f80c49573 0x60c4af84c89577 0x14ec2198534957b) (w 0x2b0607a8182957f 0x2b0e0f484850af5 0x16a22c0c65b0b01 0x1a2a562c40707fa)) (q (w 0x25940c34ac78522 0x25441d24ac98632 0x15e40ef84949597 0x2b361e083bd0aee) (w 0x59c29d85df06f9 0x2b46171862a959f 0x111c569c9a70ad5 0x16e43174ad588ca))) (q (q (w 0x132c4bb857095af 0x147428b83c695b3 0x29de28a8a7695b7 0x15c2547c483151d) (w 0x2b7e0c28add91ba 0x16bc27f88d50cd9 0x1d940d0878491ab 0x31c011804c95c3)) (q (w 0xf8427540c78196 0x28e651c82b295c7 0x16422a4ae58c26 0x17d42f04ae780c2) (w 0x2bae0e7819895d3 0x65a395caab0e55 0x269c2224aab82ae 0x1b8438c4aed8ae2)))) (q (q (q (w 0x25964b283188dc3 0x1c5638a88d10ad9 0x2346264895f030d 0x1862577cadd0305) (w 0x16f42d24af188ca 0x11842b84af38466 0x2bde129824295eb 0x1e9a57cc1a50f4d)) (q (w 0xd5c1994afb871e 0x3143b64afd8462 0x1bf637e83b895ff 0x60a580c261075d) (w 0x2be60a4815d15f2 0x2b62581c1130f15 0x1642582c0f70386 0x16bc23286190e62))) (q (q (w 0x1c663968718960f 0x1f0c03a8101135d 0x7940e9845b0eda 0x203c2bc8577033a) (w 0x1b8e37886e28e5b 0x2c26271803309cd 0x2c2e22a802f08a1 0x2c3630c872b0ad5)) (q (w 0x119445187090c31 0x2c241f584e2961f 0x1db404887c29623 0x114458583ec9627) (w 0x2c5e232861c962b 0x90a58cc50b0aed 0x2c6e19783310062 0x2c5258ec1010305)))))) (q (q (q (q (q (w 0x59c3e14b1f8c16 0x2c8e2d785909643 0x1322592c25b0665 0xee2593c72712ba) (w 0xd41f446f78dee 0x19e2594c5a30b4a 0x79c3c54b2b8b72 0x2cb640489f1068a)) (q (w 0x14ca597c3550665 0x1732598c41b0a8e 0x25dc2b54b3384b2 0x1bec1dc4b358996) (w 0x17b614085ec8df7 0x2c4a59bc8d30ccd 0x42589c1b1038a 0x27740cc81510112))) (q (q (w 0x1f0c3d3876d02a6 0x6c40de81c51246 0x1f7e26187df033a 0x202a4d4c9a90ae1) (w 0x5ac29d49dd874e 0x2b4e56988a29673 0xc6259dc3971015 0x18042e74b3d8202)) (q (w 0x2064591881a967f 0x27c41a48b029683 0x23241d24b039016 0x1cce4db87329687) (w 0x17824dbc68b103d 0x12e42be4b458826 0x11945694b478af6 0x107429e880f079a)))) (q (q (q (w 0x2b4e29d85350826 0x228a5a4c3cd0889 0xf842714b4b879a 0x2d3e2dc8628969b) (w 0x2d460ca80590331 0x2b2a5a9c963098d 0x1d40c24b558692 0x2d661e4844896af)) (q (w 0x1db25adc33f0751 0xd5433e4b5d80ea 0xc1606b830496bf 0x91a11fc1fb047d) (w 0x1634328424783f6 0x194e2c686528ca3 0x912180c1ff0601 0x16242e5424583f6))) (q (q (w 0x17362c485cc8b97 0x17fa2e8c5890ba1 0xe8452b45ff8b16 0x294604b8a5094af) (w 0x29ba4eac1fb13a9 0x16345144a6f8b1a 0x28761008a1c9453 0x28ea50fc201143d)) (q (w 0x8042c04a3b8b1a 0x2cae32a8b2a8b03 0x16da571c65b15c5 0xec41ea45b78b06) (w 0x10561d9841487ab 0x892135c1f704d5 0x7d4114422583ea 0x89e0fa82268453))))) (q (q (q (q (w 0x2ad21e9c3b107a5 0x2545424ab58cae 0x2bf60878afc950b 0x2b32539c34914e5) (w 0x7f45134acd8ab2 0x2c1627a8b04944f 0xa34bc6970005 0x1a5400146998d32)) (q (w 0x1a5636082048007 0x812360c6c30409 0x1bd41dc42058d8a 0xee637c83b88d87) (w 0x1ac2356c74d0d59 0x1bc435946b18de2 0x1b163af86fe8d67 0x1b32364c75f0d91))) (q (q (w 0x1d8436046cd8ebe 0x1b0e3b086c28d83 0x1bda001c7550005 0x1d141dc46f18eaa) (w 0x1aa639186a88773 0x1bea34bc7230d2d 0x1b9435546f58e46 0x1a6637286988d57)) (q (w 0x420fdc1fb0021 0x804008420b8416 0x7f60fe80108403 0x420ffc1ff0021) (w 0x1fa400842098412 0x1bde3e080108dcb 0x4237cc7fb0021 0x1e9400846fb8ffe)))) (q (q (q (w 0x1c8e40180108dff 0x862008c76b0021 0x3410c40098012 0x3e0078218801b) (w 0x2a1210cc4b51475 0x2d4c46d47458c1a 0x3400481fe8e9b 0x16c42d9893c8eab)) (q (w 0x16ce01581268b63 0x2a223afc9670669 0xe9a3b0c00701be 0x1a7c30e476b9186) (w 0x19ac4b184c88f4b 0x1fa620b8b148f83 0x112c3fdc9ad0309 0x200e307868e8fff))) (q (q (w 0x187249ec1850f85 0x28ee22d847f1142 0x54c0cb805502f5 0x123c5ae8446950b) (w 0xc3c0764b5388b6 0x3b60ca817b01a6 0x157424281df0af5 0x2d763d283a6861f)) (q (w 0xea4464c8c90cd9 0x18a415a85ad16c3 0x244de4b638c5a 0x111a5b2c00d001e) (w 0x55c3e147fb8ff6 0x2d9e0da81a90f4e 0x5245b4c49d0a69 0x3d455e4b6b8992)))))))) (q (q (q (q (q (q (q (w 0x2db61f384ea957b 0x1a3a5b7c3c90889 0x3c42664b718c12 0x1f0607b87c096e7) (w 0x205c1af836516c9 0x1864384844496eb 0x205c2a283c696ef 0x2dee305868e96f3)) (q (w 0x138a5bec5eb0bc1 0xa1c2ff4b6f96de 0x2e062f085e916ff 0x13225c1c0f109d1) (w 0x17ac30c4b8581ee 0x207c4e3868b170f 0x16bc1e684c70e2e 0x2e2e01681fa9713))) (q (q (w 0x23423e0c3450f81 0x2e3627c80f5034e 0x20625c7c74b103d 0xe925c8c8090cba) (w 0x1a3a5c9c71b1186 0x2e5e3018b958cba 0x1cf6360873d0b6d 0x1d625ccc0f31011)) (q (w 0x107429b4b9b89f2 0x2e7e0448198973b 0x2e86251865f1621 0x6061e680750301) (w 0xe9c37589c71475 0x12d440f868b0bd6 0x202c450849511d2 0x13e43c581e703ca)))) (q (q (q (w 0x206c5bc8817078e 0x18dc3344a3b833a 0x2e8e34e88c70632 0x202407981830d72) (w 0x2e8640c8ba10b5e 0x139c58480db1379 0x1f0c5d0878a974b 0xf1c24a81d703ca)) (q (w 0x6742bb881b102e 0x2cb44748b790af2 0x1845d2865b0cbe 0x128c29985350292) (w 0x2de42bc8817078e 0x1ae431a87589743 0x13223accac1157a 0x14d424e8abd9726))) (q (q (w 0x3d41a487590292 0x7943e1880b0f16 0x67424a81d703d2 0x15dc5d088111476) (w 0x11625d3cb790af2 0x5241e4818500de 0x1adc3898537098e 0xe9c373841d0c16)) (q (w 0x74c40588a10f86 0x127423f819d03ce 0x2e725d4c81b11d2 0x1c6c35f8ac10292) (w 0x11625d5c0f50992 0xf245d6c41d0c16 0x202c1a48b93098e 0x2eac3e181d914a2))))) (q (q (q (q (w 0x12742538ba90f16 0x204451d8ba711d2 0x15e42bb819d1742 0x28ee5bc8817078e) (w 0x14d406d80611379 0x128c2738b090a66 0x2b9c58589bc9743 0x28ec40e4ae78a62)) (q (w 0xc6431c866a9477 0x2e5c4048b2d174f 0x1ae440c869d118e 0x1d45608181171a) (w 0x1e2c3e184f901ea 0x6060ce81e703b2 0x2d52025c04b0285 0x2d4a596c78b09f2))) (q (q (w 0x2d4e5ab86bb0e1a 0x2d56247876d033a 0x2d543e181d31659 0x207c2f7868b0c86) (w 0x104c0a481811016 0x293c40785330a6a 0x123c3b68579033a 0x2e3a0c0cb790aee)) (q (w 0x205c1e38181096a 0x2d4c3b6418196f2 0x104c0a48b21091e 0x204425185330a6a) (w 0x15dc407819d0302 0xf1c51d8a4f0af2 0x60640e8b79102e 0x2c8251dc385103d)))) (q (q (q (w 0x5241a48b670eb2 0x2c8451d880a9643 0x69c5604a3b8a6a 0x1e2c2768a3a9643) (w 0x140c25885171022 0x2de440b83c70302 0x74c4924181903a 0x28bc08889bc924b)) (q (w 0x2cb607881989477 0x2d4e0b281611379 0x60428a8b790af1 0x2d925aac817078e) (w 0x19f434585f70612 0x2d5e40b8649156e 0x2b0656081490a69 0x60428a8b57103d))) (q (q (w 0x2d9e40b83c716f2 0x1bba5c6c6490d15 0x2a7c51683a50c7e 0x3dc40f83851016) (w 0x203c1e6872d0f16 0x202432a88190a2a 0x1bbe32b88110cb2 0x17a254fc41d1701)) (q (w 0x107429b8b8f86f2 0x1a3450e86ef1753 0x2de45aa819d16ce 0x60640b83c70302) (w 0x187a377c5f30c55 0x26da34fc3a90d3e 0x3943b049b78c86 0x2d5618886508ec3)))))) (q (q (q (q (q (w 0x1a2a5b3c02f09d5 0x205c5b24b5596aa 0x6e00d83d496cb 0x16da5bcc07f0de5) (w 0x2b445b2425184a2 0x2ebe08684e69757 0x15862b08563078d 0x158e3d383991015)) (q (w 0x2d925d8c1a50362 0x2ece1c983af06c6 0x1f7c15a880b072e 0x11942d7856f0c3e) (w 0x2a7625c8a9c976b 0x9343344bb796aa 0x1e2a5dcc5b50c3e 0x196c2e747df8fbe))) (q (q (w 0x44c11f45cf8d1a 0x2ef61cc87a69777 0x158e0e181b70ac5 0x2d923efc1c30fbd) (w 0x18a25dfc36306ba 0x18aa5e0c40107fa 0x13a25e1c62d080e 0x6c2224bc5821a)) (q (w 0xb9c317401b888e 0x132c00b844a978f 0xf6c2d44017879e 0x10ac21384449793) (w 0x1db41738bb29797 0x6740de81bb1016 0x19aa5d9c5630f16 0x26f2128c66704a2)))) (q (q (q (w 0x65402e808901be 0x2f360cb85350a6e 0x2d925e7c5ef16a9 0xe5c1d7839305c2) (w 0x6ec405876d17a3 0x150a5e9c19d037a 0xcc22a1c6f10e42 0x23345d246f18cba)) (q (w 0x14cc29a84230836 0x106c2f04721902e 0x12ec5d04ba58be2 0x2f562f7874b16aa) (w 0x1124222804f0829 0x202c5df878a809f 0x2efe0de81b717a6 0x2db2487c601121d))) (q (q (w 0x10b42f64b6d8242 0x16bc2f6c6190c3e 0x2f5e1bc853497a7 0x1d2c5aa85e3096a) (w 0x206c3008bd98bde 0x2074406881517a6 0x163c502881f0a7a 0x202c1c98baa97b7)) (q (w 0x2eae15a8289154e 0x1d2c48785bb12e5 0x2f7e497856c97bb 0x94c5dd4be1874a) (w 0x2f0c47e84e90b52 0x25cc2a883db0b76 0x180440b865b17aa 0x28ec2724bbb8bde))))) (q (q (q (q (w 0x2f5c4b98bc11477 0x14ac5aa4bd7902e 0x106c2118bd70946 0x2eec50285e10bc6) (w 0x25ca5ddc6010bde 0x205c271872107b6 0x2efc3d347218cb6 0x61403d869897af)) (q (w 0x3ec1e586bf0dfa 0x15c45778aed0e5e 0x14fc2a081a50026 0x5a43d387c3137a) (w 0x108c0a4815d02ce 0x14f429985350826 0x2f8e3ee880d102a 0x14da543c16b150d))) (q (q (w 0x2f9e0b58be58846 0x236a5f4c6010d1d 0x1c4c46384c70c6a 0x2d025f5c7250e4e) (w 0x1d3438b863311ce 0x15ac5f1849d098e 0x2fa440d846517d6 0x20745b88819079a)) (q (w 0x2d525f6c9c91022 0xb7c4b98b650c9e 0x202a327c5bb0b7a 0x2fc646c8bef870a) (w 0x18b25f9c3050285 0x17bc5ee890f0c9e 0x1194233881b0eda 0x2b2a327c81708b6)))) (q (q (q (w 0x1e9c40589f11766 0x26dc1c6838f070a 0x1db40dd8baa936f 0x2f0c3d3890f091a) (w 0x14f44b985550b76 0x26de40b85ef136e 0x65c0ca802b1379 0x6743e181671316)) (q (w 0x111a5d5c57117e2 0x14dc0378bdd8826 0x1f0c5f8c1670336 0x1f0a5fac0f10202) (w 0x127429a816715f2 0x26943898bf50992 0x2fd639787250d7e 0x15c45d585630f15))) (q (q (w 0x26f22b1cbe717ea 0x1bc0cd81090206 0x59c29d841315aa 0xc7436582269757) (w 0x18fc1e786971772 0x132c0a6814b0c6a 0x4040d28b1d0992 0x2eaa1e7c7dd101a)) (q (w 0x73c0534bab950e 0x2c06f898b0336 0x110c5d584ab000e 0x18d42644bab82ce) (w 0x1e2c07b89e31773 0x231c1e787c31756 0x1afc3718713138e 0x1cbc39287290e4e))))))) (q (q (q (q (q (q (w 0x15342aa856b0f4e 0x26dc40d85630a7a 0x163c32e88090c9e 0x207c4e48811103a) (w 0x2d921e7cbed0d1a 0x18b417282df0712 0x119c40d876d0bde 0x1d322b1c45b08ca)) (q (w 0x2f8c24e8b890c86 0x2f6440d8beb0ad6 0xf3450289c9103a 0xf3c2b188111032) (w 0x193e40f8bed0d1a 0x206c22285ef1689 0x1c945f589a50e9b 0x158c327853d0ad6))) (q (q (w 0xf3c40c8a05079a 0x207440f8bed0d1a 0x16921e7c9c91022 0x15b22b1c5ab0802) (w 0x1ec379464f964e 0x18042c08bd8964f 0x1e2a5a2c81717aa 0x13ac466865f1732)) (q (w 0x2bbc1e480f109ca 0x1e9c3e181a515da 0x5740b384130836 0x205c29a85330292) (w 0x2e6632d8b709713 0x24b41c78bd70ae1 0x17ac2fb86190e9e 0x20642d7846516aa)))) (q (q (q (w 0x128c5cc881d1036 0x2d1440d84651712 0x15ba5c4c3cf103e 0x2694394874717b6) (w 0x13941e484450e1a 0x1f0c4de81a50222 0x5a420988190f4e 0x14cc390815d02ce)) (q (w 0x2d1440d84650a6a 0x13a25d5c81f17ce 0xc025eac65b07ce 0x2f661be8bd78606) (w 0x2f8e29b8bdb8bb2 0x61403d85410de5 0x6942b745698ad2 0x2be43d380f90ad2))) (q (q (w 0x1f0c5f1814902ba 0x13a432f880917e2 0xf7435f89a5125a 0xf1c3a887470e9e) (w 0x205c2f585f50c32 0x207c3ee880d102a 0x26f400984ed08ca 0x20642d78b5517ce)) (q (w 0x128c4de811117aa 0x13fc3c58bab0952 0x2e2427684fd09f6 0x207c5f38b451036) (w 0x2d8a2b4c3cf103a 0x13944058b031766 0x1db420582e705be 0x2f0c22d8467121e))))) (q (q (q (q (w 0x2c0e30085ef1782 0x2d16202840b121d 0x15cc1a286370631 0x197c40484e501e2) (w 0x178c1388bb30d1e 0x1cbc3718921140a 0x18045e08b030ad6 0x15ce40f8b450bde)) (q (w 0x1784581c9211409 0x207429e85730a56 0x18042f785550f4e 0x25cc5a28bbb0f16) (w 0xf3c40f88170ad2 0x2d145dd878b09fe 0x207c4b983cf103a 0x8922b9c8170ad2))) (q (q (w 0x1a54364838513de 0x164c140824d07a2 0x187c30c866d1682 0x236c2d786330c8e) (w 0x1f7440a8b991032 0x231c40d8465103e 0x1ca439388af138e 0x1194112c56b0e4a)) (q (w 0x205c51d43d19036 0x15bc0ce8bb48d93 0x1c344d287290e8e 0x5a429d84131146) (w 0x1b241e483dd137a 0x13fc3c587211032 0x207c54383d109da 0x8921e8c81b08ca)))) (q (q (q (w 0x89640d84650a7a 0x1b260ce81a51245 0x9e434688fd1379 0x18642f585e70bc2) (w 0x2e6440c8a050b5e 0x15bc39489c7102e 0x1c8629e84c30d92 0x9e42d78b870bcd)) (q (w 0xf6c4de8819140a 0x1ca44e3872107ba 0x13fc3c586c90ade 0x12a4295852d044a) (w 0x15cc40d846507a2 0x25cc2a885550f4e 0x14f42618817103e 0x89640e83cf0ad2))) (q (q (w 0xf3e29b80e30955 0xf042a3841b1662 0x386070833087a3 0x131a2b4ca8f0af5) (w 0x26d40a34573893a 0x140c2bc46c9828a 0x120c0c047218ad2 0x14da244c5770912)) (q (w 0xf045aa49238826 0x2a6c2bd81810872 0x894409881f0a92 0x27be2fa8b54936b) (w 0x204c0c083c1103e 0x22845ae4a3b844a 0xe145a0c19d1016 0x206c22d848b170f)))))) (q (q (q (q (q (w 0x17ac4da84890aee 0x894409881f16aa 0x1d625c4ca3b077a 0x2d023acc0f516d6) (w 0x1f0c0eb876d08d2 0x202c1a48b930eb2 0x207c5aa85eb033a 0x28ec28e878b077a)) (q (w 0x2e2427682251026 0x206c1c2881d136a 0xef440f8b550bde 0x2e1a3acc8111476) (w 0xef44da8b550bd6 0x122c244881b08b6 0x207c3ac85090aee 0x152411288131476))) (q (q (w 0x8961128813103e 0x5140a380d301dd 0x51e32a868e81a7 0x6543acc49d16e5) (w 0x19545b849b58a6a 0x2d0630081469477 0x2dae2a9854f078d 0x17842f4843d16fd)) (q (w 0x2dfe08e8bd496e7 0x26f41ee811d09d1 0x27725c3c42313ae 0x170c5e18ad1056a) (w 0x106c14283c716ca 0x17842f186490c96 0x205c2f786010e96 0x13c381898493bb)))) (q (q (q (w 0x2e4e1ee84e89713 0x14dc55684a9170d 0x2bea5c3c8170a6a 0x18042f18285177e) (w 0x170c4874afb8bde 0x2eae22d84651036 0x2ece0ab81c91799 0x40c40884f50f15)) (q (w 0xac04189bd022e 0x15c25dac195032e 0x6f459d4bcd89da 0x12d43a54b3b977e) (w 0x11945d5881b078e 0x2d244084bbf902e 0x1a3c3738657134a 0x28ec40c860113ba))) (q (q (w 0x143c5c94b49844a 0x12ac18083c7023e 0xc0c0728649137a 0x17742e9837d0d16) (w 0xe9a5f1c8170d1e 0x7440e7880b1142 0x230c4ae878b136a 0x2bb4388870b09ea)) (q (w 0x104c5a4881b1696 0x2ab429a8bbf0a6e 0x89451d8819079a 0x1c2c4ae89b49693) (w 0xf345a48445033a 0x2efc5f186571022 0x2f9c29a85370826 0x281440c8167155a))))) (q (q (q (q (w 0x2b4a4dac2251476 0x26f22b9c3cd0ae6 0x2a1c58484e7022e 0x13a40378b5895a7) (w 0x1a242f34b498336 0x2d2408e89bd04f2 0x207c569852b0952 0x40c2554ad382ce)) (q (w 0x1bc29d878b0336 0x15cc224841309ea 0x269440883cd1696 0x143c56945738e26) (w 0x1a3c300881b0ae6 0x28ec502881902ce 0x205c4b98bab0a9a 0x1d32569c9a5103e))) (q (q (w 0x195c4088573079a 0x59c4d28ad30d1a 0x153451d8a051032 0x207c40b89731756) (w 0x6ec5da876c8ae7 0x1c942b7856b033a 0x15545d587a70ae6 0x59c4da853d12e6)) (q (w 0x89440b87c3103e 0x3ec26645739026 0x117459344a18942 0x1114225849f08c2) (w 0xf3400b84a1098e 0x143c28283c6802f 0x26d62df85a28e9b 0x138a569c12117a9)))) (q (q (q (w 0xf1c4de83db0952 0x2c9e40b841b0846 0x168e2d183ff1651 0x14845dac519078d) (w 0x6ac07a8aee977f 0x146429c878b0292 0xeba5f1c4ed0962 0x1ec5bc436786ce)) (q (w 0x128400b844b09de 0x5e22e8461079a 0x29fa5bcc7070829 0x16e432a8b2b097a) (w 0x12e421b88a497d7 0xef42e18a7e914b 0x2fc62f8862897db 0x2dbe209852b16dd))) (q (q (w 0x2d925fac6530cf9 0x19fc1448bf784b6 0x1d2c2dc862b0c96 0x2fe630486550bde) (w 0x16a21e7c3cf0a65 0x2f541f385bf0062 0x205c20d8b27078e 0x2d92593c6090caa)) (q (w 0x19e433f864b06d2 0x13c43c585ed0b5a 0x15bc2b884ad09ea 0xf1a2f6c80d102a) (w 0x1dac4054bfb8bea 0x2d942b88ad10e5e 0x2ec415a828908b6 0x16e431586290c96))))))))) (q (q (q (q (q (q (q (q (w 0x13b430485ef0e96 0x277657d89dc9763 0x4be059812f030d 0x1c6438780170889) (w 0xd3c33d4017879a 0x1a5c3654afb8c96 0x2ba620d8ae897fb 0x2f9c29b81691379)) (q (w 0x2c144088b2707ce 0x20242d4880b0792 0xd6412a8b750f16 0x2d942e0867f06d2) (w 0x206c232838d0712 0x182432a8b5717f2 0x16fc3438678964f 0x205c32a8b2712e6))) (q (q (w 0x104c00b4b27844a 0x18044ee85e10dda 0x1f7440688150bde 0x1ca42f649dd844a) (w 0x2d2c00b870d0e9e 0x11943ee880d102a 0x1e2c5828808802f 0x2dd41b483591016)) (q (w 0x2fe620983ce8bdb 0x5e4088b57002e 0x12441c7806d0189 0x13325ffc5c904be) (w 0x1afc4ae8af916d2 0x104c5a587110e16 0x2ffc3408649079e 0x13d43b6878b008a)))) (q (q (q (w 0x26bc56c806f00ea 0x2f9c57488090202 0x110c00b868d0cb2 0x206c23285ed02fa) (w 0x20641e68a0513ba 0xe245b28811164e 0x5e1128813071a 0x6940d8891f0f4d)) (q (w 0x5e40f8813002e 0x2ab42fa83790bcd 0x3043b649af8836 0xe9257cc06f00ea) (w 0x7bc57c81b11232 0x2024079838f00da 0x96c130880b0f16 0xcdc5ba836906b2))) (q (q (w 0x26bc1e385c90cfe 0x5c32b8ba117ce 0x205c1c6838916ca 0x2c9c502822502fa) (w 0x206a00bc813103e 0x24662d685c30c32 0x179c13885ed16c9 0x19e433f864b0d06)) (q (w 0x17b41848b6496d3 0x178434185f70d02 0x10a448c8b690d1a 0x1fc34c8707009e) (w 0x1124250841300f6 0x1f7440683cd088a 0x1c4c4d28b271032 0x15bc39489c70e4a))))) (q (q (q (q (w 0x2eac2aa87a7034a 0x14f4112881712e6 0x1d40368afe809f 0x61c138827900de) (w 0x187c07885e7056a 0x246440d84e90bd6 0x170c200840f080e 0x1ee11286570b5a)) (q (w 0x7bc4048af90da1 0xd6412d82610f16 0x2d945ba806d06d2 0x1a0c2f3827104f2) (w 0x1ec33c867f0c96 0x13c408865716de 0x1ca435f89a5138e 0x6942b7872f0e4a))) (q (q (w 0x15442aa8bab0f4e 0x281400b853d12e6 0x5f44098817164e 0x5e112881f0ae6) (w 0x16a412a86850cf5 0x17545f183c707fe 0x182432a88170bea 0xe241c68b650b82)) (q (w 0x1b403780c4809f 0x108c475844714de 0x202203dc4130836 0x132406f81010662) (w 0xdd429c849d0956 0x228403d85e506f2 0x269438983a7056a 0x236439787251186)))) (q (q (q (w 0xe141c7880b0362 0x13c3458a9d0cea 0x170440d85a308ca 0x205c32a86091762) (w 0xe345b284ed0886 0x13e40882250712 0x1ee0d580f515b1 0x1e2c29089af1769)) (q (w 0x277440d846500f6 0x13c40c8a05079a 0x13b411288171022 0x26bc53d868e809f) (w 0x195c214c74d00ff 0x13e1128817009e 0x1ec1e68a3b1031 0x1484287878b1022))) (q (q (w 0x13b402789731756 0x204c2b9881f002e 0x2fe200bc225102e 0xf340c08445077a) (w 0x2e1a027c81107a2 0x1c45fe407b8316 0x111c010822705f2 0xc6c18c804f088a)) (q (w 0x3dc37386db134a 0x2284404878b0752 0x2dd41ac83691016 0x6743ee880d066e) (w 0x116c244881b0af2 0xe241c68b650492 0x15dc245876d1022 0xef41e78413044a)))))) (q (q (q (q (q (w 0x207c2a483d10302 0x2c843e14021802e 0x127429a814902ce 0x1afc4ae80f7099a) (w 0x1cb4388870b0f16 0x2064404804f079a 0x8433f86550cb2 0x604203848b0eda)) (q (w 0x116c221881107a2 0x89440f85490aee 0x1d44dd4021802e 0x2dd43e1880b1142) (w 0x1db4078807b066e 0x101c24589070cfe 0x8432b807f0302 0x12242bb819d1036))) (q (q (w 0x207c2a4838d0af2 0xf42010c017044a 0x5c0108a770a16 0x2df200bc225102e) (w 0x13e30c80218826 0x194a038c2ff0669 0xd6433f407b8622 0x19fa112c6550b82)) (q (w 0x1714315822784b6 0x51217cc5ef0c02 0xf040c04489808a 0x83c3294181877a) (w 0x2a3c48745398b9a 0x168e22d862e8ae7 0x15c22f6ca8f17e1 0x3cc0c14675925e)))) (q (q (q (w 0x24662f58b0c8e5b 0x19f221bc437078d 0x2aac3e149dd86b6 0x6740de81b10f4e) (w 0x18bc2f98bf694df 0x65a53dc6010c52 0xf3a57cc0910392 0x2bfe54f8b730782)) (q (w 0x65a586c4b1079d 0x1e9c3b681570122 0x6ac0db81c10f86 0xffc58a4b21833a) (w 0x12c44744b2788a2 0x1bc528893c96d3 0x5c5bd880e96df 0x105e20b83ce96eb))) (q (q (w 0x148428c8973078e 0x22945b485248a33 0x146420e8b27080a 0x2dd434686550cae) (w 0x5c4078817103e 0x148620c83c68a33 0x14ec0a48b531279 0xf2403784c7093a)) (q (w 0x24f622884551616 0x2c9e1de86490dbd 0x2d4e04680871379 0x2df625e84b511d1) (w 0x105a5c2c4f51709 0x2e341e34b878782 0x107457f4b8d92e6 0x29be5898a6e95ff))))) (q (q (q (q (w 0xfb401980290285 0x2e860a48b6e9627 0xe1c53d86530d01 0xf3c3448a9f0aca) (w 0x11441dd83bd0802 0x29ee20e85e1162a 0x15bc5d5c72b0c39 0x2ed61bc85369763)) (q (w 0x7145d84be392e6 0x2f8c23d876d1142 0x206c57f83851016 0x116c2f485eb0cae) (w 0x5c407841d0bc2 0x2ec63468817143a 0x207a5f1cb6b0a6d 0x178453d8bb10bde))) (q (q (w 0x1a3400b880f083a 0x205c50e86570caa 0x1466409851916ea 0xf1a528c10314a1) (w 0x16c22a49ef93de 0x29ee30584210bd2 0x17bc5a28a9d0a45 0x23a425889ee9763)) (q (w 0x2da25f8c405114a 0xf642284b698972 0x131c5a988f897ef 0x27bc24e80e30936) (w 0x205c4b988e90a6e 0x2e8224dc41d0c16 0x107447485370952 0x2c2c51289bc9743)))) (q (q (q (w 0x29ee305841d14f6 0x23a429b80e315cd 0x23e2573c41d0c16 0x52407184c716de) (w 0x182c4748537093a 0x234c2b648f9883a 0x2d961c98b6491a7 0x29ec2f0845b1231)) (q (w 0x203c40d85af083a 0x2d925b7c819002e 0x17bc4ff4b65872e 0x5c4078b6f103e) (w 0x1a3428c881d1026 0x2dd432d88170b02 0x2dbe0f18bd093ff 0x2dbc5b2c36316c9))) (q (q (w 0xb0c163869a96df 0x15bc3ef8bee8587 0x17ac30c874f125a 0x107453d85e108b6) (w 0x203c40d85af103e 0x205c2c0868d002e 0x207a163c65b1032 0x13fc3c582c71776)) (q (w 0x207440989ff09da 0x2ef2163cb750a32 0x18e418c47df8376 0x3dc1a28b8513ff) (w 0x1c94389872f0dc6 0x2e16080818694f7 0x1b2403781d10f86 0x126c1ec840908b2))))))) (q (q (q (q (q (q (w 0x2eee20e893d11f2 0x27c45b7876d0fbe 0x1a3440e8813066e 0x2eea5dec65d1012) (w 0x203c1d4880b16ca 0x1f7c3b64b65802e 0x236c5c847df96de 0x287c50d4b9193c6)) (q (w 0x205c5c88a7b1012 0x203c20e881f0d1a 0x29ee39388c7002e 0x19744048bbb13e1) (w 0x19ac46d83371032 0x2fc439388c71036 0x1a3440e841d127a 0x1cbc35f87250e26))) (q (q (w 0x27c640b8017101e 0x1c042da82c50d81 0xf4c404866d16ca 0x20542c7865d177a) (w 0x231c461881b0fba 0xfc440b8bf10e4e 0x24f424d847b0eda 0x1c94389868d083a)) (q (w 0x5c407872f0d7e 0xb1640e89f10c8e 0x28142d789190bc1 0x132400f82c51032) (w 0x1e2c4f88635098e 0x24f447c845b14f6 0x20445ba868d103a 0x204c28c82c71392)))) (q (q (q (w 0x5c407841d103e 0x1c4c39786bf1036 0x1f7c405401f8e4a 0xb16590878b14de) (w 0x204c00b880f003e 0xb142b6401f903e 0x272400b880f003e 0x207c4098519058e)) (q (w 0xb1622d890e803f 0x17845028a1f136d 0x207c20e801f0bde 0x2dd434682c71392) (w 0x203c40b8519103a 0x29a200fc813002e 0x106446042c78866 0x250c21a862887a7))) (q (q (w 0x126e23986050b72 0x27da28cc41908a1 0x106458f447388e6 0x2a741e345b58776) (w 0x148a360c5ef168a 0x2b42291c3bb0782 0x1cac2b847018b7a 0x15c23efc6190fbb)) (q (w 0x1c4c47c481589e6 0x15c439787250d7e 0x14f4573845b1026 0x206600b880f003e) (w 0x2d32460c4a70a69 0xf8432d84e901be 0x246659b857091f3 0x24f61e085fb16a9))))) (q (q (q (q (w 0x19542e083690cfd 0x1c945e68bd4936f 0x2e844de86b70056 0x12a429b845900b2) (w 0x2b9c474841d08b6 0x183c00f853d1026 0x26f600b880f07c2 0x13b44e4865516ad)) (q (w 0x204c20e8819079e 0x5c407801f0a7a 0x20664de8811103e 0x26d630783d91369) (w 0x5c407853d1751 0x182c00f8819140a 0x187a40cc017101e 0x26f62378aa90e56))) (q (q (w 0x55c4f48a510329 0x7140d7880b0f86 0x2726590878b033a 0x187a4f4c8cd1789) (w 0x2dbc40549f18b5e 0x1e2c5d987c30362 0x1e9c00b880f1642 0x14f440c881f1676)) (q (w 0x1db200fc813003e 0x2cec3d3801f1392 0x20644098017101e 0x4540ca401f903e) (w 0x142c2a383ce8edb 0x25144f747a794ee 0x207c2a48ae69027 0x7c40b818108ee)))) (q (q (q (w 0x19f200bc017101e 0x146c4a2401f8c96 0x2b220c0c57d0af6 0x10f4314481781e6) (w 0x195c3474819878e 0x27be1b2867e9393 0x17ec34586730c51 0x19ec25d86528ce7)) (q (w 0x294632c868e93ef 0x29be2378bab1551 0x19fa53dc10b0331 0x37c0fd4a9d8cb2) (w 0x5443f14ad18062 0x2c7e28684e895cf 0x12a4275844f0a75 0x2c861a48832889f))) (q (q (w 0x2b9a59bc27506f9 0x9e41be4ae782a6 0x13fc1a48be09677 0x2d9645d829c96af) (w 0x2dbe2ae8559078d 0xaee15b82bb0409 0xdf25bac1670a75 0x343f14b918606)) (q (w 0x1dba5d0c82d001e 0xb5c1554ba988ce 0x2e860048ba09757 0x17a25d9c2d9055d) (w 0x40c0cd4bbb940a 0x26422c4bbd82c2 0x299625c8a64978b 0x38e29b80e30a65)))))) (q (q (q (q (q (w 0xac24b0c0f512c1 0x7340cb4bcd85b2 0x57c3f14bd182aa 0x111a5f8c16317df) (w 0x20b45d04bf9934e 0xb841b183ae9743 0x195432d897497fb 0x13d450c883297ff)) (q (w 0x16bc5b04c0189fe 0x16841224b61857e 0x99420780c68b43 0x9641224c038196) (w 0x301e0ea83ae980b 0x18b2604c22f0555 0x23c5d44c0b8512 0x2e82404c8091252))) (q (q (w 0x265a1aec35d06c6 0x12d432849298d1a 0x30360dd87a29753 0x303e1f1808d08ad) (w 0x1b7a608c9730a69 0x114229cca7f0a72 0x2b442744a7f88f2 0x1a8c14e4c1389c6)) (q (w 0x1b6414f4c1584d2 0xf1c25c85348db3 0x29ae08b8a6a982f 0xa2460cc303073d) (w 0x3076193837c9837 0x7fa4aac9550751 0x12cc21b4c1f81ba 0x115a21bc53b0a6e)))) (q (q (q (w 0x45c4d049119222 0x30862548a5e9343 0x305a611c27317b1 0x8e41994c17957e) (w 0x7f40fd82b2984b 0x30a609e81f2984f 0x255a4aac33f12a9 0x4740cc475f8ebe)) (q (w 0x21f424087789857 0xc02616c2bf057a 0x17fa617c37d06fe 0x45c0ca4c31887a) (w 0x30d620585a89867 0x30de3ca81170f11 0x10da61cc3e10b55 0x30ee22c845507fa))) (q (q (w 0x17a261ec165032d 0x17ac2f24c3f883a 0xc741348a829883 0x27044454c438536) (w 0x1a563668694988b 0x2b8a366c2bf16b5 0x24461f08a631222 0x13a2531c8bb0535)) (q (w 0xc5a5adc40b0802 0x1ea623c6e70db6 0xbc52e407b8d0e 0x179a52ec4eb09ce) (w 0x312620d8537087a 0x305a625c2910bfd 0x313627584e707b6 0x313e0b080df0335))))) (q (q (q (q (w 0x31460ab85550a6d 0x314e08d8115124d 0x14dc62ac4b30955 0x310262ccb3918af) (w 0x2c0934c4184d2 0x313c62a4127800a 0x66a62dc53b0a6e 0x315c29d4c5d98a6)) (q (w 0xcbc08d8c1e98af 0x88443d4c5f8666 0x318e10d829a98c3 0x18a21f6c40107d9) (w 0x319e3028c658b86 0x31a62f184350bd1 0x1da24e7c2bf139d 0x1dd2635c0770102))) (q (q (w 0x31b663587cb00e6 0x1f7a637c4690c3d 0x318441447df88ca 0x2fe65fc857098c3) (w 0x4042644c7188ca 0x1f1c0d7877098e7 0x151c29b4c75907a 0x5540ca4c778836)) (q (w 0x18042f985e298f3 0x31f60808ac898f7 0x112a63fc465088d 0x32064318891079a) (w 0x1e8a641c2bf1071 0x312c2f14c85837a 0x2043e34c8798d2 0x18ec2c84c899072)))) (q (q (q (w 0xf3438988af098e 0xb4416580088b23 0xb4416587548c77 0x42404d81989917) (w 0x7f40fd82aa991b 0x2e2a647c00d0012 0x2e2e15782ab00b2 0x323a648c27303f9)) (q (w 0x3437b4c8f801e 0x1f4c00787d30012 0x3400787e69927 0x1f9a64ac8410012) (w 0x181c1554c978136 0x325e04a8c969933 0x20ea469c8d30cd5 0x58c3f34c9b89e6))) (q (q (w 0x158c1f44c9d82be 0x210c1e6883a993f 0x96c12a82aa9943 0x32960e78b9e9947) (w 0x178a653c9a70ae1 0x18341378ca98bee 0x32b630485a89957 0x32be233846f10c5)) (q (w 0x32c60b1815f0fe9 0x32ce0f9850b06e5 0x111a65aca8f0c5d 0x184452f4cb7934a) (w 0x17bc3154cb98d1a 0x30ce0a88c329977 0x26c04780950021 0x32fe04d819a997b)))))))) (q (q (q (q (q (q (q (w 0x47c4ca4cc1823a 0xd7c1b280089987 0x20c044899486bf 0x26942254cc5823e) (w 0x3326017819a998f 0x307c665c0a70335 0x332608e8cc8999b 0x1b2667c3cd1049)) (q (w 0x10ee06080c90876 0x283c2f386010bfd 0x334602e805b1892 0x6460af81030321) (w 0x17a23a0c60d0e81 0x328c6474cd384ea 0x2ca266ac38106fe 0x2ca62c383bf0b12))) (q (q (w 0xeba59ac4f51669 0x2c240914cd786ca 0x22c1544cd989ce 0xf1a116c2d3045a) (w 0x324a66dc4850916 0x31ea66ec2d5059e 0x102c5994cdf84de 0x19fa670c67b0cfa)) (q (w 0x194c25d83bd1666 0x5401c44bb99c2 0x1aa4102401587f2 0x2c4059827d002a) (w 0x125c1dd8498840b 0xfe61e0849284fb 0x186a24bc4650add 0x1aa615f84998b5e)))) (q (q (q (w 0x338e16f82e51925 0x3396263896d0889 0x1d2a673c98d0ae1 0x180c5214ce98622) (w 0x16e4301862a9487 0x33b63008bc299d7 0x18bc341825b0d01 0x18c2677c5c50c52)) (q (w 0x2a8433f868304b6 0x26ac28d8cef0d1a 0x171430a87d3128a 0x26ae452890e8d07) (w 0x33c62e287d305f2 0x26ae2e287d31355 0x11cc3978c6d12d5 0x71411086490ade))) (q (q (w 0x1da43e187c70d02 0x338c66e82e304b6 0x1f142e287d3056a 0x26ac6778cbb08b6) (w 0x1a3432c86550faa 0x14f434187cf19e2 0x1a3465d46838b8a 0x2a3c2bb47c38b8a)) (q (w 0xf34582878692d7 0xe3c3e581f101a6 0x1f3c487845b08e6 0x1f1c340864912d6) (w 0x338c171825b04ba 0x1a0c2e287d30f86 0x195c3e686590f8a 0x1d2a069c6550faa))))) (q (q (q (q (w 0x34e34180d30cde 0x1bb449682c50ae1 0xad4300862a858b 0xe3c3d181bd074e) (w 0xe3c64282c48cdf 0x171427685ef0cde 0xb141c287c6858b 0xe3c0f58180858b)) (q (w 0x17ec318838519c6 0x1f3c53b851f0906 0xbe42e287d3058a 0x34e1c48c9301a6) (w 0xf1a162c3591539 0x57429a466f891a 0x98c20585d08d07 0x24dc14f46778cee))) (q (q (w 0x1f0627c87c08f87 0x11524d5c41d08a9 0xcba22ac47f0126 0x197c3ca4b0586aa) (w 0xd5454e4c858f1a 0x13cc27c879699bb 0x1e7c27a887e99df 0x13fc3ca4cef99de)) (q (w 0x13fc3c34cf190d2 0x33d61a883ae99e7 0x33de1de83c10929 0x33c66778cf110e5) (w 0x33e63c984f510b1 0x15da67dc995124d 0x18343474cfd88b6 0x197c64d884699ff)))) (q (q (q (w 0x13cc3e64c9b8cb2 0x340632c865f0fb2 0x340e1dd8adb1269 0x341617182dd1925) (w 0x240c0b1815f19f5 0x67c3964d07823e 0x342629e85348e5b 0x23fc3b481c50f9d)) (q (w 0x20c4232882491ff 0xb6c1708ba09a17 0x343e2a589129a1b 0x2092688ca710af9) (w 0x11942b84d138102 0x345e2848a649a2b 0x346608181090fc5 0x287a50ec5871439))) (q (q (w 0x161c2c04a1f8b0e 0x1ee25e807a8b03 0x2d4a599c5891665 0x18045d24b538126) (w 0x2bee32c8afa974b 0x26d24cdc60d1335 0x180c5a749b58caa 0x314e08f8c52969f)) (q (w 0x31d21aec35306b9 0x78c5fe48ff91fe 0x168601a85a097fb 0x525ffc65d17fd) (w 0x180c38040158496 0x115630984548497 0x2db2380c10b1a31 0x182c28c4b6d8cba)))))) (q (q (q (q (q (w 0x1d5600787548a33 0x3022633c47918cd 0x19645af4c098c22 0x31d60848ca496bf) (w 0x30e2652c6011975 0xefc5f64c398c1e 0x31764818c5c97db 0x2c9a2e7c6570b9d)) (q (w 0x197c3af4b27878a 0x32ee4e08ce08ebf 0x17b23f4c3bb0fd1 0x182c57f45ed8c02) (w 0x16c62c185b095ff 0x32ca668c05919a1 0x14543d34cb3827a 0x2a400280aa8f4f))) (q (q (w 0x2ae32d8b4c8153 0x32e25a6c65b1871 0x182c54f4c398c26 0x24463078910953f) (w 0x2d5a611c00b1845 0x1dc2244b578386 0x1ef265cc3cd08ce 0x2d9a670c881034a)) (q (w 0x1bc5004b678056 0x346620e8c3a9403 0x346e43384670f05 0x18aa5afca7716bd) (w 0x225268ec5890b16 0x90a68fc867079a 0x348610783030de2 0x181c11c822b137d)))) (q (q (q (w 0x348e0a8876c937f 0x1742692c1b70f55 0x226a2b1c5a50ac6 0x1db22d2c8950b5e) (w 0x15da070c11501c2 0xef41e084b3092a 0x34a608581949a4f 0x34ae08a811b184d)) (q (w 0x216a188c3110cf5 0x2402696c77908d2 0x19746124901811e 0x178c63485fe984b) (w 0x34c60078c269a5f 0x24006800f0e45 0x327c2d54d339116 0x34d625a84e6993f))) (q (q (w 0x132091c0db0245 0x11f40f6404d881e 0x11040364d378902 0xe041bf8c8e9a73) (w 0x2cbe32c8b2e9a77 0x255a66ec9f719b9 0x197c3474d3d8226 0x31dc2ff85e69a7f)) (q (w 0x3c1004d418846 0x350e2c38009001a 0x7ea6a2c2fb0ea9 0x12d43294d47801e) (w 0x14e625e85389a93 0x28126a5c5af0cd1 0x18444904d4d8476 0x5340a586989243))))) (q (q (q (q (w 0x353e0ae85368297 0x35461be838b1a89 0x17926a9c08b0565 0xb846a24a7d94fa) (w 0xcc19942db85b6 0x8c46a283309aab 0xb0c37e4d578062 0x13ac1ff8a689ab3)) (q (w 0xac1994a6989ce 0x101433f4d5b805a 0xbec3294d5d880e 0x358611b82b29abf) (w 0x283a6b1c60d0bd1 0x178a6b2c7410c1a 0xb043b44d67851a 0x35ae06d86f69ad3))) (q (q (w 0xcba6b6c11912ad 0x34226b7c65d0472 0x8cc6a24d71893a 0x35ce32e83310666) (w 0x33726bac233193d 0x4841994d778b8a 0xb461688c089af3 0x1f2a6bdc1691715)) (q (w 0x107458a4d7d879a 0x35fe1c287da962b 0xebc2bc825d0d91 0x9d416846c983ce) (w 0x1ec2ba86809b03 0x13e407b88e09b07 0x328c6a148e1868a 0xd646a14d858612)))) (q (q (q (w 0x47461b4d87869e 0x252c1d14c378986 0x3400787889b13 0x362e3cc80090f32) (w 0x3636007800903f9 0x3c006800902e1 0x8844124d8f90be 0x1a345d54d9190c2)) (q (w 0x284e3008a129757 0x5a6c9cd1d191d 0x3cc3ca4d958c0e 0x8842ca4d978202) (w 0x1e3407a88268b2b 0x6ac3bc4d999b2e 0x340084d9b834e 0x3c00486f89b3b))) (q (q (w 0x111a442c885001a 0x224a6cfc29d126e 0x237a6d0c8330442 0x112a6d1c4970102) (w 0x369e1e68da58102 0x164a6d4c1010635 0x36b63348dab8c66 0x652654c2711951)) (q (w 0xafc1d34daf8056 0xcfc0d483a49b63 0x41c08881fc9b67 0x27be2e089ee9b6b) (w 0x1fb26dbc08110b5 0x1cc4dd4db98102 0x162433c4dbb857a 0x22844224dbd8b1a))))))) (q (q (q (q (q (q (w 0x96c1754dbf94b2 0x1ec42ae8ada9b83 0x363a6e1c50d10da 0x1b326e2c36106d2) (w 0x2eca515c33f1456 0xf342244bb3811e 0x29e61098a789b8f 0x65a4d5c60b1355)) (q (w 0x1cc3e64dc983b2 0xb3416989829b97 0x373621185e8859b 0xcca57ac4fd15e9) (w 0x1a6a6e7c23d021e 0x2be219dc3430676 0x564493434382aa 0x2be620e88588d37))) (q (q (w 0x249a5cec15d1739 0x5444c44dd181c6 0x374e04c82ae9313 0x2a4a6eac41d01c5) (w 0x10745854dd782a6 0xb5416789829617 0x17c420c85e49bb3 0x17c420d85e49bb7)) (q (w 0x377e23f857c9bbb 0x15f42bc855919b5 0x378e1648c6e9bc3 0x1a3a6f2c21b0639) (w 0x151c20b4de78c0e 0x23c3bb44178782 0x37ae1fe862e9bd3 0x32926f6c0fd0d21)))) (q (q (q (w 0x11ac6ac4def8b7a 0x35665e1897288d7 0x2b6a6f8c02d1809 0x145c66d4df38872) (w 0x23526fac5790af6 0x16fc33f48d588ca 0x271421e83c69bef 0x17fc53e49c58c5a)) (q (w 0x37b607c8dec9bf3 0x29da6fdc6d50541 0x15762bd857d0aba 0x18b26fec64908e5) (w 0x38062f78dff8c02 0x2712701cd990f99 0x37cc5db49c58972 0x37ce2a4857b0af2))) (q (q (w 0x15e2702c47d0c5d 0x23dc14e4e07928a 0x283c02f8c3a9c13 0x9bc2f2405f8bd2) (w 0x1b0c38e85009c17 0xa0c14685e48d87 0x19be243866e8e3b 0xc1e65d83070975)) (q (w 0x168a4dfc9bf1931 0x2e945c645a3856a 0x383608289269977 0x192c2e6840b0cf9) (w 0x290a57dc65915f6 0x19745794e0f891a 0x38462e383c695e7 0x37d2709ca770af1))))) (q (q (q (q (w 0x17438e4df583ca 0xaf403b829c8e3b 0x385e1a083a49c2b 0x2e1470cc6b71215) (w 0xaf45084e1b8682 0x237e46f85709423 0xe7a6a8c15d1aa1 0x53a70ec37d050a)) (q (w 0xa820a7c0030d6a 0x31235ac18711ee 0x387e15a88f788b6 0x38861d883b50999) (w 0x86c14b82b1002d 0x5a14bc2b500de 0x26457242b184ea 0x3896039891a9c47))) (q (q (w 0x50a713c3cd1405 0x9d46a94e29808a 0xf1c2e4867e9aa7 0x38b610d87409c57) (w 0x33ae148828919d5 0xf2c278846115b1 0x118604f82b28797 0x38926f2c69d1bc9)) (q (w 0x379435c4e25857a 0x226c68d88149bcb 0x1dd4232877e9c5f 0xa4460c4caf995e) (w 0x38ce25e8d5e9c63 0x38d619f80f71459 0x19ec25c840b0a49 0xb9431745258cfa)))) (q (q (q (w 0x1f1271bc4810b8a 0x2c843c64d139a26 0x296c3c74b2193da 0x3dc3c34a5b93da) (w 0x31ea71cc4c31b32 0x2040c34c7b84e2 0x363271ec0f51c77 0x17241e34d8d801a)) (q (w 0x1141b481429c7f 0x2fec29085e09c83 0xb7c17287548a43 0x2fee15e876a85bf) (w 0x339e15f846519cd 0x390e15f846516b9 0x391615e807713cd 0x391e3c083410edd))) (q (q (w 0xcba58bc2bf162d 0x8042f44e4983f6 0x39361728dee9c97 0x1cae24b872b15e1) (w 0x23d2727c2bf1911 0xdf2728c497125e 0x1052729c7551b1a 0x2c5c63f8497085a)) (q (w 0x150429f86fc9cab 0xa8436e89049caf 0x396629e856e8dbb 0x1f0e11087c31b8d) (w 0x231c72dc6370cd5 0x32e64d28cb89cbb 0x397e10d83370665 0x19fa730c29f0752)))))) (q (q (q (q (q (w 0x254c6d44e638b72 0x39960d883a912a7 0x1a6a733cd451635 0x23d444c469b82b6) (w 0x39ae1c4800c9cd3 0x39b60b5816902e1 0x3672737cd1d1111 0x394a6cec009001e)) (q (w 0x3922729c389071a 0x95c1994e4983fe 0x12261ab84889ce3 0x19f24efc9df0639) (w 0x7143b34d5f9abe 0x41437b4e73837a 0x12e425f813e9ceb 0x20941a088649cef))) (q (q (w 0x2e841a08d329cf3 0x2400786fe9cf7 0x3c37d4e7d801a 0x1eba73fc00d0012) (w 0x39c40a24e81837a 0x3a0e48f87aa9ce3 0x2112715cb271c55 0x28145074e859c02)) (q (w 0x3a260d287aa9d0f 0x3632745c15b0fcd 0x6bc3b34e8d8506 0x35a43eb4e8f834a) (w 0x3a4667087da9ad3 0x2fce0898bf31a79 0xbb6107821305d9 0x30367478c0d0ed1)))) (q (q (q (w 0x201a69ec11310e9 0x8846fd4e8f8702 0xdfc4034dfb8d76 0x3a561bf8e8e9d27) (w 0x253613485eb1299 0x81a74bc1a10f65 0x97c66e4e998846 0x1e740e188449d37)) (q (w 0x6c40d5878e9d3b 0x6c40e187869d3f 0x6ac0d287849d43 0x1e1c0db87a29d47) (w 0x222473f4ea39d46 0x38f42328adc9cff 0x3a961e6889095bb 0x3a9e3c984ff10c9))) (q (q (w 0x4be35f86b1025d 0x3672754c34f003d 0x16bc4214d9d8ef6 0x1e8427f889a9d57) (w 0x1e8471e87da9d5b 0x1e8427a88749d5f 0xd441078e9a9d63 0x21d475788669d37)) (q (w 0x22fa757c72f0d7e 0x15b42b78ea708ca 0x7043c348bf8ace 0x6ac3b24eb3835e) (w 0x24ca759ceb30ed2 0x31143aa4eb586a2 0x22645cb8d1e9d6f 0x219c0408add12c2))))) (q (q (q (q (w 0x363256ec4f50356 0x17a42c585f306fe 0x287c302841d0bc2 0x2dea53acadd14ea) (w 0x2b7453a8aff143e 0x19745b84a758986 0x29d61c28a7496e3 0x2c5275cc65d1005)) (q (w 0x34dc0f68bc70b8e 0x18145cb83af0706 0x282a0f6c35105c6 0x37409283e51ab6) (w 0x287c1198d73065e 0x8343058aff140a 0x4ac2b381ed0422 0x29d456e83510986))) (q (q (w 0xf0429441ed870a 0x29d623288989417 0x2b762b8846510cd 0x219c58ac08118e1) (w 0x3aee32f88749a6f 0x3af632f865910e5 0xd544e083811ccd 0x20423288de9ccf)) (q (w 0x3afe438885911bf 0x3a3a760c3811a89 0x223c7604e8f8696 0x3a3c447c2951636) (w 0x102c5fa4ec196e2 0xbec66e85cd077a 0x35da58dc3551636 0x219a5fac351041e)))) (q (q (q (w 0x3a646fc4a7594ea 0x3afc0908d779892 0x5ac0788a05041a 0x48408c820704f2) (w 0x2fa45b880f11d7e 0xdd41bb8d769bf3 0xccc198823105fe 0x28141a8820d1bf2)) (q (w 0x7b47608be916e2 0x219a6bbcb7b0356 0x1cbc35f81870102 0x35da6fcc89915ba) (w 0x32da6bbc1ed1d76 0x2fa265bc72508ce 0x7b46bb84ff1d7a 0x3afe1f084e89d77))) (q (q (w 0x3aec5b88b1b1d59 0x13fc75e812b052a 0x3ab2760c1ed1aee 0x14d24f7c4ed13de) (w 0x1ec1bb8ec3896a 0x19f425d8653160a 0xd44108820f09da 0x3b0475d89ef1d5a)) (q (w 0x4ac6bb84ff1d7a 0x246a341ed83da 0xffc2944653801a 0x19424f7c4e709d6) (w 0x2f9a514ca291a6a 0xe140f64d358a7a 0x2fd65fa8e6683db 0x1c920f6c1ed0fb5)))))))))) (q (q (q (q (q (w 0x164623285710b22 0x187a0f6c38503d9 0x351e2d7846f0582 0x26f26bbc7470c3d) (w 0xb8473e4e678582 0x3b062328dc69d77 0x14d20f6c1ed0f41 0x44c33e8a411c66)) (q (w 0x2c1419983770276 0x83c74d84bb075e 0x27045fa89c31636 0x226c1a982950cb2) (w 0x2a1a762cb7103da 0x223a62acbe718aa 0x223e0f6835316e2 0xddc2f38c490bfd))) (q (q (w 0x3b1e106833106ea 0x3c469e84f31bf1 0x3b145bd8e991d8e 0xd4c4e18b71140a) (w 0x2fa40f6888f15fa 0x34f60fe85e8911f 0x39f2484c9090539 0x27ac29d4df98f6a)) (q (w 0x32e439249eb8a6e 0x32e63c18e2f10ce 0x10742f4837913d5 0x198c65c88949c5f) (w 0x2e947178cb990ea 0x28141c18ec50ace 0x2ff432f868d16e2 0x39f60f6888f1d2a)))) (q (q (q (w 0xf0420d8b73079d 0x39f457f8cb89d8f 0x223c32f8e9517fa 0x2dc40f68ec5140a) (w 0x32e41c18c0c9973 0xdfc1c08eba9cfb 0x6941c187b5075e 0xd4c65c819d1cfa)) (q (w 0xe143ed838503da 0x1e7427a887083db 0xc461888cdc9973 0x16943c18e671131) (w 0x20c61e4e7d9132 0x392411e8c5e987b 0x3aee08d8b9e98bf 0x3b16662811f0331))) (q (q (w 0x3b2632c8b9717e9 0x34e2026c2650099 0x196458242938526 0x34e614a8dbe960b) (w 0x2bca61bc10d186d 0xc4c71c4af38c06 0x244632d89109b7f 0x2eca683c4c31a0d)) (q (w 0x195c48a4bb38c0e 0xf4e30583d2922b 0x11826edc60b1bb5 0x181471b44618c26) (w 0x375e0e48dd69c6f 0x1b221e1c3c30bd9 0x18346c245ed86c6 0x36160058c548d93))))) (q (q (q (q (w 0x349a690c3091a41 0x19746ba4d278962 0x38960d68e249aeb 0x31326ddc1ad1b75) (w 0xd5466e4c4d8cb6 0x12ee4e084ba99bb 0x4ba183c9c1060d 0x7dc102412f834e)) (q (w 0x340e1df8d02840b 0x27126a9c60d1aa5 0x196474d49c59a3a 0x3a6e5d28ec69c73) (w 0x46c763cd851275 0x219a765c1ed022a 0x104c20e8d1b17f2 0x111a766c53d0a6e))) (q (q (w 0x1e0c4338ecf88ce 0xcb41ba85e90826 0x334471780a7005a 0x28143008e9b0702) (w 0x15b439289a5172e 0x3b2c0cd806f1d9a 0x6740e581d502ce 0x159c14a8ec919e2)) (q (w 0x31620e5c1ed03a2 0xef41fc4cd180ba 0x72e1d581ca87f3 0x72c1d5c65f17d1) (w 0xdfc17188068397 0x201a717c381075e 0x38bc1a8834b8696 0x39220e5c1cb0702)))) (q (q (w 0x45432c8e9918b2 0x2c6c12c83330236 0x72c32c831116e2 0x7f2717c29503da) (w 0x39f2764c11b022a 0x33c40e58ecb96e2 0x674717856703a2 0x39f2717c1ed03aa)) (q (w 0xccc1838ecd99e2 0x7440ea819d0662 0x72c2b381ed0316 0x62c32c8ecc8317) (w 0x38bc0e881d5033a 0x62e0e5856703da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1188999232510689289),(11,1425454),(13,827042477460455760500823244872),(15,9335174032858675609781),(16,130857051201611),(37,4381495706021261461097490666356870),(38,128103306305670),(39,111229957072600614992216139),(47,8781677124059494170763),(56,1107986124788383891),(61,2007261),(63,16980558029),(84,927837191354318991),(85,1040450275608510671),(99,515043509127709532471063355532),(105,9335174030106943537182),(106,121508115734677),(112,9076626847212588228755),(113,14765605011),(118,544757696257681158551681302668),(145,6715326496793754263686),(147,963870386017198219),(151,1072082975572320985181528924174),(163,16712057063),(165,123615100178952994481725446),(167,19948530528354027813552134),(184,927821796849270862),(191,299598114081900267279946555406),(192,9335174022963675136160),(197,5111736737222944843119221210357807),(200,720663361822548110),(229,9298244486774964101167),(246,869295344000442415),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(258,24846642993039092099235815724867576661325478240270),(259,92918531571846),(260,95117554827398),(261,99515601338502),(268,136355885244595),(274,1121523315305275561),(275,9187586561773535633577),(276,10847144912192706764806),(278,788223404620783751),(287,819750800968704134),(288,1035927981531660455),(289,1035923583082487942),(290,1035927981128999046),(291,1035927981531652230),(293,1085497268072095913),(296,931039717331005828323848421448),(309,163830185680906),(318,1080987069898670224),(329,130302598029450),(331,130845172359183),(344,1400878),(349,122105197422654854925770786),(353,123616834470152191827386402),(354,1121523865061089449),(355,1026942225639629000),(358,7896017208799139078230),(360,1040437628540108969),(365,8412584592956965920913),(367,8892357563211104788625),(374,1080963428250927248),(375,1080969475564880016),(376,6789194545579405934697),(380,9335174032860353593513),(384,100067639189650),(386,116560246309013),(387,623997044508981743847139074215),(391,123708816728209),(392,76171514222283409998676151),(413,123617129618052973334986786),(417,113810125070481),(421,9298028309594804420776),(430,869296444452053046),(431,9187505475537685807239),(435,1121502421899804825),(439,1116998273120780440),(440,11806208971939372072977),(469,16174997687),(476,14794739153262386675778),(481,1085495068646342861),(485,3579060206902842753046),(487,120960642089162),(488,15101247693),(489,113813211979918),(490,12027736550504451858438),(502,1049465171377447046),(508,1008923428546789520),(522,181424519471114),(523,123709421117645),(532,9335174032859481186519),(539,1026935627563204762),(541,435806883542358030672054009992),(551,74356870938581184680190095),(554,1013423729169260689),(560,932341341542989959),(565,153824247165813226898073070772647151149090),(569,1085492868750647503),(570,1026937277300465809),(571,1026944424327389391),(580,65288746528717261354746001),(587,12987016787981905813536),(588,13577348635934797389872),(589,9187564043225576104141),(592,1540278906014392339),(605,623997044508981743847139082407),(652,114363102503110),(656,76473339767749355129921736),(657,1117015867454570701),(658,616568497505045712391198146712),(668,41875732796356714152737085205759328456),(673,30226576963107594317611036),(686,9187505493131415257245),(688,1139536064882999453),(689,614092617278964055144869986470),(692,8892357587952868163744),(697,9335137996365880893652),(704,16577749207),(712,279805884750272099218117746720),(714,31435871654542306642878486),(720,1112498521582665895),(721,1085498367649914929),(722,1135043460975173737),(728,2454431560583041301546289728946210),(729,7896026202252887867535),(730,1035945575999725773),(731,13282160193960348811304),(741,1117024664621465800),(742,1080992019110232232),(743,74660061754821750357098696),(744,1117024664621220008),(758,1013428676367556761),(767,1135039063399170220),(797,8412584591307564245127),(807,29319845722928921511723030),(808,136355885252788),(809,1026919682631073959),(818,1020099166546597742856454406176),(823,1085492868750647441),(825,626472924403076050965243756749),(826,1445708812606111776),(827,131957033476281),(833,14765670557),(840,14351864145614343323654),(841,71939572733228475556675718),(842,11031603344631304355874),(843,14942159955973048975366),(844,15089733908562725388294),(845,963856642323038294),(846,3449143),(847,34155991687204313848217632),(848,3514655),(849,3547439),(850,166580374143008),(852,111225640025577860217970735),(853,3350793),(854,3481873),(855,3514641),(856,3547409),(857,3547417),(858,14206428078128464511811598),(859,3383583),(862,9150593972441799458873),(863,3547423),(864,1139543212178481356),(865,2434136767347830231678982132613144),(866,3187015),(867,120956950569102),(868,1022418831984132266),(870,96718234826095207838384153),(872,10551974489564368805902),(874,3481903),(876,34155991687194967395319822),(877,3383607),(878,299601136580997818180438376462),(879,616568497505117774933978185928),(880,2810167),(881,3547447),(882,80273610948675),(887,1085498367650693293),(888,1040432681274720406),(889,2028448957264014187361744988487686),(890,14942313105852063088706),(891,711649014735487006),(892,1035908187906162790),(893,1080944184179867760),(894,15052993570294320398402),(895,702641815480746012),(896,716156463526002742),(897,3187019),(900,3023183),(902,3481935),(903,3514703),(905,3383639),(906,1544788004676763680),(908,3514711),(910,1071954029704241291),(912,8892357587952868188320),(913,1116972981198831736),(917,34156139369260889183739936),(918,10551785325185745502233),(920,3023207),(921,2941263),(922,139104597278829),(926,2271889873848535090615370251567138),(928,11745411214),(930,96218408804491),(933,139104597450972),(934,1121521666105204940),(937,3383667),(938,1026919683100868776),(940,1540347081171591238),(941,3449191),(943,69521167552049472674644102),(944,9076834028190153687187),(945,716158662750707862),(949,238048629882912),(950,824246703410593939),(964,684627416971264024),(978,1445717610041311280),(979,1121521666642092234),(992,4464634531228745654297),(993,255041945181199821217651351566),(1006,1661881594719895584),(1007,34156139369260888915304480),(1009,819735405792378934),(1011,864771402066083904),(1012,8781686124661746294989),(1014,14508844000472858901004302),(1016,7895922621110390145110),(1018,1008886590141939808),(1019,7822338331537795268742),(1021,24181431311140196295327758),(1023,23879015370781403396653070),(1025,16510673103),(1027,138550546104488),(1028,55011991501149145550733358),(1033,9335169519364047798472),(1034,12987052816778589241376),(1035,16926990841650492131713038),(1036,596759038582136555363808968904),(1090,1035926881885814886),(1095,5111776344956972370288863661522975),(1102,8264925050529462878257),(1103,200118431744044),(1104,864786795631353905),(1105,12322934001327489499206),(1106,125359158403281),(1107,1071970524325290126),(1108,9150233644884560453681),(1109,911181903773496907051444265040),(1110,11142049619144025038865),(1111,3383655),(1112,2629919),(1113,1445673074652561430),(1114,1121523865061351608),(1115,9150621011627119288416),(1116,9150621011629736509529),(1117,2629935),(1118,157784281055264),(1119,871584749913088801011032358944),(1120,120960574505107),(1121,3547457),(1122,1292568830941724704),(1123,3449209),(1124,1445722007819452472),(1125,9150593986187708997784),(1126,1026940026482163865),(1127,3383599),(1128,26599578134303431016497166),(1129,36574286124867380446691360),(1130,299615645461932311582263738393),(1131,36574286124865180886564896),(1132,12986944725439260139551),(1133,13872496542763753201752),(1134,2892063),(1135,279803768576604364068803043350),(1136,4464580488031405129753),(1137,8855473062466563088465),(1138,8855148803293056737310),(1139,3481959),(1140,14765670607),(1141,1026940026280878283),(1142,71939498959765728715653262),(1143,1508768004556062768),(1144,11142297321521979711530),(1145,3023151),(1146,11806425149669892284448),(1147,6493907013966452818001),(1148,1040450275608486035),(1149,12987016787981636935697),(1150,74357350589983389159465095),(1151,1008911880251637793),(1152,1013406134097330321),(1153,968374535870169230),(1154,11437526296992653131814),(1155,1108003719860527254),(1156,14508844018487257410519054),(1157,226503757856800),(1158,121508920557632),(1159,139104396050640),(1160,8523422700980246069390),(1161,1026944424863858842),(1162,1121523864993988761),(1163,1139543212849643722),(1164,36574286156395326617550880),(1165,2398292919958622093326),(1166,16912719936),(1167,1286208),(1168,15503909039),(1169,14765211723),(1170,1013428124329910414),(1171,963850593868234838),(1172,135801498624166),(1173,55011991514685236757053486),(1174,3514721),(1175,2892097),(1176,3579082725450198679584),(1177,1085473625417785504),(1178,1085491219751575712),(1179,2744623),(1180,15033671776),(1181,138548264124550),(1182,1139547061341618381),(1183,1026944424931369167),(1184,9335079445721024561305),(1185,1040449725382910154),(1186,1139536065151606984),(1187,139102114128026),(1188,1139536065151107226),(1189,1445681871819423758),(1190,71635164107590728847581198),(1191,8301989711202151415872),(1192,1445722008624758840),(1193,11843201539279130247199),(1194,19647073926779507122053142),(1195,968375087236792470),(1196,1292563883072208918),(1197,16980418780),(1198,3449175),(1199,2810143),(1200,26599578080260235488075790),(1201,3088727),(1202,1292563883072307222),(1203,1035929630799093894),(1204,1292563332980850710),(1205,8892357587952868196564),(1206,2810191),(1207,9150548936445525671993),(1208,9076838516396282732694),(1209,139103523545288),(1210,9150593984536427307062),(1211,2892119),(1212,963876435008340014),(1213,113810192195723),(1214,1135013221050490926),(1215,8781582520977380950175),(1216,2892079),(1217,963869287847886934),(1218,14315123807345938333762),(1219,788217906391629963),(1220,720663362091032723),(1221,87971601784979),(1222,194068164771872),(1223,10671538318),(1224,1108004270018576531),(1225,7084265876919165763648),(1226,7932924192900087103622),(1227,130853696299174),(1228,96217938968715),(1229,15839346863),(1230,932341340804694166),(1231,2398292928205429145614),(1232,118208238706835),(1233,100616052662419),(1234,3383631),(1235,2892111),(1236,29319698112943135964528654),(1237,13960339598),(1238,2744607),(1239,16980394189),(1240,14832279698),(1241,589322330480304826479157575814),(1242,1121523315976560841),(1243,1121523315305160857),(1244,13208413754460270542886),(1245,19647110820264355939139598),(1246,34155991763778151360233489),(1247,614091105974070521880817033386),(1248,136905708314808),(1249,1107986675685073043),(1250,8892402621749917253808),(1251,3481969),(1252,16712057047),(1253,15973564589),(1254,1135039063399211180),(1255,34156139369243293977493518),(1256,968361341596418201),(1257,7084382987553988771984),(1258,1035929631336022183),(1259,1026938926702100680),(1260,8781618566818641854599),(1261,65289669010057027776749704),(1262,9187586568370605449369),(1263,16624574905800796888285198),(1264,74357239914028594850168982),(1265,13872496542762679066649),(1266,135797739929686),(1267,2398292928205697581070),(1268,74357350589983389159514265),(1269,9298167931629888307354),(1270,1116976274834137143),(1271,614092616688564651548300476566),(1272,13577348635934461657136),(1273,14765670559),(1274,972895731106103367),(1275,76171514222283411609288884),(1276,9298271527616330195098),(1277,13872496542762075086873),(1278,1112502365711941710),(1279,11437508292489815449622),(1280,87421509361679),(1281,13208332681418425950255),(1282,1884387),(1283,130857051578507),(1284,130857051201579),(1285,9150593986187239162008),(1286,611615225895481759578772078736),(1287,130857051480203),(1288,96718529974000387191210001),(1289,139104396001450),(1290,139102985822317),(1291,7084261359569871495198),(1292,136905774252086),(1293,1139541562776854730),(1294,16712130787),(1295,16577749175),(1296,1139536064144818376),(1297,118211057238163),(1298,14430060691),(1299,7933032307880124096655),(1300,9150693080772875026582),(1301,279794095952431733781381193750),(1302,2398328961401299927062),(1303,68916704763853643288092819),(1304,14765670547),(1305,626472319460447307794946252942),(1306,139104060407989),(1307,130853629173902),(1308,1071952929991499918),(1309,2040039),(1310,139096073543773),(1311,9113659957393749131406),(1312,134704537428114),(1313,1085497268072218825),(1314,609136019315345003808002588806),(1315,71939646596776409152430217),(1316,11946770591),(1317,1855617744771940408),(1318,1013416029702013078),(1319,1085491220020134095),(1320,16712057015),(1321,1693481561116835896),(1322,65591900464948588764602508),(1323,1080959577744744497),(1324,1080943079768596527),(1325,1116998270905163831),(1326,74357424376962983069401231),(1327,74357424376962983069401222),(1328,1135012671294611612),(1329,1445681871819456550),(1330,1026944424931434696),(1331,1108003719927357575),(1332,74357350617011035043365014),(1333,118208171499662),(1334,8855301946026721869968),(1335,34156139337730741036646417),(1336,1026944424662982860),(1337,74356022203704008348475417),(1338,1135039061317918801),(1339,1121521666642092236),(1340,1116998273120706712),(1341,824246703410585742),(1342,15839346858),(1343,8892402614052329169094),(1344,125359426871496),(1345,11409768499),(1346,8117288055794293702795),(1347,1720459),(1348,74357424232830200660017286),(1349,609136019315326981712374816902),(1350,106115020226720),(1351,1085492869623087313),(1352,9298280544712330510548),(1353,720663361889640587),(1354,123709555318944),(1355,9150598488137598763160),(1356,106115221528736),(1357,123709823721632),(1358,1121523865061097655),(1359,1135039062660997324),(1360,9187577558422571786409),(1361,1013397337668722827),(1362,954875282531164297),(1363,3579082729848245190688),(1364,12987016787981636993041),(1365,87971601817742),(1366,16980222106),(1367,123705729687699),(1368,13960339654),(1369,12986944727638752886809),(1370,1121530462063894697),(1371,1121531563521802409),(1372,1108003719927636118),(1373,8154384215269987958920),(1374,26599578134321574636158998),(1375,14094540954),(1376,86446313615642170845552665),(1377,1013430876196315281),(1378,9076870067984033980582),(1379,139104597278893),(1380,16926990841650492131688462),(1381,4464634531777360625696),(1382,8855450584058294812829),(1383,124808664072351),(1384,116009685147786),(1385,1040450275608289415),(1386,34155733486843123370377230),(1387,9187564047074940551344),(1388,29319698144468883111936022),(1389,1026944424662892697),(1390,106394770212904169143730208),(1391,29319698112917294823981070),(1392,5756068777307792465944),(1393,1040449725517127830),(1394,932341341543014542),(1395,6715331001493094449206),(1396,139104194674893),(1397,716156463458951310),(1398,29319698112943136233275424),(1399,29319698112917294823981078),(1400,13577312604388730871887),(1401,1085494518957400233),(1402,12987052816778052313120),(1403,1035925232752582790),(1404,117661367976014),(1405,626472924366146514227314466984),(1406,1107986124989735047),(1407,1135039062661054671),(1408,869291496448458889),(1409,15973769431),(1410,1121502422369714342),(1411,299615645646426784365235789894),(1412,1108004270019068039),(1413,130855844044935),(1414,990911229396148426),(1415,34156139369260888311283782),(1416,74357424381469331744735432),(1417,569517707961641409315949715604),(1418,279803768576604378913216659487),(1419,111225344855148633803726895),(1420,1121520017039089872),(1421,5111783788617578445600711366787240),(1422,10551929453568162258970),(1423,9076811512392046551190),(1424,1116992773347090489),(1425,13208413754460270772294),(1426,9076622340315030012054),(1427,76473745677191467822153941),(1428,9076870067985376264398),(1429,1121530463808970968),(1430,87971601694743),(1431,1121502422369616022),(1432,15101214925),(1433,1080992019110232231),(1434,29319845718421472788291606),(1435,11946811546),(1436,14094516363),(1437,11946639499),(1438,11437373169657520209951),(1439,74962293209726508034818248),(1440,16712081639),(1441,207262304370720),(1442,139104395927753),(1443,123709354016928),(1444,6774933939408913403992316054208591),(1445,100949475365906288218857546),(1446,1040455773166624934),(1447,1121528814205984976),(1448,87971601760395),(1449,932325396946477102),(1450,1139547061006074068),(1451,544988887400325145),(1452,1504311682318065678),(1453,1108013615867830422),(1454,4169450593402942259232),(1455,75264635309063060177035447),(1456,299615645461891771489036132384),(1457,4888650045273050160963861810184224),(1458,1445681871819456526),(1459,1108003719927160967),(1460,14564368591),(1461,125359158263965),(1462,1040449725516931207),(1463,1026944424931295389),(1464,1892535),(1465,9298240007917235052746),(1466,14094516383),(1467,34156139369251542462447686),(1468,224305472954378),(1469,2015439),(1470,16443416783),(1471,1040450275608092807),(1472,9298240007917234913482),(1473,1108004270018969623),(1474,10551929453568162258958),(1475,120960642048205),(1476,6774572421017909044438524787998786),(1477,8781442908838840983698),(1478,9335174027361922941128),(1479,130857051963547),(1480,12148097178),(1481,9076770979995601518727),(1482,15973802167),(1483,16175128759),(1484,1892567),(1485,15532703509395867631641),(1486,14765645981),(1487,720663361621205127),(1488,819754099772031030),(1489,15532703502796717482006),(1490,16175087821),(1491,931024605758134528723592339478),(1492,136355885244596),(1493,9113777046037332312230),(1494,13893157006),(1495,9076770979996205572249),(1496,9335169526510806311126),(1497,1085463728873529489),(1498,14765605035),(1499,1139547061006074073),(1500,1540295399897227286),(1501,130857320399018),(1502,87421443268750),(1503,1121521666105114777),(1504,1085498367919333575),(1505,1085498367919333552),(1506,8781582535272575656075),(1507,8892402627796627103889),(1508,74357719601440901564014758),(1509,1504253408134668358),(1510,8892402596457726746766),(1511,1139547061341618388),(1512,123705729720462),(1513,61146942257473754413815136910865662018),(1514,1040450275608019079),(1515,12215279762),(1516,100066967896210),(1517,1067464724332101778),(1518,1504313881341321230),(1519,1445708812874612768),(1520,3579082729848245256224),(1521,1026931779137937562),(1522,14765211787),(1523,1802379),(1524,2015473),(1525,76171514199764864455123160),(1526,9298280544712934490313),(1527,6715331000392441970742),(1528,819742553758810166),(1529,534855084556336815274632355976),(1530,623997044508986247447370457262),(1531,8781690624962771632329),(1532,29319698112943136232964110),(1533,1950094375933706257),(1534,106114214731921),(1535,1112516116586635318),(1536,9113511280876987007001),(1537,70427603630808318149271692),(1538,1049465169229701254),(1539,869295894964723857),(1540,1040428282691272873),(1541,1085498367919390893),(1542,711654512695975969),(1543,8781618567368733237383),(1544,1139536064144801946),(1545,9076770979995400331402),(1546,1950152650117210126),(1547,1026940026146586778),(1548,1135012671227527324),(1549,1135012671227568284),(1550,824252201505603735),(1551,98416425255046),(1552,74357424376960780288024710),(1553,100067303440523),(1554,1040432681274695830),(1555,8781438389294415822982),(1556,67707852650140067815456912),(1557,968361891486351495),(1558,67707557569739948162424879),(1559,869294795050401938),(1560,1135039063399309484),(1561,968361891486474387),(1562,74357719596929604415701158),(1563,968361341193633816),(1564,8818512056613516525702),(1565,8781677113613797769358),(1566,87971601719435),(1567,130857052004522),(1568,130855440588843),(1569,767614103938161574013628104726),(1570,135255299653752),(1571,1445686270402904102),(1572,124258572648602),(1573,138554573168844),(1574,8523422700980447428758),(1575,116009148244110),(1576,139101778206877),(1577,824246153117778006),(1578,14362493067),(1579,117661301424274),(1580,963881381267652747),(1581,963881381603262606),(1582,6752224487990373728342),(1583,74357461130824695478894730),(1584,8486511180284925698087),(1585,1360178899908419626),(1586,9187564047075276095689),(1587,1121528814205788361),(1588,130857051988138),(1589,711647911263723535),(1590,927828394320977935),(1591,13577312602188029493265),(1592,34155733468823776722681870),(1593,12617969311018801094687),(1594,87421443252359),(1595,15101173914),(1596,87971601817750),(1597,16175087789),(1598,26296202859679909463449614),(1599,12322934001327489499150),(1600,827016490278240978391219650574),(1601,7600923311624432263215),(1602,1112472676616028184),(1603,1135039063466459306),(1604,7600923336362504347663),(1605,68915892971992665942253714),(1606,788217906391621767),(1607,71939498793112749145948328),(1608,96218744242310),(1609,810742502202261534),(1610,864790096045736000),(1611,7084337941660231131200),(1612,1085464278964977830),(1613,9113556364152797864000),(1614,864778550032515136),(1615,609138438938087858917432672390),(1616,8486466149785069477952),(1617,1071958427885191337),(1618,139104396050608),(1619,1508759207389298720),(1620,139104194674861),(1621,139103388950701),(1622,1108013067185733798),(1623,1080977169931051089),(1624,1008893738108371040),(1625,4401815256244570643064535781703824),(1626,72846562326920966499369136),(1627,13023838208638473871374),(1628,8855401009271242760281),(1629,76473745654671270527910088),(1630,788217355763310608),(1631,788217356300238983),(1632,968370137823658119),(1633,7932924197847889428614),(1634,7932924197847889485967),(1635,1860030081779941390),(1636,968383331963191431),(1637,510083890325488161882828259462),(1638,510085402036187522577743298694),(1639,7600878270131204579382),(1640,963854992451690635),(1641,130857051963567),(1642,71939498851664492171223210),(1643,1121502421899878560),(1644,609131789255712092908820824210),(1645,1026944424327389329),(1646,76171514222283409998667956),(1647,132506319184045),(1648,1135030261868929055),(1649,8892141388778314014750),(1650,26599578134329822517215302),(1651,34155733468823776118824992),(1652,139104395952309),(1653,136905372786861),(1654,132506990485680),(1655,1117015863091470423),(1656,1117015867252736089),(1657,5829855740962542395422),(1658,869295345208991904),(1659,1080981022584717456),(1660,7896134288640320413774),(1661,6752183951195412414550),(1662,123709823844433),(1663,2015407),(1664,9113515818012256182302),(1665,1085491218744606873),(1666,8892199937224012447774),(1667,968374535870070918),(1668,14094123101),(1669,8855364996965891448886),(1670,7121262966551994310710),(1671,1026944420837302426),(1672,8412728725739174199456),(1673,7600878300365559554063),(1674,12987016787981637378080),(1675,1026944424931434711),(1676,1071982069532541070),(1677,1135020365459497041),(1678,132507124932784),(1679,1135033563759697991),(1680,6752323578178969976966),(1681,824246703410618515),(1682,7084252339176946802713),(1683,8855450582408893153424),(1684,824246703410593945),(1685,71937838563618769689755786),(1686,8265069165717538734161),(1687,9298240007917234651306),(1688,4827778040735130712100415426609286),(1689,1116991675178483832),(1690,1138781),(1691,5111677285572139992328991894929439),(1692,1080969473349263407),(1693,8781677105915471716520),(1694,8781668103662005731462),(1695,15973671095),(1696,623994323687950262101926428811),(1697,124806650757288),(1698,1026921332368310440),(1699,111225640025575111036100625),(1700,138554908500148),(1701,13872496542763753201720),(1702,124806315171975),(1703,14765605021),(1704,1026921331764297885),(1705,96218408689799),(1706,9076694401758298161287),(1707,74357350450360254094172295),(1708,76473450493255292292931760),(1709,1107986675684991111),(1710,1121531561172869304),(1711,623997044508873647560477565107),(1712,8781474434036232470663),(1713,124258371362986),(1714,124256559349899),(1715,1071980968007803050),(1716,8855148803289835233310),(1717,5829869268256850755614),(1718,968375087236792467),(1719,1040432681274720431),(1720,10335526995),(1721,8523422683936205406358),(1722,589329282504815960585776996486),(1723,1855545175863590960),(1724,9076766459352336089223),(1725,1071953480082866331),(1726,7600770183740147687454),(1727,12953305118),(1728,127006546452649),(1729,9187523507530797351073),(1730,1753227),(1731,1121521114201645228),(1732,2398328957552807952398),(1733,810742502202212376),(1734,1026919682631098536),(1735,927840490828922958),(1736,8486430115490425069607),(1737,72846562092705195218010280),(1738,16175194158),(1739,963853886832238615),(1740,963870386016215063),(1741,1008885483583037465),(1742,810742502202146832),(1743,24181431311148993462222862),(1744,9150620988537844391975),(1745,279803768724178316658479456278),(1746,12322780866295170981919),(1747,100949106358957323512569887),(1748,11437373169657520111647),(1749,1612352995009028134),(1750,113652235457524654890483750),(1751,720663361889624199),(1752,1441214007527989280),(1753,1441187618577702937),(1754,968367938397724810),(1755,8265069139324829949967),(1756,23878056036510077672480790),(1757,2398328957001978265617),(1758,136905708314840),(1759,711652309847171095),(1760,8855301948225745174700),(1761,8302030247994227081244),(1762,9187406391946964574286),(1763,12322888959833724805134),(1764,1013416029702013070),(1765,7895918079570966880271),(1766,130857051701387),(1767,9076838516946373910663),(1768,8117531273812396523606),(1769,8781582520977380950155),(1770,14765645971),(1771,87421711687819),(1772,8892294512816187367510),(1773,132505044361386),(1774,132507124736170),(1775,1013428677307007121),(1776,8412728726285708402833),(1777,13577312602188029632529),(1778,1292624905967648790),(1779,16510754991),(1780,7895994680903249608720),(1781,8892402627796157391024),(1782,117570471175457090184601610),(1783,1139543212379472041),(1784,1049465169229701263),(1785,9335169519364047372441),(1786,1026944424863801489),(1787,9187586561223780016312),(1788,810742502202245148),(1789,10588894999310626013198),(1790,76473745672688417816322255),(1791,132506990543024),(1792,139104395854000),(1793,7896026205551489368087),(1794,8892402627797768069296),(1795,9335079445721628868768),(1796,1292559484488859662),(1797,1071986467243679917),(1798,64684283546847403920375894),(1799,1085497268072161425),(1800,8892380107599735521449),(1801,9187505493132220924064),(1802,11142189240628413808657),(1803,1441218405574565920),(1804,157784281120800),(1805,36573216069575572493426702),(1806,9298023803246062305434),(1807,5350195369497797992497),(1808,188022327369750),(1809,932341341543014539),(1810,292759816382890001),(1811,108202661326189092844003375),(1812,65288783422201560281809041),(1813,42041886295828317110631647530169335977),(1814,11745214503),(1815,5111697116794495112064599774208047),(1816,1135037411111624860),(1817,1135041811104325811),(1818,3210026233041166532633),(1819,1121528812259319953),(1820,9298280515571983720617),(1821,10551893420373096783894),(1822,86441406191725022686732313),(1823,9187528012779088347305),(1824,75263602025642968384438417),(1825,34156139337725794375295008),(1826,2914878323463230324753),(1827,9150404794861318774800),(1828,9076626847211648532614),(1829,8781559999678762795142),(1830,1139543212379414673),(1831,62266763971508573785415695),(1832,279803768724178326555694850080),(1833,139103523111066),(1834,4103816289604221638392339583088330153618685962),(1835,123314123386407213708361757),(1836,1585388571379499040),(1837,1693419986250825779),(1838,1896081969482498099),(1839,1107986123713880103),(1840,53175245728218750939590761496292098062),(1841,9187586566722344911032),(1842,240186664156269352916145717279),(1843,34155991763778151293124625),(1844,96723363809083132045811744),(1845,1139536061594402955),(1846,113260100632654),(1847,130857253077104),(1848,609131788111892356002198266006),(1849,702640713217089569),(1850,55314186107630342338822174),(1851,8154420235271450837128),(1852,9150512902143969075257),(1853,74960116241692341310070841),(1854,5111781310923741823174392727068704),(1855,1080962878159519856),(1856,7600761173241754034209),(1857,12885426204),(1858,9334989355584454524992),(1859,130857319915659),(1860,7084252339176946802719),(1861,7084256874667915132992),(1862,1026919682966642856),(1863,1135013221386084520),(1864,1135030262004154401),(1865,138551418519720),(1866,16913014952),(1867,8264843959342521901073),(1868,111611772813446),(1869,1135037963149426893),(1870,8855301930079440609313),(1871,864774697848676383),(1872,711652310518341665),(1873,711654513232846881),(1874,8855473044873370263623),(1875,9150512885652569923662),(1876,9335174032858675601589),(1877,8486367031562886520896),(1878,1135043455740551257),(1879,874061837958248487659334131744),(1880,1135024764042879065),(1881,711652313672720417),(1882,1085473625350676640),(1883,74355727118865170120900728),(1884,15503843511),(1885,824246703410520199),(1886,135801967935574),(1887,9076838534540707881110),(1888,100949475365906288218857486),(1889,134704940097690),(1890,7932924198398517723281),(1891,138552827592838),(1892,824252750724522122),(1893,5111781310922007829231464029216800),(1895,12322861933837510909966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520818,get4 s2520818 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520818 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c62fc65d18bd 0x7b4717815f02c6 0x7540ce8eca8317 0x62c1aa81d119e2) (w 0x62e2b381ed0396 0x334476481ff06f9 0x65c0ca876d0056 0x7b40c58e2f82ce)) (q (w 0x17fc21e85368317 0x16c02e838114fa 0x59c4818d5b03f6 0x197c199895705fe) (w 0xd447474ecb823e 0x72c0f68ecb06a3 0xa1c6c6418b8316 0x62e1c2818a8397))) (q (q (w 0x26520f6c2e119e9 0x16432f80e11ab6 0xa1e08f81950332 0x76467ac18b1101) (w 0x33460058cd09d1f 0x3a3a765c1d91101 0x31b44b04e8f870a 0x3b363ed87a11a3e)) (q (w 0x3b4643a8b7b16e2 0x287c43a8aff1d99 0x1e82766ced10cba 0x3b3443a8ed189f2) (w 0x11f45584ecd9136 0x1cc4b083c91a3e 0x2e5c3ed87830f42 0x3b4643a8ed11d9a)))) (q (q (q (w 0x33d40f481e71136 0x1f52747ce8f033a 0xe147474d7d9afa 0x3b4e2a485769d1f) (w 0x33d276acb7d19ed 0x38cc2bb4ed7870a 0x2dec53b8b5f092a 0x9642e48b0507a2)) (q (w 0xa545fa83111636 0x7a41aa86591382 0xe145b88ed71d1e 0x2c6e3868dc68623) (w 0x38ba5afcdd70fe9 0x2d1c2934bf58622 0x149e54b84950afa 0x2d1e1818d210659))) (q (q (w 0x1e1a690c545151d 0x67c3de4ae195c2 0x3b345708e8f8fb6 0x1f5c0cf87b89d9b) (w 0x2fd41c18ecc9daf 0x3a560f68e949d9b 0x3b661c0837f1a65 0x3a561888e951d99)) (q (w 0x29942bd88eb079d 0x8442f6851d0a2e 0x3a541bf8381100e 0x15f22f6c31119ea) (w 0xb9c76848eb95b6 0x34146998d8b033e 0xebc1c1837f1bf2 0x220475a83810696))))) (q (q (q (q (w 0x62c1888bf50bda 0x15e428b85688697 0xebc1448e928ad3 0xc4475a834b06a6) (w 0x7ec582434b8bda 0x3adc004800d001e 0x2704331837f1c72 0xebc14483550cb2)) (q (w 0xe141a583550622 0xd2e710884c8623 0x31e2be8a55018d 0x3400781fb193d) (w 0x15242bd45ed8012 0x8ac306899694ab 0x2c1617f81fe932f 0x18341c082751a5d))) (q (q (w 0x18443474bf5940a 0x2fd4682c65d193f 0x34ea5fac311103e 0x5c3038d1d132e) (w 0x37e61d68bf50622 0x30343bc8e970f9d 0x38861bf897c981b 0x364a71cc60d0bc5)) (q (w 0x5c16b8607151a 0xa144df4a8d9d6a 0x85416e80170522 0xc446fc8bf5151a) (w 0x2204279887485bb 0x26fe76b879c8623 0xcc412983810ea9 0x47c17688790666)))) (q (q (q (w 0xbb632f81d503b2 0x61c059812d0cd9 0x1afc358812f118e 0x11a463787510e92) (w 0x16943ed878310ce 0x2264096c89b0f42 0x2204097c1e918da 0x197c5bd819d05da)) (q (w 0xbb615a818b05ba 0x42546c19f0f65 0x4845708d41034e 0xdd41bb82ff0fb6) (w 0x31b41978333025a 0x226440381ed04a6 0x2a641bf838319ea 0x281415a82ed050e))) (q (q (w 0x4b616e865f16f6 0x4be0ce812f19e9 0x7a444c82c10f05 0xebc765812f1102) (w 0xb7432f8b7b025a 0x4b600b83510316 0x4be43084690ef9 0x4b20f6c3c91705)) (q (w 0x4b616e865f19fe 0xd458f8cf5103d 0x44c19982530486 0x2202143c65f06a6) (w 0x79c6bf881f111e 0xa1c1d7819d03a2 0x197c096835319fe 0x11bc3b2412d85ba)))))) (q (q (q (q (q (w 0x2dc4096428789fe 0x336c53889e0825b 0xeac16e42ed890a 0x21f2096c385025a) (w 0xb7644b887109e6 0x2b621a8c5491ba9 0xbfc6b6435388ca 0x223e0d78aa8903f)) (q (w 0x26424f0c1fd1a5d 0xd245b04a998232 0x1f9c37d87891553 0x2c7e6c28ae18df2) (w 0x2e0e3f383490f11 0x2fd674f8ea10f8d 0x5a67ac2570485 0x4b42b38cf1163e))) (q (q (w 0x7060e08770963f 0x35060ce8e2f17e9 0x5a58fc12d163e 0x83c5304d6d9cfa) (w 0x1db419681c90486 0x298617f811502be 0x14f46c9ceaf0ad9 0x281457f80df1462)) (q (w 0xa6c72782a09bf3 0x2b764968adc9c9f 0xcb410d8e4f0dae 0x2bfc1be82691bf2) (w 0x35b4530889902d2 0x5c17f8a05025a 0x29862b38cf1163e 0x29840ce89a317e9)))) (q (q (q (w 0x19b2530c12d163e 0x230c46388f51d56 0x2c7e2b8872f0e4e 0x226457f8a751a82) (w 0x4b45308337002e 0x2986502856719e2 0x29d664b81c51979 0x58c64e81c30f11)) (q (w 0x2fd40ce8a75032e 0x32f60ce8bf51346 0x2cda6a0c275190d 0x3b1c6b6c2ff02d2) (w 0x7243b64a6194c2 0x29f46248c4a9bf3 0x5ac21182791897 0x4643af4e7d940a))) (q (q (w 0x39f4570475f85fe 0x4b43af8ead002e 0x2d444ca4e9394c2 0x3a4c0ce8bf5023e) (w 0x197c0968cff0ebe 0x29d40cc4a6194c2 0x1c253ac19d0216 0x24ea4b3c9c312ce)) (q (w 0x4144b34b519cfa 0x2d465308b5112cf 0x1bb2749c1cf1315 0x281457f83a715ba) (w 0x212415f8b510cbe 0x361256ec017025a 0x262c3ed4aff8cbe 0x6740d88aff1276))))) (q (q (q (q (w 0x4b44248a6115ba 0x5546944add96a2 0x6f40d887b90fae 0x2b7656e889895ff) (w 0x2d4667f868d1a81 0x29d256ecadd140a 0x44c67d4a759316 0x259c73e89271a83)) (q (w 0x3a5632f83109cfb 0x13cc53085671cfa 0x3a5467f4a6195ba 0x29d60ce8a749cfb) (w 0x159c56e8e7d14c1 0x10745b980e294c3 0xbfc522807095bb 0x39ae1c68e6a948b))) (q (q (w 0x114a73ec42318b1 0x14dc26e897308f6 0x3a56043841f0a76 0x108c74bc68914f9) (w 0x1f9c757c27917ce 0x286e50d80e29d6b 0x164441c841d0c16 0x281475a875f1076)) (q (w 0x1e3c27f88430b5e 0x3b2e1c787aa9d8f 0x3b1e3c78ec7036e 0x20ec4b38b491325) (w 0x13b42798c9b134a 0x11bc6a38e670e8e 0x34a40cd81cf0ee2 0x210c2d78c9d0216)))) (q (q (q (w 0x41462a87e69d9b 0x26c40a14c558226 0x107c4a38537119a 0x104c2f58a7c9363) (w 0x20e458a87df1da3 0x39ac1ab80451362 0x21043f38e7d04f2 0x16bc733877118aa)) (q (w 0x107450d4c559086 0x1a342c888391daf 0x31543af89671076 0x3b343e385af140a) (w 0x1f9a62ac843002e 0x315662a816b02d2 0x15bc217816f0a85 0x1ac449681850162))) (q (q (w 0x351c3a8874f0d7e 0x22843b8807308de 0x10be41f8837002e 0x2fca450c3571c51) (w 0xd5c022848903b6 0x1f9c21784a31cd6 0x20ec4b3811309ce 0x13cc27d84fd1936)) (q (w 0x3b343e38c5509da 0x76e4218841002e 0x34a43e381a51d95 0x564745442f833a) (w 0x32743e381a50f56 0x3b1c0ed842f0913 0x1d920edca61025a 0x16bc5b08e670692))))))) (q (q (q (q (q (q (w 0x238c1a48b1e885f 0x61a217c42f0f36 0x20433288e38d6e 0x2a9a58fc2bf08ca) (w 0x76c00b82bf1a6a 0x14f406f8a3096c3 0xdcc13080c898ab 0x66c19681ef1b82)) (q (w 0x15c410d845b18aa 0x1bc467892d0536 0x2a9c4f386e70dda 0x9a41c7842f074e) (w 0xbfc1be838904e2 0x159c0968b6115c2 0x5c0ed82bf14c2 0x5ac0b48ae0885f))) (q (q (w 0x10be00b812d085e 0x1d94332807311c5 0xa1e27f82bf050e 0x2c7c75387991d29) (w 0x33c408f8787050e 0x5ac07884ff0ace 0x238e1c781f2850f 0x2b860cd81950106)) (q (w 0xf5e1eb8947078d 0x20422489a50cc9 0x128c1eb8ea708ca 0x1e6415f8ae10f0e) (w 0x13a41e484e709fe 0x5ac276856719e2 0x32143af8789050e 0x10bc27984ff19e2)))) (q (q (q (w 0x29842b3812d0626 0x1e12143c1db002e 0xa1c0de81c3071e 0x279a143c1db14c2) (w 0x10be1be83d784d2 0x44c4a3c00b1cf9 0x236c50a86a895c3 0x119420e88608d53)) (q (w 0x24b429b86a90ae2 0x1bb429e88c7138e 0xe9c55386e90dd6 0x5c0ed82bf14c2) (w 0x28563738db08d53 0x351e0c18c558d6e 0x17ac0378269139d 0x182c2f086930bd2))) (q (q (w 0x26542c88171083a 0x16bc6a380f119f6 0x59c10086f90dee 0x1aa40a48b6102d2) (w 0x21622c8c01703b6 0x1f3462c8b1f083e 0x2c07881130216 0x16c74b85368d53)) (q (w 0x7c24e7c19b00ba 0x7c61ab8e711142 0x39ac2c5842314f9 0x139c251830503e2) (w 0xdf41c789470cbe 0x4b435489cf04f2 0x76c53080170ace 0x164427984ed050e))))) (q (q (q (q (w 0x1aa60898e0c83e3 0x1b9c19688cf18c5 0x9a46c683a706ae 0xdf41c4886d071a) (w 0x1aa467d82ff0ebe 0x76c15f8a6103e2 0x16442798287002e 0x1aa40b48cfa83e3)) (q (w 0x164427981f102d6 0xe3c3d141f1850e 0x6741438a611a52 0x76c0f881b1037a) (w 0x58c0ad87a2850f 0x1aa60858e748b23 0x22860af81550dfd 0x22843d181590ded))) (q (q (w 0x6f40d882870b22 0x2d5a0edc1db03e2 0x4b4422879d1a6a 0x2ab446641f183b6) (w 0x26c452f84a317e6 0xccc67a800b071e 0x39ac1ab89470cbe 0x29840f88ae11112)) (q (w 0x176434541f183b6 0x14f432182878a6e 0x26c61a48b571596 0x3a4c0378a59133d) (w 0x298c1d349cf8336 0xf3447b8aec94c7 0x104c20e8863015a 0x1b45318a591436)))) (q (q (q (w 0x2bdc67a89cf155a 0xcb43468a1f0436 0x1e741ab810512ce 0xe341348d8d1362) (w 0xe2443882dd071e 0x1bec17f875f06fa 0x298400b856703e2 0x2244444812d108a)) (q (w 0x5a437d41f183b6 0x76c0f888f782d6 0x67457f8e9c83e3 0x4b40ed884503e2) (w 0x127429e864e83b7 0x187a0f8c53b0a6e 0x7043c7464f8fba 0x6746948a930383))) (q (q (w 0x1bdc35481948fbb 0x6dc3c746a98f12 0x54c0cc87ab0216 0x1f1a4b3c059033a) (w 0x1a3419949b19d12 0x54c0858784939f 0x2b8613b8dcc9437 0x76c5028aff8c1a)) (q (w 0x2d866a08788963f 0x9d45f9c2ff06f9 0x33d60fe837c98c7 0x4ac1b94d4183fe) (w 0x2d8472482070416 0x2bb25b0c4c30cbe 0x11941e687df0042 0x14ec20e8a5e9a8f)))))) (q (q (q (q (q (w 0x373632f81190952 0x76c706cc631a81 0x10747364e29963e 0x183413a8d471ac6) (w 0x16bc100892709e6 0x38a40b486f916c2 0x1be60ed812d163e 0x26c40de81b10f45)) (q (w 0x32f453a838f1363 0x2c7e2aa853494eb 0x1bda354c1c30d51 0x26c424481590362) (w 0x4b453a86f8997b 0x38a20edc1db14c2 0x240a0edc1db11ee 0xff41f546f9812a))) (q (q (w 0x1074305869291ef 0x1a645e58b788d27 0x1f41e684971696 0x2694496869310ca) (w 0x1bc11186e70dda 0xafc2178a63074e 0x224c42a8801103a 0x9a439180cd10e6)) (q (w 0x1c8c17f8c6306fa 0x225c0968847128e 0x33fc40e40cd83b6 0x1cbc46183a7057e) (w 0x21945f3853d092e 0x1c8a111c65f16f6 0x225c06682231b9a 0x33609681db108e)))) (q (q (q (w 0x88e0af81630e45 0x5a4349c16b0e45 0x1c8a066c0cd03b6 0x1e043ec8d231bae) (w 0x6f40e281b10f76 0x76c42380cd033a 0xc245a340cd825a 0x20063af8b6083b7)) (q (w 0x181c16a822b0555 0x318c73e8e0c903b 0x29d632f8a9894c3 0x29c05d80b91c01) (w 0x3b24717841d131e 0x284c69f85e104f2 0x356254cc6010bde 0xad468e8b478d12))) (q (q (w 0x2ea25b0c53d154e 0x20e25bcc74b19d2 0x96c1964bcb9942 0x8441e38bc315ee) (w 0x76c14285d9100e 0xbfc06f84a706fa 0x14d429b8be71a82 0x2bde5028ba50c02)) (q (w 0x39c0ed8177073d 0x39e17f837d050a 0x33c40828ec91b25 0xbfc1be80e7020a) (w 0x14ec4008d41083a 0x2bdc29e8017150e 0x39e0968567019a 0x131c1e48a7f1a3d))))) (q (q (q (q (w 0x21d427987150c02 0x162c13c8be31002 0x12cc2f085e90aca 0x14f4073849d0a56) (w 0x18042b3812d15ee 0x39e50280cd174a 0x18040738ae11c19 0x331a073ca05019a)) (q (w 0x1c9441c8c891796 0x41629e856d16c2 0x2045a382b5085d 0x326c680886d10b2) (w 0x10741ba810509e6 0x2fa45098d3f1532 0x14d429d84130c02 0x3340738a05025a))) (q (q (w 0x2de40664105802e 0x245a0bbc10501ce 0x4140bb852b0c02 0x39e0738a05019a) (w 0x181c347865f14c1 0x1042073c0cd01ce 0x1142082c5c7154a 0x5a449d417788e6)) (q (w 0x180450280e7140e 0x281c0fe4715819a 0x39c0b486011426 0x39e0668715140a) (w 0x1c560e281c30ec9 0x6743ee810b1526 0x1f7435487e68fbb 0x6740be876d032a)))) (q (q (q (w 0x58c0de88a08d53 0x70c50d44898912 0x1644b38199037a 0x56c65e47dd833a) (w 0x6f437f48019362 0x1aa43ee87e702ae 0x1f6a354c19d1346 0x26c448f81b1071e)) (q (w 0x39e09680e70d52 0x39cc3d581bb0ee1 0x107421b8ab08d53 0x228669384aa8fbb) (w 0x2e3a48fc3090659 0x1e1a4b3c60b083a 0x29f24d1c7d71552 0x35ca2fcc2710bf2))) (q (q (w 0x16242e88677041a 0x286e139837c8cef 0x2986005816b18b1 0xf3a460c1611181) (w 0xdca21ac3c1086a 0x7fc72483350216 0xdce105820703f6 0x18a2549c27505d1)) (q (w 0xdf254cc5890b16 0x464610432b8656 0x10041f54ae18cbe 0x23d415f894a95ef) (w 0x2de632e837296c3 0x23e460982011699 0x12a45184b4d87c2 0x2f0e15f861a971f)))))))) (q (q (q (q (q (q (q (w 0x2cc2609c4230a65 0x178a598ca7109a2 0x107c5304c2186f2 0x32866df8e0298b3) (w 0x1b7a229c52b08a5 0x88448245398a72 0x32f60dc87648dbf 0x204a5cfc11d173d)) (q (w 0x1e4a663c50312b6 0x6fc3b34d0189f2 0x1b7c4484d27836a 0x32f43c246df9062) (w 0x278610489e0997b 0x158e0fd82070ac5 0x2f924f0c20113c1 0xa2c036416582ca))) (q (q (w 0x206a145c0c30192 0x6fc00846df8dbe 0x97c1418a929037 0x2a4e31685e30c52) (w 0x1bea5f2c1d30af1 0x138a6a0c15f02c6 0x17ac5aa4d4787fa 0x364e0b18aa29ab3)) (q (w 0x2eb26dfca0f032d 0x162c2f04dcd87ca 0xc2c0774e038b0e 0x1782714c13f028a) (w 0x3941be4e2f8872 0x32f66938cbc9ccf 0x13a2738ca5b1041 0x7aa739c02f0056)))) (q (q (q (w 0x68c3b34e758226 0x1d43c14767835a 0x1e5c6cd87ce9cfb 0x7143ba4d9b9d66) (w 0x1f1a744c85b1072 0x3a2e3d5878f033e 0x15ba74ac1a90f09 0x32de2338077196e)) (q (w 0x1c543cb81bf0ef1 0x3a5e0e187f48e2b 0xb1274ec02907d5 0x3cc6d14eb38b8a) (w 0xe444034ec78356 0x68c74a439197fa 0x3b2e245857c9d2b 0x3b3624581e50af9))) (q (q (w 0x20e43e581ad0ee9 0x3b761ee88fc9db7 0x1f3a76fc2b51a39 0x26c441e87b30346) (w 0x3b864ac81829363 0x1f5a676c5ef19d9 0x2e4a771c7cb08ca 0x70441e4b938242)) (q (w 0x7a476541c18e2a 0x3b9628489449d97 0xea2740ce811071 0xb8466b4ee79642) (w 0x1e246c9876499af 0x349a774c1b50372 0x1e1437f85911546 0x1e8a2c8c17d1dd2))))) (q (q (q (q (w 0x32f2693c787036a 0x164408e81990112 0x3a5469345919342 0x68c4244d279d16) (w 0xb046bb4e8b8f7a 0x267a6bbc8cf08d2 0x4445ea4e958442 0x3bae0aa89d09dd3)) (q (w 0x1b32776cdd70f11 0x20943c981c317be 0x2f7e42d883910c6 0x2c42777c92d092d) (w 0x20c2778c4b30972 0x125a779c8910442 0x256471d49819302 0x122c0eb857c92b3))) (q (q (w 0x11a403b86d89deb 0x1b6642287711a72 0x1da277bc0f312b1 0x2baa3d1c7a30372) (w 0x3a0442d4aeb821a 0x1ee40de887c9d03 0x20a40d887c49df3 0x3bf624880c49df7)) (q (w 0x3bfe30085c50c51 0x3c0641c89bb0f95 0xab23b3c7670f45 0xc6c15a806f0436) (w 0x1afc37183a9030e 0xac15942ad9186 0x1e8e17f832703fe 0x1f126b0c02b1ac1)))) (q (q (q (w 0x2a3a650cd991942 0xd46aa4a8f8b0e 0x3c0e4af84cc9aab 0x1042782c3cd0999) (w 0x912783c02f0046 0x8846dc4f09805a 0x32646f882ae9b73 0x372e6e587769be3)) (q (w 0x1122785c075030d 0xc346a441ed83da 0xdaa786cb2b1cc6 0x117c20a430d861a) (w 0x21e043845686d7 0x30222bc9c50af9 0x2042244f0f83de 0x3c4e23780b29e23))) (q (q (w 0x173278ac9ad18fd 0x38240c34f1796b6 0x1bca78cc0731c13 0x2b5a067c4af019e) (w 0x14434c44af8c06 0xa7c14e80d1003a 0x1adc4678e3b030a 0x17f4605401d8102)) (q (w 0x1a663248b2a8bfb 0x12ba379c9a70add 0x297a56bcb4f051a 0x652605c0070ec2) (w 0xa7a78dc1550392 0x1a8c7304e5f9cbe 0x35409f4e619186 0x58c59d40d58af2)))))) (q (q (q (q (q (w 0x10e621c8a7c9677 0x386233ac4650ce9 0x22f40c24f1d8692 0x3c7e2fa8a7c917b) (w 0x2ebc272865b07d5 0x26a623289a8975f 0x3c7a790c1d10329 0x1a746d444198832)) (q (w 0xffc5584f1f8d72 0xb044564f23880a 0x3c960e68c78915b 0x1d02793c1670a6d) (w 0x2640ff4f29846e 0x36c1be4f2b88c2 0x1c741594f2d85fe 0x9cc1938d450556))) (q (q (w 0x39c423471d8c1a 0x8dc17f81fa9e5f 0xdf2798c3330662 0x18440a343238646) (w 0x28dc51c800c828f 0x2f5c59b4f3384e6 0x3cde38484469e6b 0x3ce632c83590661)) (q (w 0x1f9a718ce3114f9 0x2e3279dc11d022e 0x3c42243c48d090e 0x116c2224f118792) (w 0x192c184867c9e7b 0x3d0606987d89e7f 0x3127a1c3891305 0x19644ee4f458052)))) (q (q (q (w 0x340048d3093bb 0x3d1e1848d8c9a63 0xd861b483611b19 0x11cc1e38b4f0b69) (w 0x37dc50245b598ce 0xacc00b4df7943a 0x3d2e49b82a09e93 0x3d363c780f71041)) (q (w 0x24f2738cb211ce1 0x336c2bd455b8ab6 0x33fc00b4f4f83ae 0x15e27a9c0811ea3) (w 0x381a7aac55f03be 0x15e27abc1d71dea 0x381a7acc55f039a 0x1dc2234935926a))) (q (q (w 0x104c0a487fa9c0f 0x1ffa7adc5331822 0x17bc65d4f5d8292 0xbe632a82f89977) (w 0x192c17c8ceb1b1d 0x26d43fb4ceb9656 0x3c00680090bf6 0x11cc56b8b4f1a86)) (q (w 0xbe42c6864b19d6 0x284a006cb2b0d32 0x171454c8d431b1a 0x6122fdc605121e) (w 0x2814509469980e6 0x17bc31685fb0506 0x2302141cf3f0c0a 0x2e322fdc3c712e6))))) (q (q (q (q (w 0x195c3f485ef18ce 0x181454c800d0506 0x1d2c2c68dfc8507 0x71415a89308b1b) (w 0x21e43bd8d1d0a7a 0x25ca3bdc84112b6 0x120423e877b08f2 0xa0c2c6860508b6)) (q (w 0x163632c8ea88507 0x363c50282711425 0x32ea2c6ceb30b1a 0xa0c2c6477b90be) (w 0x3644531458d801a 0x19bc7448275101e 0x33b46328573056a 0x1dec13483bd0b86))) (q (q (w 0x17bc41c885f1426 0xa0c2c68a050c02 0x2f7c407400d801a 0x178c6e2827519f2) (w 0xb145508ab50d02 0x15246c7885b0b92 0x34345838d0a7a 0x26bc42f8b8d0712)) (q (w 0x233c37383a28507 0x203c6c882bf0536 0x2a0a2b9c26904ea 0xc5c3e5858d82ce) (w 0x1b9c4aa86db01e6 0xafc3d783a3036a 0x38e4407838f1b22 0xcdc6e287930ae6)))) (q (q (q (w 0x15e47404573904a 0x1a1c53185c3833a 0x203c6c882bf1072 0x178c1c7826904ea) (w 0xb142b9867f0d1a 0x218c41c8d8f0b92 0x217c5c68389001a 0xa0e1c68283135e)) (q (w 0x15ce07981a912a9 0x96c13080c5195d 0x16b42bb868110b6 0x271c30e861b08b6) (w 0xe9c4cf86eb00de 0x19644318d91057e 0x964494477b956e 0x203c651868104be))) (q (q (w 0x2f9c14985c30ef6 0xe246c78ab70d1a 0x343448685071e 0xa0c2fb85eb1072) (w 0x17643448bb484b3 0x966502828304b2 0x18446bd8c091ca5 0x363c2e082268507)) (q (w 0x9d41c682831e7e 0x1332113c65510be 0x6d43898a2b0c7e 0xe3c1d187af0dce) (w 0x218c15f885901ee 0xa0e3c988251072 0xa0c1ed807f078d 0xcdc12a85a90792))))))) (q (q (q (q (q (q (w 0x26dc55b867f0c92 0xe346c785c1044a 0x89c40786090712 0x217c00682590caa) (w 0x89e15f869e844b 0x20e212cc02f0e81 0xb2430e42839cf2 0x170e0a48b368b83)) (q (w 0x1f323bdc3c91959 0x1ebe0d181b91bd2 0x15244388c7f10d1 0x18341558c1b1bb2) (w 0x39429d85350826 0x1bc0b6837d0606 0x1ebc1d386e7134a 0x57c05088591076))) (q (q (w 0x1ebe04a809b124e 0x294166860d0555 0x1fa620e853a859b 0x1c00580e5059a) (w 0x6140a4837d0606 0xe9c37386b70f9a 0x1c42166c06f1076 0x203e0dc87f78ed6)) (q (w 0x230624086050c59 0x9d416b8cd5075d 0x155c43a49318c02 0x1f346e58184936b) (w 0x166c37789829533 0x9d46ec82ab1812 0x31d46c989268ddf 0x2b5e43487cd155e)))) (q (q (q (w 0x1e52595c38510e9 0x6d40de81a315ae 0x21d256bcb2b1076 0x2b5c3d88b4f871e) (w 0x6ec1c187b095af 0x21a43bb81c51076 0x42463c4bb595ae 0x152c2bc4c1b833a)) (q (w 0x6b41c1883a98cf 0x2b5c3bb8c1b0f9a 0x4240b381949837 0x306c3d881a10f9a) (w 0x306e56b8777033a 0x1f340aa8daf17a1 0x1ec40ce8bb5034e 0x1ddc60d87950366))) (q (q (w 0x2dbc2b44bd195ae 0x4dc5424c1b9a06 0x6544938c671b86 0x1ec43e6869b1316) (w 0x6fc0dc81ad0f2a 0x2ed45e88b2b1076 0x4de0ce8ad70eee 0x5ea34dc8c50309)) (q (w 0x12fc07740e981d2 0x83c10982ea82f7 0xdfc1c0898285d7 0x19e4186867e897f) (w 0x23d40408b64861b 0x2d642d448c5857e 0x3024159825f00de 0x10ba542c22f0c22))))) (q (q (q (q (w 0x3c40378a2d05ea 0xaaa516c195032e 0x15ca56bc2af1e12 0x3c44c74573857e) (w 0x1bc09b879512aa 0x1fc40cb4bb5857e 0x1fc65de81cf18ea 0x66c0848c59124d)) (q (w 0x1ddc03b885902ce 0x8845da8bbd0fe2 0x1fc60378811104e 0x2ed635186e31885) (w 0x1fc63f88b2b1075 0x182c5ddc41d1775 0x1b9c467829b04d2 0x8842c7813711ea))) (q (q (w 0x2f4615f808110b2 0x11d451084b71625 0x26ac5d68bbf114e 0x21b41e9860b083a) (w 0x15cc3ca858f10ea 0x20ec5e8896f0442 0x21646e5806f104e 0x20443f887cd0102)) (q (w 0xafc4cf43d39656 0x88409b883b0fe3 0x2cac589c811104e 0xfec01c43d387a6) (w 0x21642348e068073 0x152429b8413083a 0x1b3437389a502ce 0x7643ca87771076)))) (q (q (q (w 0xfee09b81d303ae 0xfec4a4c1671291 0x21b4413887507f7 0x25bc5164c439022) (w 0xe8415f81671476 0x21bc4088827026e 0x12ac072842e98f3 0x3c9c29d806f0a9a)) (q (w 0x30ee0b3841d1876 0x14f43458ec316a9 0x216458b84970bd6 0x24b40b38a3b1876) (w 0x1bac3768609138e 0xe1441d82bf1b62 0x21bc408886d026e 0x21d4621886907a6))) (q (q (w 0x152424b88689877 0x26ea621c1370a7a 0x4dc3ca8ca1067e 0xc0265dc7cd104e) (w 0x14d41818cd581ca 0x1adc0c28149085e 0x28ec4b788f50dce 0xafc61d87cd026e)) (q (w 0x21bc4088b2b1076 0xf946e8430387a6 0x3164675cbad083a 0xc0c037808110b2) (w 0x21bc61d87cd1022 0x11d45fb430387a6 0x25cc6218859083a 0x21b439786090a9a)))))) (q (q (q (q (q (w 0x21d4181876b1887 0xafc1e9886f026e 0xc0e4088b2b1076 0x21d267cc46f0add) (w 0x33e44348d938a92 0x1dac39787770a7a 0x4dc41d82bf0606 0x2d526e1cb2b1022)) (q (w 0x1a2c4c189b71daa 0x116c30e85eb146a 0xe341e88adb0aee 0x21bc30a886d10ea) (w 0x1dac3a88cbb07a6 0xafc61d83031b96 0x2cac40881371076 0x52c54c43d39b86))) (q (q (w 0x38943d886b701fa 0x1c7c280838f0cca 0xfdc1dc86fd10ea 0x187430f84ad085a) (w 0x21a4447846f19f2 0x1cbc3a8812b07a6 0x1ddc6e5876b1976 0x2cac41d82bf0606)) (q (w 0x1fbc4358c3b0f9a 0x20444138137109a 0x223c00a8f128607 0x250409e85768773) (w 0x21b422d846910b2 0x187c01c80b2827b 0xe42a4813c8073 0x37b435383b910d2)))) (q (q (q (w 0x14407e80f3043a 0x36ec4568cbb16c2 0x1fbc3e68dcb1532 0x1adc15f8827109a) (w 0x1ab44e386e7119e 0x23d4376892d0dd6 0x4dc4088303066e 0x21b41fd40398eee)) (q (w 0x4f601c8811104e 0x66c10c806f085d 0x28b40f9813906d2 0x1a2c4c181670a6a) (w 0x17ac184838f071a 0x11bc67c861d0a7a 0x1ddc01c813d10d2 0x271c15f83a1104e))) (q (q (w 0x23d4376892d0dd6 0x4dc4088303066e 0x73c51d836e8073 0xc0c1d0886f18f2) (w 0x9a42c641398072 0x4e4110829b062e 0x1b6c46782bf104e 0xc0c19b88f50dce)) (q (w 0x250209cc1371022 0x204650885903ca 0x209c1108b130636 0x1b9c36d83a110da) (w 0x2044181833711ea 0x4e43e68039026e 0x28ec6fa836e827b 0xc0c1d0886d1b26))))) (q (q (q (q (w 0xee628e8ecc8433 0x21ba1e9cdf5128a 0x4f601c813d0432 0x17ac20e8b1710b1) (w 0x310c51d8b55079e 0x23d437589c71186 0x4dc4088303066e 0xe41de813d10d2)) (q (w 0x209c5e88b128073 0x204418183370742 0x107472a88588433 0x1440a585370e0e) (w 0x61414e80fd0292 0xafc42687ef1376 0x1b9c4d288cf0d6e 0x1bb449686eb138e))) (q (q (w 0x21621fdc13711ea 0xfec037808119d6 0x1ec401c897317ce 0x20444368827169e) (w 0x8644378303066e 0x4e43e6813d10d2 0xe41c2883a8073 0x106c4cd403990ea)) (q (w 0x37dc5c641398bea 0x1a1433e413d9c72 0xabc1298f428433 0xc0e13a860d0e82) (w 0x21a422d8d930aed 0xc0c0378c7f088e 0x86450e8d630826 0x4e45df813d0bee)))) (q (q (q (w 0xcdc01c886d04ea 0x209c19f879512de 0x358a09ec9a51076 0x260a10cca1d083a) (w 0x19fc324838d1c7e 0x106410c867d1e7e 0x2efc01c886d04ea 0x21b409e88590832)) (q (w 0xcfc3ca896f066e 0xe413a883b104e 0x27c181413d90ea 0x38c3248927158e) (w 0x107462c8039079e 0xb0c3a1889e8433 0xfdc578861f0502 0x216423285710d86))) (q (q (w 0x14f429f85410432 0x4dc42687ef10d6 0x21d43a383390682 0x209c19f813d0e4a) (w 0x26aa10cc96f1076 0x216422d87770126 0x86424b856f19f2 0x1c9401c813710d2)) (q (w 0xe9a049c7b1027a 0x24c1e987770592 0x21d4373886d026e 0x209c19f8795027a) (w 0x242a049cb4f1076 0x4f641d8093026e 0x94c0c2806f0e81 0x5240b38d7b0f9a))))))))) (q (q (q (q (q (q (q (q (w 0xe2417a8983166e 0xc5c13a860d071a 0x4dc09e86b70db6 0x24e0498039104e) (w 0x21d209ec23b08c1 0x360450240938126 0xe1425f8d2f0433 0x24c306838104ea)) (q (w 0xaaa049c0390c2a 0xa5413a860d12f2 0xa06049821b0072 0xb340c28bd70b85) (w 0x1b9c3d786b70f9a 0x4dc1c783a70f62 0x1d0403782811076 0x86c13a82ab056a))) (q (q (w 0x21d401c860d0126 0x24e34485e28073 0x1cf2140c2751425 0xa04438424f849e) (w 0x77460d42c38072 0xb0e161887483bb 0x2814377838910e9 0xe443886070586)) (q (w 0x1b1400d8af88587 0x19a41fb85b70e76 0x2a3a166c4130cd6 0x14f42b78869136a) (w 0x25bc16686430e96 0x2694463892d10e6 0x1b9c37486ed05f2 0x116c21883a70d82)))) (q (q (q (w 0x92c48782b51076 0x260c12485bd1bde 0x21b409b8389071a 0x17bc53e8a050b1e) (w 0x1d2a124c03910e2 0x15bc29e82cd96fa 0x24b423e847310d2 0xe9c72286ed10b2)) (q (w 0xb94487877708b6 0x281443681370b7a 0x3d0c6f782b51076 0xe443882c31022) (w 0x9241388269140a 0x2e72124c875070a 0x12d460842f996d6 0x39143bb866f091a))) (q (q (w 0x1d2c1c2883b06f2 0x21c4408886d026e 0x1dda181c2690072 0x15243378869196e) (w 0x2164181853d0a9a 0x17bc2f08413083a 0x21b409b88751426 0xb0c408803910e2)) (q (w 0x97c7a141378492 0x284c700890f04e2 0x92401c887110ea 0xe44388601026e) (w 0x61c07e814a8073 0x1aac72b40fd830a 0xe2c1c38c8e826f 0x118c22f86fc8297))))) (q (q (q (q (w 0x2cdc0188c1e8493 0x176450642c38e82 0x45c61187e28607 0x308c1614317823a) (w 0x2fc44ce80a107f7 0x10b627a85708833 0x2eb222fc0a10e81 0x1064050845f006a)) (q (w 0x117e2a488348833 0x28e412244638d8e 0x2fc461144ad8566 0xb0a231c4630fc6) (w 0x59c231819b000a 0x26c04a8bee8587 0x117c29a44638586 0x14060728b36897f))) (q (q (w 0x26c3f18463097e 0x316a161c2c3012a 0x371c209806f02ce 0xf3426189a5088a) (w 0x26c280892a88c7 0x27cc6118701131e 0x14f43c6829502ce 0x119c23187250ade)) (q (w 0x20bc3c681cf0ede 0x10644128bff1802 0x12fe0ce82c31052 0x20841d382b51811) (w 0xe341c283891742 0x1cbc461883504ea 0x15c43928463105e 0x20a4233819d097e)))) (q (q (q (w 0x118e20c88250586 0xfee0b383fb131d 0x118e231876f011e 0x2cda25fcae70329) (w 0x2fc44c38195183e 0x26c1fd446388c6 0x45c49543fb88c6 0xa545f88197032a)) (q (w 0x30aa231c3fb0072 0xfec01c84630136 0x163608e898e88c7 0x16de04d83fb0072) (w 0x16f629e84a913e5 0x269476784131445 0x1dbc2de856f0e4a 0x66c0378809011e))) (q (q (w 0x2fc461183170fc6 0xe4231819d0b6e 0x1064412829507f6 0x331a161c2c31052) (w 0x19744b843178a12 0xe241c68e7e87f7 0xca41be44198456 0x5640ad86fa8653)) (q (w 0x106620c889882b7 0x10646128a051ac9 0x328c1448e7e88c7 0x18342dbc3090556) (w 0x118c13984190b7b 0x1064597812c88c7 0x32042098d628b87 0x6b41d386e7134a)))))) (q (q (q (q (q (w 0xacc037809b0fae 0xb4c3bf837508c2 0x17de5028929056a 0x39fc1368d670555) (w 0x281432f88710bee 0x10646128f31139e 0x118c17f86fb05f6 0x16da231c5c3108a)) (q (w 0x183413a84630832 0x1a342db832c88c7 0x9d420c8463066a 0x1bec6a08a1a8833) (w 0x118e20c81150236 0xc2473f825b132d 0x16dc13685bc8b6f 0x1bea192c419064a))) (q (q (w 0x1a341598d6100b2 0xc961928419065e 0x21140d188b3074d 0x2e2c69882b506fe) (w 0x5243eb8889146e 0x56c02c87b90c1a 0xc9411582370df6 0x3cb4078846306fa)) (q (w 0x6b448d415b8832 0x2543bf88450fae 0x1bc04282b51916 0x183415982ab0f46) (w 0x22240ad82fb064e 0x9d420c8f2d01e2 0xc964fb8a9c82b7 0x106608c81210df5)))) (q (q (q (w 0x377c6fa83b914c9 0x16de74f883c88c7 0x2cea2dec6551cc5 0xafc14d45c397ae) (w 0xf7e1ef85a68537 0x322fbc2d51811 0x17c42da400d8d82 0x11cc4b982cc8b6b)) (q (w 0x15403642cd88f2 0x17a064c0c90196 0x3cdc30e405f883a 0x17c629e8ec688f3) (w 0x243a321cacd0921 0x50a353ce0104be 0x245425580df01b2 0xeec0248bbf06d2))) (q (q (w 0x229a024c5c9077a 0x3afa1b4c41d0c16 0x73454d46ab8cb6 0x1b1e1348d9e8d87) (w 0xafc377c98d092d 0xcfc07989ba8e3f 0x9d43068a388e77 0x1a3450e85e28e7b)) (q (w 0x52462a81848e87 0x523cac2bf085e 0x15bc2b883f3026e 0x24b414f84490166) (w 0x1bb446789a50d5a 0x5623386e70dd6 0x4de28b851d1025 0xfce31b863f0f81))))) (q (q (q (q (w 0x145e36688bb0535 0xdc21b5c36b1b49 0x147615e80731296 0x187a290c60b0a41) (w 0x1d746d647a38ea2 0x3c0c5c247af8e72 0x106c53e47b18202 0x1fbe149806d0f83)) (q (w 0x6dc748898b0f41 0x202644087bd033a 0xad415e80cb0f05 0x209e6e388669023) (w 0xc92435c8a51389 0x102c6af43258cb2 0x196419285cd077a 0xb3c3aa45cd85f6))) (q (q (w 0xbec40e8c9910db 0x227e3068cd2911f 0x16da16dc2db075d 0x1e5c3e785b78352) (w 0x366c16d88a797ea 0x38cc29242db833a 0x12c433e48b38cb2 0x187a485cd490956)) (q (w 0x271c0608d39195e 0x226435d8b7b0fde 0x97c0f787db0306 0x62c30485cd041a) (w 0xb6c0128d5b01e2 0x16b4347811b1382 0xdec0a48683064a 0xbfc17d890b0a6a)))) (q (q (q (w 0x43c09088b30cb2 0x19645f48321160a 0x29042e9868a8317 0x149216dc5350a6e) (w 0xb6e1bb82db0d0e 0xc8417f868f0316 0x2c14090810f0cb2 0xb6c347418b9102)) (q (w 0xc8417f86590316 0x62e5828121021e 0x62c16dc741002d 0xc845828d5b064e) (w 0x2a0429a418b8cb2 0x337448583770b92 0x198c1c083851d6e 0xc8432c89c10242))) (q (q (w 0x2c140c582ff05f6 0xc3c0ef8e128d0f 0x357476947ef96de 0x270453b8b27078e) (w 0x10c421c48b387a2 0x2c1409083d08863 0x32243fd44398316 0xafc0a484131072)) (q (w 0x5c44c85350a66 0x2b3469382ff1216 0x14e42bb845b078e 0x22cc19285cd0b92) (w 0xc9c3a08b7116f6 0x356c08781210d0e 0x10e453b82fb0236 0xc8432c818b1382))))))) (q (q (q (q (q (q (w 0xafc3e34915960a 0x1d0400b89150fae 0x19641908d5b064e 0xc9e582811b0d0e) (w 0x2c1409088b31131 0xc840c58b710cb2 0x21d456087a0922b 0x187c3a886bf0fb6)) (q (w 0x15dc22d8327122a 0xf1c56685391a4e 0x16b42e4843914ee 0x22cc192890b0b9a) (w 0xbec17f8b7116f6 0x62c4e08121021e 0x46c34383210cb2 0x62e32c8be9160a))) (q (q (w 0x492192c273111d 0x21f2092c74d177e 0x58c4a343279972 0x17360c5811f0873) (w 0x2122343c4d31671 0x218a459c899057e 0x1a1c530490b9906 0x1ec33e81250866)) (q (w 0x2f9c32c89c1000a 0xc8417f818b0b9a 0x38ec4d68da4824b 0xc8604087d48317) (w 0x10ce6578d2d10f9 0x11222e6c2751c71 0x9547a3468788d2 0x249e07b84ca922b)))) (q (q (q (w 0x8cc038492b89ea 0x22743f687ce9283 0x494199489d90fa 0x252e32c8be8928f) (w 0x32d24b7c3791af5 0x7bc06549719c22 0x263627988da92f3 0x23d24cbc0810f29)) (q (w 0x181c31749b5988e 0x2716279856c936f 0x251e32c8947065d 0x66a4fbc7131771) (w 0x128c6084a1b813a 0x1cc74a4a2d877a 0x17144db4a39857a 0x299629584e4936f))) (q (q (w 0x2a3e2328bd3092d 0x59c08681cf0329 0x26c08d819a9533 0xcb2560c167153b) (w 0x2b1e087823106ae 0x19641e3874d1725 0x8c41ac8946959b 0x236c2d78daa95f3)) (q (w 0x2c4e11b801691b7 0x72a0bbc60502ed 0x21c4d941cb8b16 0x26ce58f89b0810f) (w 0x15242bb813b14a9 0x1f1c0d087708277 0xf0a3b3c7670f56 0x184c4bf43c38782))))) (q (q (q (q (w 0x16de09585b692ff 0x29fa3afc0070ebd 0x184c5e24a7f8c0a 0x2cae2a8893c962f) (w 0x2b82597c1511bf1 0x197c5c94ae1800e 0x2d3e3028e049673 0x37724c4c1c71311)) (q (w 0x10f421a4b938c02 0x29160038a44886b 0x3c325cec3bb1db9 0x7942314bb98caa) (w 0x118e0d4873a83cb 0x147239dc2910b99 0x3474435451d835a 0xf161e28a2c90d7))) (q (q (w 0x2b72516cae91d35 0x1c5454add8c16 0x16460ce85909517 0x37c25e2c3bd1de1) (w 0x160c1274bd18c0e 0x17e305805e849f 0x122006c3850019 0x147c09b40498422)) (q (w 0x28e60d68a38826f 0x412043c005010d 0x4345d74105877a 0x2fbe32f8c0a975f) (w 0x170a321c3bd0c85 0x36f429c45c38016 0x1c7e0d8871e8a73 0x3d6a00ac0770029)))) (q (q (q (w 0x18341574bf192e6 0x198c0734bf584ea 0xefe1df8b9c81cf 0x2bea5a6c65b1699) (w 0x5ac6684afb869e 0x4162468104973b 0x2fba18bc50b062d 0x2547994bef8232)) (q (w 0x190e1e0864297ff 0x19da549c6011525 0x6ec00a440b8816 0x19de2768d14802b) (w 0x32fa600c081002d 0x55c3b14c0b8212 0x306e27988d28ec7 0xe34615c3891a85))) (q (q (w 0x310e78a81869877 0x93a50bca170f89 0x24bc4e24c47856e 0x1f1c3e783a5125f) (w 0x316e0808f0498ab 0x303a63ccd150f9d 0x7842bc4c0f88ea 0x171e2e386309907)) (q (w 0x244e0b381d91225 0x29544ad84830d81 0x3adc329832e8907 0x19641aa8663188a) (w 0x39f43ed432f825a 0x322e03b877e988b 0x8cc1c0837f065d 0xcbe0968355128e)))))) (q (q (q (q (q (w 0x251c197837f0975 0xe14096865906aa 0x4b6096865917d2 0x1dc3ed81d50f05) (w 0xf340c5432f8102 0x16402e843686ab 0x323e3098dd28977 0x2a367518a8d0f2d)) (q (w 0x2b5a65ac26306d9 0x269c24b426f84de 0x94c59249a798fe 0x1c00580a4964b) (w 0x32fe50b87d89977 0x20c44228341112d 0x1e3c46a8844998f 0x20f441c8843108e))) (q (q (w 0x216c462887c99a3 0x268c3ec4cd38f9e 0x34e448449a38faa 0x33ae6db87ce99bb) (w 0x1e4c4328ea71551 0x218a696c86110c6 0x23526a0c7d70102 0xb544364d5f868a)) (q (w 0x35961e684c690db 0x3aea6b3cf2b0565 0x72c2f44d938392 0x1ccc4dc41cb8bc2) (w 0x24347a747338892 0x218a6cdc841107a 0x4043ea4dad9d4a 0x3dc59a4db7905e)))) (q (q (q (w 0x36ee31e8e26966b 0x206625c88a51031 0x1ecc41e81b90ef1 0x119441c46a98d52) (w 0xb544db4dc3908a 0x109c1d98b88936f 0x333c6db4dc5888a 0x35f426484c718e6)) (q (w 0x12644324c73898e 0x333e30e846510c2 0x25de68a89771ac9 0x1cc624c87311645) (w 0x35ae5848d6b09cd 0x1fba6e5c15d1a1d 0xb1a2aec55d0916 0x11546ef8df50772))) (q (q (w 0x1f4c1e987da88ab 0x336c24786428fdf 0xc3c6888a7108fe 0x180c40c8bea8c87) (w 0x25143ed45b98b72 0x9a42f447d38fa6 0x16bc4778dc69033 0xf34080859491df)) (q (w 0x1dc16087c28b2b 0x210c4f888469ba3 0xc2c09f49f1908a 0x2a94064430b828a) (w 0xe943c740c985c2 0x374e10d8cac954b 0x1dba6eccf111959 0x1ee26eec821035a))))) (q (q (q (q (w 0x17026f4c7d70346 0xafc30e45c188d2 0x1f6427c87869bdb 0xf0e1e18a709be3) (w 0x373e1ad865d1b9d 0x15da6fbc19d0329 0x13226fcc5491662 0x27fe38986db13fe)) (q (w 0x16d268cc60b1a31 0x5bc05845b58782 0x61423780b199f2 0x1abc3e388450f56) (w 0x2c20b7c92d0d42 0x2c623786af125a 0x1e143cb81bd0f1d 0x1e160da87b28d5f))) (q (q (w 0x119c03a8b1b0d75 0xc5c2bb4b1b9e16 0x33e641e8849121a 0x1b026fec45b08ca) (w 0x86c5394e059656 0x164c32f8f2f0242 0x1c943198e71115e 0x1e3c68a891911aa)) (q (w 0x211c42184650b5e 0x18cc0db8e828c67 0x3c8c1e346338f1e 0x1bc71648d596d2) (w 0x384648788449c0f 0x15c422d890f1091 0x384e2b385b709fe 0x1b8c3688e070635)))) (q (q (q (w 0x2d4a703c0f30d7e 0x10744d5877101c6 0x384c4228dc311f6 0x19b422d853d0b5a) (w 0x1cbc3ae85710ada 0x211c27f82951c0e 0x159c2db8e711042 0x1bc40b48fb8f1e)) (q (w 0x243c6e186371356 0x278c33685ad1092 0x159c2db84ff0eba 0xfd4067481788b6) (w 0x4cc18d801900f2 0x1b8c3688183026a 0x10ac40b86bf0d66 0x20dc41f85710ada))) (q (q (w 0x159c2db84ff0fca 0x18dc4f1401981e6 0x1c9c37188c70632 0x23ec00b80190e5e) (w 0x2084423878f01e6 0x16042f440199ce2 0x41c08887e680f3 0x4ce1388914819f)) (q (w 0x35cc55a8f2f1219 0x306418f8d4512e6 0x3c9c1be817500f6 0xb408f81951082) (w 0x1f9a09ac90300ba 0x32cc53e8e7300ba 0x35141388d510522 0xc7e17d865f1082)))))))) (q (q (q (q (q (q (q (w 0x241c67c856711c5 0x212455683c5078e 0x654420831f06ae 0x1c46628333066a) (w 0xc7e481865f023e 0x17409a829114f9 0x4d618f890300b6 0x207c17f813306f9)) (q (w 0xc7c01681350fce 0xba2099c9031082 0x15b209ace010d4e 0x1afc3928187098a) (w 0x14f42258711134a 0x127429d85350826 0xfd61dc8a80863f 0x10ae2d685af1c21))) (q (q (w 0x131621e89cb0bfd 0x284c35383891b19 0x199a2dbc68d1952 0x1ace463875b1b56) (w 0x1d247278a0915e1 0x18cc54c86b30da6 0x10ac2db88450db2 0x1a344208cf91092)) (q (w 0x88432b88470b02 0x197c410865b1086 0x3cec4c745b79072 0xa84727806f0c67) (w 0x17ac2f1826904f2 0x8842c0868d0c32 0x197c410865b1086 0x1bc3198c888da3)))) (q (q (q (w 0x9a413c82a10c67 0x1d2436888451426 0x211c2c086b30da6 0x196c42182210cae) (w 0x16dc22d865f1042 0x18cc6cf46b39092 0x9e42f082b50826 0x284c2f78ca504d2)) (q (w 0x1acc2d685af108a 0x211c2c0868d1092 0x20e432d88430cae 0x34622dbc5b708b6) (w 0x288a319c84102ce 0x2744c98c9d083a 0x1b5a319c4430c66 0xa843b88d3902de))) (q (q (w 0x17bc4868a271362 0x14dc2aa854904d2 0x10744fc85e90bc2 0x8842c0868d1082) (w 0x197c410865b1086 0x2a3c742416f80de 0x67405d80b909f6 0x39c41e98145107a)) (q (w 0x20dc41f8841066e 0x1ace2768849108e 0x16bc215866f1089 0x24b43a386b30f5e) (w 0xa8436b88cf0d46 0xf1c5ec83f104d2 0xf14003802b0046 0x283c42480ad155a))))) (q (q (q (q (w 0x5bc41c80a90b6e 0xa542c0868d1082 0x197c410806f0442 0x195c423865b1086) (w 0x393c479861882df 0x17ac13485af1bfa 0x2f3c5aa85e9108a 0x1394251852d0a62)) (q (w 0xbc015884909da 0x1a3441c80ad0b6e 0xa5432b88470b02 0x208432d88430442) (w 0x10ae0b780590cbe 0x17bc046876719b9 0x17a42f087e704d2 0x10740b4815d1092))) (q (q (w 0x1f1c03785810d1a 0x10ac0b780590292 0x2eb4519884882df 0x5be0b78841083a) (w 0x2bc4215c45b19f1 0x10ac22346b38c32 0x1acc3a389a518fe 0x284c2f588450b5e)) (q (w 0x211c2c0868d0bc6 0x212432d88430cae 0x36342958a348857 0x370c6da86a709ca) (w 0xf2422d8cf90032 0x1b5c387844b088e 0x10ac13485d90542 0x88442084130846)))) (q (q (q (w 0xe342db84ed1072 0x322432b87c71092 0x197c410865b1086 0x1d1c359442b82de) (w 0xa8442288cf0b5e 0x178413485eb0bde 0x3224424842b0bd2 0x1604346816f1072)) (q (w 0x210c1108657108e 0x5be32f88210cb6 0xf143c784ff1b35 0x16dc42481671532) (w 0x211c42285af0db2 0x196c42182210cae 0x20e40b7865f1042 0x2f3c5e08a648857))) (q (q (w 0x9e41e28f3b078e 0x284c2f781670bc2 0x195c34688410d82 0x10ac2c08ba502de) (w 0x5be0b786331092 0x13e346804f088d 0x10ae2f0894d0bd1 0x2c5a27fcddd0f89)) (q (w 0x2d341f084218842 0x6600c87c68b6f 0x18ce0ab8daf1555 0x3ae4359ca0512cd) (w 0x4fa368c41d18ae 0x1c36847278962 0x1d2627984c68da3 0xccc19a82631a89)))))) (q (q (q (q (q (w 0x2aa43cb42638b12 0xd361a6832c8b13 0x1c9a40bce8d1a8a 0x182c5854727896e) (w 0x13e446488f491c7 0x83c07748c98692 0x197c5bd48fb8286 0x34fc62c46d18da2)) (q (w 0x3cb410049158c16 0x37c0fe494d8bd2 0x24544a683790a76 0x253620e860b0da2) (w 0x17a4100816917e5 0x287c4a08a049413 0x152c07388809283 0x2e041cf889b15e6))) (q (q (w 0x25042f08a2d0d12 0x3940ed800f1e72 0x14ec29b81fd0952 0x9d41388e03025a) (w 0x10744a689151412 0x7f24a0c6d10c16 0x2454504894102d2 0x1b46368860b083a)) (q (w 0x1fa248ac60b187d 0x32624a0c0df01b6 0x8dc4a6c26d059e 0x36f4176857c9413) (w 0x21040d187b4941f 0x15f42bc82ed0fa6 0x14343b3819d0772 0x197c08989b11a4e)))) (q (q (q (w 0x1bfa3e9c12d1a4e 0x2cda511c7e70346 0x83c5364a279832 0x103c13285d09467) (w 0x103e33a88f484cb 0x54e0a980830325 0x54a2e8cd471621 0x26c0ff41538392)) (q (w 0x2cdc63187450e82 0x1d160e98d288ceb 0x1bc151877b0891 0x1c263848c6e8547) (w 0x20a43cb88e110fd 0x190e0ef86428ef7 0x3442470c3451ded 0x1b5a390c7211a42))) (q (q (w 0xb0445689090162 0xd144b240b180e6 0x1a62456c0f30e5a 0x176412546998342) (w 0x25961e48dd28497 0x15a66818a810ad1 0x38ea2cec59d1409 0x15546a74a3581e6)) (q (w 0x115e22b857a94cb 0x29b656d850d07a1 0xc7c6d3896d1ac9 0xc7e04083cd09e6) (w 0x25b61e684f30995 0x104c29e86f3088d 0x14ca547c53b0a6a 0x1adc20987251cb2))))) (q (q (q (q (w 0x2a3c0a481850ff6 0x4d62fe81348ff7 0x17f6018802b0e81 0x337c55ac59f0d1d) (w 0x13e44934af38c22 0x2c2e5a3874a924f 0x2c5e1ad86590661 0xaac17a8de5030d)) (q (w 0x2fd413a8b3700de 0x8dc11c80e6968f 0x6c0008414969b 0x2e24362870307aa) (w 0x13ec2a08bd3130a 0x24b42b8856f15ea 0x1bac37689a5138e 0x1fa2000c4650dce))) (q (q (w 0xbca00dc6d119aa 0xf56144820f06fe 0x1462362c3d914fd 0x8ec6a9451988e2) (w 0x1b2614486c88e07 0x156e2ad86c11269 0x1844315859b1c71 0x156e51d855a8b37)) (q (w 0x2d42315c1e711d5 0x188c5e848eb94aa 0x4b464e81328c47 0x35bc1848c9494ab) (w 0x210444785f7059e 0x184411c82ab025a 0xaac3648d6e94ff 0x3512364c6110472)))) (q (q (q (w 0xaac420825b0512 0x4b413a82390c22 0x3c2c4d68a8496a7 0xe3c3b8876708d2) (w 0x3924042871d1092 0x2d4c6128d5b01e2 0x359c64b88390f8e 0x184432e884105fe)) (q (w 0x29fc42282390e82 0x1f9a38ec12d04ea 0x1b2406d8d61140e 0x9d438e83fb166e) (w 0xa8a06dc611025a 0x202a151cc6f0b5a 0x1a1a06dc12d01b6 0x204c3d043fb8e12))) (q (q (w 0x142c28185090f32 0x1e842a4896a8d93 0x2fc2384c6c90f32 0x1e1c03a871d8946) (w 0xef43cc8935033a 0x1d94527879308b6 0x1c242ab8577091e 0x27ca53fc6c90f42)) (q (w 0x1e8438485570946 0x321467f455794fe 0x58c61147098986 0x1e842a48b8e94ff) (w 0xc4c53f8cc10f12 0x1d7a384c1670e12 0x39cc67d80a711f2 0x3c9a47cc4c30cbe))))))) (q (q (q (q (w 0x29c3d0841d0a92 0x2bc0b3819b000e 0x2d82542c709186e 0x1e6c32b822114b6) (w 0x2a143c48b7f1ce6 0x67403788f90f1a 0x2bc0b381950336 0x1e3c2ab879d0d92)) (q (w 0x2a1661b87090f16 0x75c5cf89a10f11 0xc72542ca850eca 0x47c5ec4a839506) (w 0x2c0cb819500b6 0x2d225a9ca8502c6 0x2f6432f8e610e22 0x25c02d879308d2))) (q (q (w 0x1e3c15f806f031e 0x63e0ce81630016 0x341c13c800b17b1 0x2a8c3b28b53031e) (w 0x1e2c542800502c6 0x155c3ce86c90e12 0x6747308710831f 0x197c08f81951692)) (q (w 0x1adc3738aa48e13 0x1a7c14b87ae8f17 0x37e4552845b1186 0x349c3c581850f42) (w 0x1e3c3cc814902ba 0x296c346818f0f0e 0x1e7c2d784c3190a 0x1e7432d879b0cae)))) (q (q (w 0x2f6c5aa42978aae 0x15241e28b8f0a6e 0xa5c32b865f0f42 0x155e2af8578852f) (w 0x1e8234fc19d1a4e 0x1e6438e478b8a92 0x336c24587931ea6 0xa5c3c3879908fe)) (q (w 0x1e2c2bb845b0d3e 0x7aa14bc18f0d92 0x63c14b8579071e 0x63e3d086c90f16) (w 0x14bc7a1070a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53337727782236466855428567070469783581),(1,14647012050793696149510),(4,1026919682631073927),(6,9335174030110702010446),(7,1026919682631073939),(8,657604719695413264),(10,53337301812014360908795231627752177681),(11,1425454),(12,74960485185573317100970048),(13,113811534536858),(14,8377647825138995449960361045000223),(15,9335174032858675609781),(16,130857051201611),(28,14362787926),(36,1121512319182250137),(37,4381495706021261461097490666356870),(38,128103306305670),(39,7464753752749565148524827210539022),(47,125359493865611),(56,1107986124788383891),(60,1112519964274278570),(61,2007261),(63,16980558029),(67,71938761044959085263569035),(73,1139541562776854698),(84,927837191354318991),(85,1040450275608510671),(88,279803767063804708592002768913),(99,557135888315051691075982991500),(100,4300385880692834866341770484220049),(102,9150666050926625734753),(103,7932964726946336424000),(105,9335174030106943537182),(106,557138306314228841378277933192),(109,127005874454574),(112,9076626847212588228755),(113,14765605011),(115,1035928528602734689),(116,66496823744058005826723980),(118,544757696257681158551681302668),(126,8296213649545309759541139105619982),(130,72845750544066088493457553),(145,6715326496793754263686),(146,136901480046743),(147,963870386017198219),(150,1581239),(151,8486430094602053402705),(153,7932964743439547842624),(154,76473450493239896713838736),(155,1139536065151574169),(156,16980222127),(157,1139534414742757527),(158,1040445325121503367),(163,16711999663),(165,8781677096569555714205),(167,19948530528354027813552134),(169,716158662482206859),(173,131953677688944),(178,14765252747),(183,1112507318345924655),(184,927821796849270862),(187,8892357580805170086086),(189,995394484165582994),(191,299598114081900267279946555406),(192,9335174022963675136160),(197,23879015370789649801011222),(199,1013428126544494616),(200,720663361822548110),(224,1008911879848984609),(229,1071980969685581992),(237,824258249289285766),(238,1085492869622636697),(242,1026944423991386257),(246,827018303150502081075037265934),(248,61056435924611024069853206),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(258,24846642993039092099235815724867576661325478240270),(259,92918531571846),(260,95117554827398),(261,99515601338502),(268,124807523197097),(273,1116980129165262968),(274,9335174016365330169934),(275,34155991687204313848209440),(276,10847144912192706764806),(278,788223404620783751),(287,819750800968704134),(288,1035927981531660455),(289,1035923583082487942),(290,1035927981128999046),(291,1035927981531652230),(292,123314603015258981840576578),(293,8892371086655310094505),(295,277330306866150144393750085666),(296,931039717331005828323848421448),(300,109413152374919),(305,9076847523595134746774),(306,136355549880457),(309,163830185680906),(311,71939572589096243238903976),(318,1080987069898670224),(320,139104396001455),(321,9150512907648506642489),(323,1139544860908675226),(325,515044717463179285298995609736),(329,130302598029450),(331,123709487775768),(333,11142342363015744405542),(337,4103791774650287577118035546213339443373670417),(342,71949292918674636214025135938190172182),(344,1400878),(349,122105197422654854925770786),(353,1112489175263993910),(354,1121523865061089449),(355,1026942225639629000),(358,1139543212178415823),(360,1040437628540108969),(365,11141234734),(366,9150666047630171045977),(367,8892357563211104788625),(373,1080969475833340078),(374,609135416402128351112214003857),(375,1080969475564880016),(376,6789194545579405934697),(380,125358218739869),(384,100067639189650),(385,5010351926908345023831010790695056),(386,116560246309013),(387,623997044508981743847139074215),(389,7969808679346279465096),(390,616568497062287809880083726488),(391,123708816728209),(392,1135030265761964121),(395,1139534415548588247),(399,25590093345466640159522868795617312799),(400,8486213898727913283599),(401,1112490825068396698),(402,72846193171336169176481931),(403,8855446079355061403737),(404,1112489724684329114),(405,1112489724684222615),(407,9298028296393684541455),(413,123617129618052973334986786),(417,113810125070481),(421,188030850195478),(422,6752323580377926148246),(424,139103322103955),(425,279803768576640410460558196758),(426,255041945144283810672975011862),(430,869296444452053046),(431,9187505475537685807239),(432,9187505471138766872729),(435,1121502421899804825),(436,13893181582),(437,6775141882200729405055887107940362),(439,1116998273120780440),(440,11806208971939372072977),(441,614092615507828886501460099206),(456,9298028302446233854097),(469,16174997687),(476,123708548259985),(479,1108003719323263111),(481,8892375604000980672727),(482,139102651064474),(485,3579060206902842753046),(487,120960642089162),(488,15101247693),(489,1139536065151049873),(490,131953543487632),(491,6309079233575879180302),(495,71939646596776409353732231),(502,1049465171377447046),(505,544983387359043609),(506,1026944424930910353),(508,1008923428546789520),(509,34155991682703462462791694),(517,74962256302728110751015062),(519,279803768576604373966018437152),(522,181424519471114),(523,123709421117645),(524,8855405529915917942896),(528,113812742463627),(532,9335174032859481186519),(533,589327770461642793920592470030),(534,12986944724889504055321),(535,53802880862786068028850190),(536,14027432106),(537,1080987069696835665),(538,15906554061),(539,1026935627563204762),(540,14362599563),(541,435806883542358030672054009992),(551,74356870938581184680190095),(553,8154411254464099434638),(554,68917073685208373128274065),(555,8892402623948336267424),(559,123709890674742),(560,932341341542989959),(561,2398324453952106733582),(565,153824247165813226898073070772647151149090),(569,1085492868750647503),(570,1026937277300465809),(571,1026944424327389391),(572,34156139261164601313984526),(577,9335137992517053259936),(579,76473745654671270527770769),(580,7084265881866364264481),(587,12987016787981905813536),(588,13577348635934797389872),(589,9187564043225576104141),(592,1540278906014392339),(598,71939572589095693147291782),(599,1121528813870252208),(605,1026935627428520075),(607,55012028466727876987764790),(610,9298240007917973250250),(639,7084369466307731963937),(640,116010222043283),(651,279794095952418220234122723353),(652,123708951339206),(654,2398328957002448101393),(656,9335079446271116304584),(657,1117015867454570701),(658,616568497505045712391198146712),(659,5030631860934444735308793803636880),(668,623997044508981743849622405320),(673,30226576963107594317611036),(683,1139534415279685789),(685,9335137995816125079712),(686,9187505493128194007185),(688,1139536064882999453),(689,5030646720749273539746773452537990),(692,1085492869622661273),(697,34154552728566677006180377),(704,16577749207),(708,37221467107853044957138850601087918112),(710,118208171458695),(712,68010010169432699044372513),(714,257522661221303457866307723295),(717,72846488535412481375682727),(718,16577749191),(720,1112498521582665895),(721,1085498367649914929),(722,1135043460975173737),(728,2454431560583041301546289728946210),(729,7896026202252887867535),(730,9187564041576241553613),(731,8523368657784717828230),(732,76171514199764864455123144),(734,1121528813870317752),(736,13577312604387052888081),(737,12215115915),(739,8892393607402762928297),(741,1117024664621465800),(742,15839543471),(743,74660061754821750357098696),(744,74357424381469331744760014),(758,40878588655869047449808892314533593256),(760,547203653097566359689537773593),(763,1085494515534741673),(764,13758972077),(765,9335079434175682699411),(766,11745288327),(767,1135039063399170220),(785,72846525437937515333279914),(789,8412728721890614976665),(793,87971601817735),(797,8412584591307564245127),(801,1026944424528289937),(807,34155991763778153507848224),(808,136355885252788),(809,1026919682631073959),(818,1020099166546597742856454406176),(823,1085492868750647441),(825,626472924403076050965243756749),(826,824254950217605274),(827,12987485171139580911648),(833,14765670557),(835,12322933991431280402446),(840,14351864145614343323654),(841,1116977929538027640),(842,11031603344631304355874),(843,14942159955973048975366),(844,10551749296388726538257),(845,19647110820264355939172366),(846,3449143),(848,3514655),(849,3547439),(850,166580374143008),(851,139104395853993),(852,1008911880117420065),(853,1040450275608486038),(854,3481873),(855,8265006121922442043416),(856,3547409),(857,15436734619),(858,14206428078128464511811598),(859,3383583),(862,9150593972441799458873),(863,3547423),(864,1139543212178481356),(865,1013430875927601309),(866,1085494517682487497),(867,51684530623402246461054990),(870,96718234826095207838384153),(872,1695927),(874,3481903),(876,594269252609454745176567570470),(877,3383607),(878,299601136580997818180438376462),(879,6288141257870824840332470433357874),(880,2810167),(881,3547447),(882,80273610948675),(887,34155733486838174628315168),(888,1040432681274720406),(889,1508759207657734176),(890,14942313105852063088706),(891,711649014735487006),(892,7932924206644854997131),(893,1080944184179867760),(894,15052993570294320398402),(895,702641815480746012),(896,716156463526002742),(897,127005338247303),(900,294039691734152220993784279180682342031374),(902,3481935),(903,3514703),(905,3383639),(906,1008889889078911009),(908,3514711),(911,34155733486838174628306975),(912,8892357587952532553888),(913,1116972981198831736),(915,7859263322892843270280),(917,34156139369260889183739936),(918,10551785325185745502233),(920,36574175493948582075613232),(921,299615645461855750389538013198),(922,139104597278829),(925,15168037037),(926,11745435790),(928,11745411214),(929,136905775481002),(930,1013410532143874201),(932,12618117935304398225478),(933,139104597450972),(934,1121521666105204940),(937,3383667),(938,1026919683100868776),(940,1540347081171591238),(941,3449191),(943,1035946124077547667),(944,9076834028190153687187),(945,87421711753366),(947,864778000343892001),(949,238048629882912),(950,824246703410593939),(957,614085966046746482738434072614),(962,8264843959344669401113),(964,684627416971264024),(970,53801368229771473083162638),(977,1945617168411000880),(978,1445717610041311280),(979,1121521666642092234),(983,15938531872421481742374),(984,26297162157928485549760526),(992,15839371434),(993,255041945181199821217651351566),(1001,968374535803076641),(1006,1026934527917342874),(1007,34156139369260888915304480),(1009,819735405792378934),(1011,864771402066083904),(1012,14094557338),(1014,14508844000472858901004302),(1015,1013396787845799966),(1016,4169256920475211399182),(1018,1008886590141939808),(1019,184172560121888),(1021,63472184558449734371762190),(1023,23879015370781403396653070),(1024,7084261378266736893985),(1025,16510673103),(1027,138550546104488),(1028,1135030261869862945),(1031,1508741612518481937),(1032,623984649846040301572284882991),(1033,9335169519364047798472),(1034,12987052816778589241376),(1035,4624842529188273273957189837594774),(1036,130857051963435),(1037,44131105699797613446176793),(1038,1085468127255675049),(1039,118209849516179),(1043,100954604024632839628259342),(1077,1085498366912831664),(1078,8892357563211104788655),(1090,1035926881885814886),(1095,72846193171336169176514726),(1102,326708294157513406181957256344753058005006),(1103,15168258223),(1104,72543851175597252340236432),(1105,12322934001327489499206),(1106,125359158403281),(1107,1008911880251703329),(1108,9150233644884560453681),(1109,911181903773496907051444265040),(1110,36572035410387666330664985),(1111,3383655),(1112,2629919),(1113,1135039060378001455),(1114,1121523865061351608),(1115,9150621011627119288416),(1116,9150621011629736509529),(1117,2629935),(1118,2398292919958622126094),(1119,871584749913088801011032358944),(1120,1085497266461343889),(1121,3547457),(1122,279798327561762288056119066655),(1123,3449209),(1124,299615645498780756036223762457),(1125,9150593986187708997784),(1126,1026940026482163865),(1127,3383599),(1128,26599578134303431016497166),(1129,36574286124867380446691360),(1130,125358889885900),(1131,36574286124865180886564896),(1132,12986944725439260139551),(1133,113652235457529602693070886),(1134,2892063),(1135,279803768576604364068803043350),(1136,299605367821352953635194265625),(1137,13960339591),(1138,8855148803293056737310),(1139,3481959),(1140,14765670607),(1141,8855455092605388710048),(1142,71939498959765728715653262),(1143,299615645461887276137289482254),(1144,11142297321521979711530),(1145,3023151),(1146,11806425149669892284448),(1147,1035942827086372998),(1148,534855083486380604860457410698),(1149,4381525416582241217224683948228744),(1150,74357350589983389159465095),(1151,1008911880251637793),(1152,1013406134097330321),(1153,968374535870169230),(1154,11437526296992653131814),(1155,1108003719860527254),(1156,14508844018487257410519054),(1157,8855365002462174257199),(1158,121508920557632),(1159,139104396050640),(1160,8523422700980246069390),(1161,1026944424864129183),(1162,15168299178),(1163,1139543212849643722),(1164,36574286156395326617550880),(1165,2398292919958622093326),(1166,16912719936),(1167,824258249557852310),(1168,15503909039),(1169,14765211723),(1170,1013428124329910414),(1171,12618117929805699014681),(1172,135801498624166),(1173,12618009843414642122777),(1174,3514721),(1175,11843354684208932642848),(1176,1085492867475300512),(1177,1085473625417785504),(1178,9335137994166656237728),(1179,2744623),(1180,15033671776),(1181,138548264124550),(1182,1139547061341618381),(1183,1026944424931369167),(1184,13892771987),(1185,1040449725382910154),(1186,1139536065151606984),(1187,136901547188390),(1188,1139536065151107231),(1189,16712081591),(1190,132502896615590),(1191,8301989711202151415872),(1192,1445722008624758840),(1193,11843201539279130247199),(1194,19647073926779507122053142),(1195,968375087236792470),(1196,195611453197918226425913270294),(1197,16980418780),(1198,3449175),(1199,2810143),(1200,26599578080260235488075790),(1201,3088727),(1202,1108013067184693287),(1203,15168299163),(1204,1292563332980850710),(1205,8892357587952868196564),(1206,103367622153040725921095702),(1207,130853696299163),(1208,596759038434549087026910986409),(1209,139103523545288),(1210,9150593984536427307062),(1211,279805582297415733729571758112),(1212,37222603098597377640277620367771664520),(1213,113810192195723),(1214,1135013221050490926),(1215,932341891634380959),(1216,11179235868758369755168),(1217,963869287847886934),(1218,14315123807345938333762),(1219,788217906391629963),(1220,87421711753363),(1221,87971601784979),(1222,113643491678320666228826199),(1223,10671538318),(1224,1108004270018576531),(1225,7084265876919165763648),(1226,7932924192900087103622),(1227,53801368292831764477640735),(1228,96217938968715),(1229,15839346863),(1230,932341340804694166),(1231,2398292928205429145614),(1232,118208238706835),(1233,41210936217137444710276021427191939102),(1234,3383631),(1235,34155733486838175232163854),(1236,34155733468823776454246414),(1237,13960339598),(1238,2744607),(1239,16980394189),(1240,1008911880251736097),(1241,76472823177831802647822369),(1242,279794095989347741577211330592),(1243,1121528812326477993),(1244,13208413754460270542886),(1245,19647110820264355939139598),(1246,34155991763778151360233489),(1247,8855148809893817745441),(1248,136905708314808),(1249,1107986675685073043),(1250,12987052816778924843040),(1251,3481969),(1252,16712057047),(1253,15973564589),(1254,1135039063399211180),(1255,1076461478293586070),(1256,968361341596418201),(1257,7084382987553988771984),(1258,1035929631336022183),(1259,1026938926702100680),(1260,8781618566818641854599),(1261,65289669010057027776749704),(1262,1121530462130856089),(1263,16624574905800796888285198),(1264,9298240007911865663622),(1265,13872496542762679066649),(1266,135797739929686),(1267,2398292928205697581070),(1268,74357350589983389159514265),(1269,9298167931629888307354),(1270,1116976274834137143),(1271,614092616688564651548300476566),(1272,911198831170329078187952701488),(1273,14765670559),(1274,972895731106103367),(1275,1860050973440532502),(1276,9298271527616330195098),(1277,13872496542762075086873),(1278,1112502365711941710),(1279,124825907809688310046449686),(1280,87421509361679),(1281,13208332681418425950255),(1282,1884387),(1283,130857051578507),(1284,1085468127255699591),(1285,9150593986187239162008),(1286,611615225895481759578772078736),(1287,616568496804033405491057180817),(1288,96718529974000387191210001),(1289,139104396001450),(1290,1855545173246074912),(1291,7084369466306188484638),(1292,136905774252086),(1293,932332544376094855),(1294,16712130787),(1295,16577749175),(1296,1139536064144818376),(1297,58034195383254618657267743),(1298,14430060691),(1299,9298023800496880582810),(1300,9150693080772875026582),(1301,279794095952431733781381193750),(1302,130857052061901),(1303,68916704763853643288092819),(1304,14765670547),(1305,1080969475833340048),(1306,86441110935733452277014553),(1307,130853629173902),(1308,3800322043399670849553),(1309,2040039),(1310,139096073543773),(1311,9113659957393749131406),(1312,134704537428114),(1313,1085497268072218825),(1314,9076834012796386721939),(1315,71939646596776409152430217),(1316,11946770591),(1317,1855617744771940408),(1318,1013416029702013078),(1319,1085491220020134095),(1320,16712057015),(1321,1693481561116835896),(1322,968374535870005312),(1323,1080959577744744497),(1324,1080943079768596527),(1325,1116998270905163831),(1326,74357424376962983069401231),(1327,74357424376962983069401222),(1328,14362951819),(1329,2398292928205697630240),(1330,16980197533),(1331,1108003719927357575),(1332,74357350617011035043365014),(1333,118208171499662),(1334,125359426838681),(1335,34156139337730741036646417),(1336,1026944424662982860),(1337,74356022203704008348475417),(1338,118761685704851),(1339,1121521666642092236),(1340,1116998273120706712),(1341,824246703410585742),(1342,15839346858),(1343,100067303481483),(1344,125359426871496),(1345,11437747022302661623830),(1347,1720459),(1348,74357424232830200660017286),(1349,74357424232828000697311379),(1350,8264852999535111446559),(1351,63474287563835883835883534),(1352,9298280544712330510548),(1353,8892393617298837471376),(1354,123709555318944),(1355,9150598488137598763160),(1356,118208171548817),(1357,123709823721632),(1358,824254949747802247),(1359,1135039062660997324),(1360,9187577558422571786409),(1361,1013397337668722827),(1363,3579082729848245190688),(1364,299615645461891771488432029721),(1365,87971601817742),(1366,16980222106),(1367,123705729687699),(1368,13960339654),(1369,12986944727638752886809),(1370,130857387712679),(1371,1121531563521802409),(1372,1108003719927636118),(1373,8154384215269987958920),(1374,26599578134321574636158998),(1375,14094540954),(1376,100617059295367),(1377,1013430876196315281),(1378,9076870067984033980582),(1379,824256599686324359),(1380,16926990841650492131688462),(1381,4464634531777360625696),(1382,75264044954698759489904775),(1383,124808664072351),(1384,116009685147786),(1385,1040450275608289415),(1386,34155733486843123370377230),(1387,71939572589096243238879400),(1388,29319698144468883111936022),(1389,1026944424662892697),(1390,1135039062660997267),(1391,29319698112917294823981070),(1392,1035946125621125267),(1393,1040449725517127830),(1394,932341341543014542),(1395,6715331001493094449206),(1396,139104194674893),(1397,968361341327909006),(1398,29319698112943136233275424),(1399,29319698112917294823981078),(1400,13577312604388730871887),(1401,1085494515534766247),(1402,12987052816778052313120),(1403,1049465170840576134),(1404,136901479964807),(1405,76473745650164369345388712),(1406,1107986124989735047),(1407,15168037003),(1408,869291496448458889),(1409,15973769431),(1410,100617327558790),(1411,299615645646426784365235789894),(1412,1108004270019068039),(1413,9335151512113236443312),(1414,990911229396148426),(1415,34156139369260888311283782),(1416,74357424381469331744735432),(1417,100616522227758),(1418,279803768576604378913216659487),(1419,1121496924475826326),(1420,1121520017039089872),(1421,255044967754003262176997064721),(1422,10551929453568162258970),(1423,139102315061402),(1424,1116992773347090489),(1425,13208413754460270772294),(1426,1107986125526737046),(1427,76473745677191467822153941),(1428,9076870067985376264398),(1429,139104865886413),(1430,87971601694743),(1431,824246153520504977),(1432,1112514467387351255),(1433,1080992019110232231),(1434,29319845718421472788537369),(1435,11946811546),(1436,972895730502393991),(1437,11946680459),(1438,11437373169657520209951),(1439,74962293209726508034818248),(1440,16712081639),(1441,207262304370720),(1442,139104395927753),(1443,589312657892958064915345825814),(1445,100949475365906288218857546),(1446,824254950284402785),(1447,1085495068646301872),(1448,138554573078703),(1450,1139547061006074068),(1451,544988887400325145),(1452,1504311682318065678),(1453,1108013615867830422),(1454,4169450593402942259232),(1455,67705712670180088998838368),(1456,34154552733070276633559054),(1457,4888650045273050160963861810184224),(1458,1445681871819456526),(1459,1108003719927160967),(1460,14564368591),(1461,125359158263965),(1462,1040449725516931207),(1463,1026944424931295389),(1464,1892535),(1465,9298240007917235052746),(1466,14094516383),(1467,34156139369251542462447686),(1468,614088082036005331642054951046),(1469,2015439),(1470,16443416783),(1471,1040450275608092807),(1472,9298240007917234913482),(1473,58034047809302028981575737),(1474,10551929453568162258958),(1475,120960642048205),(1477,8781442908838840983698),(1478,9335174027361922941128),(1479,14765711507),(1480,12148097178),(1481,16174915754),(1482,15973802167),(1483,16175128759),(1484,1892567),(1485,15532703509395867631641),(1486,14362468491),(1487,968361891486376071),(1488,819754099772031030),(1489,15532703502796717482006),(1490,16175087821),(1491,931024605758134528723592339478),(1492,136355885244596),(1493,9113777046037332312230),(1494,13893157006),(1495,534855084482648927517646463110),(1496,9335169526510806311126),(1497,1085463728873529489),(1498,130871901818182681642713110),(1499,1139547061006074073),(1500,9298280541963484332243),(1501,130857320439978),(1502,87421443268750),(1503,1121521666105114777),(1504,1085498367919333575),(1505,13577312604388730609711),(1506,9076834033689859629262),(1507,8892402627796627103889),(1508,74357719601440901564014758),(1509,8486466157489234174016),(1510,8892402596457726746766),(1512,72846377850447738093035690),(1514,1040450275608019079),(1515,12215279762),(1516,100066967896210),(1518,1504313881341321230),(1519,39881383643388025501506792008601681967),(1520,3579082729848245256224),(1521,1026931779137937562),(1522,1013430876934234265),(1523,1802379),(1524,2015473),(1525,76171514199764864455123160),(1526,9298280544712934490313),(1527,8486470661088258408595),(1530,11812593806),(1531,8781690624962771632329),(1532,29319698112943136232964110),(1533,1950094375933706257),(1534,106114214731921),(1535,8781677098768578896011),(1536,95662813470735),(1537,70427603630808318149271692),(1538,1049465169229701254),(1539,869295894964723857),(1540,1040428282691272873),(1541,788217356300263559),(1542,1008893188419747873),(1543,71939498950758529460478087),(1544,1139536064144801946),(1545,14765670539),(1546,1950152650117210126),(1547,1026940026146586778),(1548,1135012671227527324),(1549,36574286124867380379582496),(1550,824252201505603735),(1551,98416425255046),(1552,130857723248795),(1553,100067303440523),(1554,1040432681274695830),(1555,8781438389294415822982),(1556,67707852650140067815456912),(1557,139103456034984),(1558,67707557569739948162424879),(1559,869294795050401938),(1560,1135039063399309484),(1561,968361891486474387),(1562,74357719596929604415701158),(1563,968361341193633816),(1564,8818512056613516525702),(1565,16980402344),(1566,87971601719435),(1568,130855440588843),(1569,279803768244540444497489870862),(1570,1134993977180282895),(1571,2271889873847502041422045460684834),(1572,124258572648602),(1573,9298240001318554255514),(1574,8523422700980447428758),(1575,116009148244110),(1576,139101778206877),(1577,824246153117778006),(1578,4543735167950094162212433896407070),(1579,117661301424274),(1580,14362992779),(1581,103366957998188231465033759),(1582,6752224487990373728342),(1583,8523224525001234464906),(1584,8486511180284925698087),(1585,100617059254419),(1586,9187564047075276095689),(1587,123709554950301),(1588,130857051988138),(1589,711647911263723535),(1590,927828394320977935),(1592,34155733468823776722681870),(1593,846820507706706249576388157522),(1594,87421443252359),(1595,15101173914),(1596,871577493332486215196691660830),(1597,16175087789),(1598,26296202859679909463449614),(1599,12322934001327489499150),(1600,827016490278240978391219650574),(1601,1013430876934512797),(1603,1135039063466459306),(1604,7600923336362504347663),(1605,8855085735304879267855),(1606,788217906391621767),(1607,932341891634380939),(1608,96218744242310),(1609,810742502202261534),(1610,864790096045736000),(1611,7084337941660231131200),(1612,1085464278964977830),(1613,9113556364152797864000),(1614,864778550032515136),(1615,16510673071),(1616,963870386419859479),(1617,1071958427885191337),(1618,139104396050608),(1619,1508759207389298720),(1620,139104194674861),(1621,139103388950701),(1622,1108013067185733798),(1623,1080977169931051089),(1624,1008893738108371040),(1626,9150634504838647824564),(1627,29319845682389375690997777),(1628,8855401009271242760281),(1629,927828394523099279),(1630,702645114417717281),(1631,9150449851754554531870),(1632,968370137823658119),(1633,7932924197847889428614),(1634,7932924197847889485967),(1635,9150666030035837517881),(1636,968383331963191431),(1637,510083890325488161882828259462),(1638,510085402036187522577743298694),(1639,911198830801286066893874798640),(1640,41210936217157393979016444960349552672),(1641,39881383643377746458808254021031510048),(1642,116010692018355),(1643,1121502421430042769),(1644,609131789255712092908820824210),(1645,1026944424327389329),(1648,1135030261868929055),(1649,8892141388778314014750),(1650,26599578134329822517215302),(1651,34155733468823776118824992),(1652,139104395952309),(1653,8265069173412978876431),(1654,139104395796656),(1655,1117015863091470423),(1656,1117015867252736089),(1657,5829855740962542395422),(1658,801725405866311814),(1659,1080981022584717456),(1661,6752183951195412414550),(1662,123709823844433),(1663,2015407),(1664,7600743172038122463310),(1666,15503646895),(1668,14094123101),(1669,8855364996965891448886),(1670,7121262966551994310710),(1671,1026944420837302426),(1673,7600878300365559554063),(1674,12987016787981637378080),(1675,1026944424931434711),(1676,125358218363022),(1677,1135020365459497041),(1678,132507124932784),(1679,1135033563759697991),(1681,824246703410618515),(1682,7084252339176946802713),(1683,864778000343957537),(1684,824246703410593945),(1685,71937838563618769689755786),(1686,41210936217151951820151936521968410656),(1687,9298240007917234651306),(1688,71939498793112199188775054),(1689,1116991675178483832),(1690,1138781),(1691,5111677285572139992328991894929439),(1692,1080969473349263407),(1693,8781677105915471716520),(1694,8781668103662005731462),(1695,15973671095),(1696,8855364983772758269967),(1697,124806650757288),(1698,1026921332368310440),(1700,138554908500148),(1701,13872496542763753201720),(1702,124806315171975),(1703,14765605021),(1704,1026921331764297885),(1705,96218408689799),(1706,1107994922089635975),(1707,74357350450360254094172295),(1708,1139547059932266605),(1709,1107986675684991111),(1710,1121531561172869304),(1711,299615645461932311582196629529),(1713,124258371362986),(1714,12618036865563303231567),(1716,8855148803289835233310),(1717,609131789255712079714479849502),(1718,12282355859),(1720,10335526995),(1722,589329282504815960585776996486),(1723,11179235872605787774993),(1724,9076766459352336089223),(1725,1071953480082866331),(1726,8486430102296889712670),(1727,12953305118),(1728,127006546452649),(1729,9187523507530797351073),(1730,1753227),(1731,1121521114201645228),(1732,2398328957552807952398),(1733,810742502202212376),(1734,1026919682631098536),(1735,927840490828922958),(1736,8486430115490425069607),(1737,824246153520488583),(1738,16175194158),(1739,963853886832238615),(1740,963870386016215063),(1742,810742502202146832),(1743,24181431311148993462222862),(1744,9150620988537844391975),(1745,279803768724178316658479456278),(1746,12322780866295170981919),(1747,100949106358957323512569887),(1748,11437373169657520111647),(1750,8855473096552094556231),(1752,1441214007527989280),(1753,1441187618577702937),(1754,968367938397724810),(1755,8486322015906839584791),(1756,255039526407083772286255489046),(1757,108202661276645097285771311),(1759,8781668080573134094475),(1760,8855301948225745174700),(1761,8855365002463449587776),(1762,826974172819597133426425659462),(1763,12322888959833724805134),(1764,1013416029702013070),(1765,125359426371741),(1766,127007485706375),(1767,1121523313090437255),(1768,279805581928444819058503049233),(1770,14765645971),(1771,87421711687819),(1772,6774933944245207009745702155051039),(1773,132505044361386),(1775,1013428677307007121),(1776,8412728726285708402833),(1777,13577312602188029632529),(1779,16510754991),(1780,8855148809891133005857),(1781,8892402627796157391024),(1782,13577312604387119996975),(1783,1139543212379472041),(1784,9150296712869919252510),(1785,9335169519364047372441),(1786,1026944424863801489),(1787,87421510402081),(1789,10588894999310626013198),(1791,132506990543024),(1792,139104395854000),(1794,1139547061341683929),(1796,14508844018487257410486286),(1797,1071986467243679917),(1798,824254949412126854),(1799,1085497268072161425),(1802,11142189240628413808657),(1803,1441218405574565920),(1804,157784281120800),(1805,36573216069575572493426702),(1806,9298023803246062305434),(1807,5350195369497797992497),(1808,138551418560558),(1809,932341341543014539),(1812,534854175943384603354314457224),(1813,42041886295828317110631647530169335977),(1815,1071980970155548874),(1816,9298068845839473000604),(1818,3210026233041166532633),(1819,1121528812259319953),(1820,129757540114602),(1821,10551893420373096783894),(1822,86441406191725022686732313),(1824,75263602025642968384438417),(1825,34156139337725794375295008),(1826,2914878323463230324753),(1827,9150404794861318774800),(1828,9076626847211648532614),(1829,8781559999678762795142),(1830,1139543212379414673),(1831,747778050492341194612722188326),(1832,279803768724178326555694850080),(1835,123314123386407213708361757),(1837,1693419986250825779),(1838,1896081969482498099),(1839,747790139418459887994419929102),(1840,8782892480194392264016174996783118),(1842,240186664156269352916145717279),(1843,116009886498963),(1844,96723363809083132045811744),(1845,139103523111051),(1846,113260100632654),(1847,130857253077104),(1848,1116998272919207993),(1849,1108004270018519175),(1850,532372252084288517796600668304),(1851,8154420235271450837128),(1852,9150512902143969075257),(1853,74960116241692341310070841),(1855,1080962878159519856),(1856,8265069192108703334433),(1859,130857319915659),(1861,1135012669682884639),(1862,1026919682966642856),(1863,1134993977985212441),(1864,1135030262004154401),(1865,87421443268753),(1866,31132238179530654429216782),(1867,67705232969259177191153689),(1868,111611772813446),(1870,1035941177416278153),(1872,711652310518341665),(1873,711654513232846881),(1877,8486367031562886520896),(1878,1135043455740551257),(1879,2072715),(1880,1135024764042879065),(1881,1121528812863414441),(1882,1139516268639993920),(1885,824246703410520199),(1886,135801967935574),(1888,100949475365906288218857486),(1890,7932924198398517723281),(1891,279803768724178321057532600345),(1892,824252750724522122),(1893,1013428676904624273),(1895,12322861933837510909966),(1896,11409399883),(1897,139103322177744),(1899,1139541562776739987),(1900,136352395231352),(1901,7600923336367873310753),(1903,132507124932657),(1904,16926990787607296603275286),(1905,8855364983771751915550),(1906,9335079445721964552407),(1907,96723215973969593341706272),(1908,1040450275608043655),(1909,118208171581593),(1910,48060594291948071934803992),(1911,15827815375333176762400),(1913,8855473083357954695207),(1914,1013428676904345745),(1915,195611453197918226425913270297),(1916,8855446047466539458593),(1917,8264961087019841667105),(1918,39881383643391652943156538081409073288),(1919,1121528814205796521),(1920,4178651795082777512440015679045646),(1923,8560262142083443318919),(1925,10551893412126692392977),(1927,37222278540424197716425408041853223048),(1931,74357793392920246273507478),(1932,14508844018487257410486289),(1933,87421711728785),(1934,1292599617871151129),(1935,10588822942266880737311),(1936,869282149592932502),(1938,123705729720470),(1939,14765605023),(1940,100617059156103),(1943,74961887183172657987985472),(1944,9076626847213594787978),(1946,100067303440530),(1948,1121496924475957398),(1949,7932964730244871307328),(1950,1504317179809054790),(1952,9335137963375833579550),(1954,62871485216815312027091079),(1956,1071950180943773742),(1957,1508731716511252494),(1958,7084369463005371957271),(1959,8412728728488221335697),(1960,2015278),(1962,1139534415279661201),(1963,9335079445721628532881),(1964,1139534415279677597),(1966,46848790428935384109146126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520818 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7e03a81ed1e15 0x375c5cf8c330f11 0x54e09381528d93 0x1c7675d8d231dd9) (w 0x1e2406f8b1f0f41 0x1c5438e81530c66 0x3a840ab819d032a 0x1b241d086af0f2e)) (q (w 0xe8438a8ea10d5e 0x20920a9c797033a 0x1122319c76f00ea 0x16bc3bd46af8e22) (w 0x21fc630887b10fa 0x1e7407b88308d93 0xf342338ad88e2b 0x15c44ff87248e3b))) (q (q (w 0x93414f477b91ae 0x1ae434e821d1b52 0x24d210ec6bb0daa 0x29a126c5490906) (w 0x29346e481270056 0x3cc14b4483825a 0x66a3c5cca10f13 0x152429a493594ba)) (q (w 0xb040d38f18950b 0x178c20986c6954b 0xb9c60346c78bc2 0x27043a68e2a9693) (w 0x1e246cb49c18cae 0x195c3a6801e8f13 0x219c2348dd0803f 0x2e2604f8bac96a7)))) (q (q (q (w 0x1e7c43f84550f01 0x6740cf81a50342 0x1a4a22ac7bb1116 0x281444f4693827a) (w 0xd45c4406180c2 0x1a4c030872308c2 0x2840c387d880c3 0xe2444d469380de)) (q (w 0x2e263098a371a66 0xad4155821b1505 0x1ae40b4891b0d3a 0x27c34987230fb2) (w 0x2e2403780990142 0x3b6442386131066 0x6c1be46938da2 0x27c3918169041e))) (q (q (w 0x21ca541cae51c46 0x115457186930202 0xa241c587d915ae 0x3946998833133a) (w 0xdf45c882ff183e 0x184c003800b02d2 0x27c104438b9506 0x34cc1448a37191e)) (q (w 0xe2c54186131722 0x11541c5806088ab 0x2c941448d3280c3 0x271c38682a28717) (w 0xe2c07881870d76 0xc9417d889708d2 0xad403782391116 0x1f640428781035a))))) (q (q (q (q (w 0x21614a80db012a 0x326404588a9112d 0x38e2151c2b50552 0x6b42348b5d0bd6) (w 0x1f64794808b0f02 0x223c1518897153a 0x2f5c0968237108e 0x281403088651116)) (q (w 0xb4c5a342a3800e 0x1f6405288730202 0x27cc5c781bd0e7a 0x1eec699884710fe) (w 0xe341c28a850d12 0x226c71c860d071e 0xbf40728a0500c2 0xa8c39182ff1066))) (q (q (w 0xa8e1be8a0515fe 0xaa65c8838d1a65 0x183439e8a371a65 0x226a192c2751722) (w 0x2f5a154c2750552 0x29465d85fd184a 0x2a14547887e8717 0x307c66a8df71136)) (q (w 0xdf41c5809b0cea 0x328c192806f1722 0x225c234822f0c1a 0x302416987810bee) (w 0x18443282a90546 0x1974042438b84ea 0xaa4604838b1846 0x2194151837d064a)))) (q (q (q (w 0x22f2042c27500c2 0x18ec154c847035a 0x32ec5c582b507aa 0x222c03787d9014a) (w 0x1640a480610c1a 0xc963c08275010a 0x1c8a111c09b0445 0x164192808b02d2)) (q (w 0x35ea192c0850446 0x21413a860d05b2 0xb5c154438b864a 0x1e0465d8b8b056a) (w 0x183403783250716 0x1f6413a814900c2 0x372a030c0850446 0x54c3c7408583c2))) (q (q (w 0x1da40d4876482a7 0x6fc0d6878683c3 0x7d44ef41e183c2 0x218a0fcc1f703f2) (w 0x1b8c3d742239916 0xc9667987d88553 0x37d21c5ce470ee1 0x103401b43d587ea)) (q (w 0xfd64f78529099e 0x2d4222ac1671981 0x2e2c10082d7070a 0x9d4306815f02c6) (w 0xe0410c8d42899f 0x86613a84cf1722 0x18bc5c783f90ac9 0x196c0ec81fb180a)))))) (q (q (q (q (q (w 0x2ecc5d58bff12fe 0x162c16b8be91262 0x8642e68c6916a2 0xe0c26783851722) (w 0x4b422a860d04ea 0x14a67568880899f 0x37aa33ac1fd17b1 0x1a4e27283eb15ee)) (q (w 0x1a3c1538e671871 0x1d9666187e2854f 0x45c0cd8455054d 0x1d9463182c302ce) (w 0x289a153c16708aa 0x28142e686890522 0x26845c7892102ea 0xc4c79a8167099e))) (q (q (w 0x308a153c167054e 0xa9e0b382a70df2 0xb0e0b084a91899 0x1404a82770959) (w 0x14342bb42778c1a 0x1f3c472861c88ab 0x25a40c444ad8fae 0x1be60f38788899f)) (q (w 0x11aa3b2c20f15f5 0x2e7c5af446b88da 0x1e062328aec88db 0x20d225fc701097d) (w 0x1e26416874d0aa2 0xe144108e710749 0x1cbc46189730a22 0x20a4276853d0ada)))) (q (q (q (w 0x20823ddc82d1dca 0x1eec0de88a9870a 0x20d44168ee51052 0x20d23c4c7a90f12) (w 0x4e446647bb870a 0x2092472c835105a 0x20c441488d50002 0x381418b8139074a)) (q (w 0x130c41688231056 0x68c41a88330f12 0x2c843d482a70f8a 0x20ae3dd882111ca) (w 0x20ac3a681391069 0x20b4214482b905a 0x20d2214c8350cae 0x20b428485031026))) (q (q (w 0x1b0441845038852 0x20b4466878d1552 0x2396410883309da 0x193c23285211049) (w 0x24f441882bf0b5e 0x20d447283bb0782 0x20a43dd8821037a 0x2e644178a050a06)) (q (w 0x20ac00b84291066 0x1ea4276882d0f12 0x140e1dd8a0a8853 0x14862b384291761) (w 0x148436086010ce5 0x116c29e882d1062 0x2352290c4ed0ae2 0x3454412864f970e))))) (q (q (q (q (w 0x10a4276882d0a42 0x371c41745218a7a 0x9d41578c0900de 0xad415f80170c1a) (w 0x19ce23283a7055f 0x1e261e0841b079d 0x209433988310d82 0xe241c68ba10c9e)) (q (w 0x230c4d283851042 0x20b4290872f0e4a 0x148629e84290072 0x31d44c58c3d0fc5) (w 0x6ec3e2878d0ede 0x14840ce81a5036e 0x13b455345218f52 0x19ce1c48ba08c9f))) (q (q (w 0x11941c6864f055e 0x269441686c11062 0xe40de856d0e4a 0xe1441084ed0852) (w 0xf3a157c7a90a42 0xf3e1e0841b0aa2 0xf3c46a82af1049 0x1dba157c82d0852)) (q (w 0x2c34299452187a6 0x3942ec8a488c9f 0x27cc5db84b10956 0x29b41e88ca114ee) (w 0x20a42a4864f105a 0x1f12258c429055e 0x14d44f981490306 0x6d478e8abd093a)))) (q (q (q (w 0xe41c288211ce2 0x2b6c3c688330a92 0x13b44168bb7086a 0xabc41485490f52) (w 0x29da21ac4b10852 0xabc4148435079e 0x20d4157c429105a 0x22a2214c835071e)) (q (w 0x19bc3b7843597f6 0x1c7c45444b1905a 0x10d43b78475104a 0x15bc39784b11062) (w 0x15342aa87a9034a 0x20b429e87c508b6 0x117c4144435906a 0x6dc4144435886a))) (q (q (w 0x20b42b089450f52 0x12c62aa87a888bf 0xabc77a4561836e 0x6cc0cf876f0f8a) (w 0x1584414855f0f52 0x343222fc78d08be 0xe5c1ae8c070726 0xe4e290882886bb)) (q (w 0xe5e41681bd0372 0x20b40d281a10725 0x117c1cb88a88727 0x19c380445f8962) (w 0x2082033c1930186 0x20b41e98efb0732 0x2b9c07487e28327 0x65c05a80830112))))))) (q (q (q (q (q (q (w 0x2d463a8ae6816b 0x30c0b98066816b 0x22425f4067816a 0x2e82033c0670106) (w 0x19c022839d0736 0x19e22f819d0326 0xe4c410835d0f89 0x19e03387a9072e)) (q (w 0x1f1441482af1ead 0x20b43d4819f036e 0x3d5205ac0670f1a 0x20840e188290852) (w 0x2d4033878d0732 0x19c1cc84fe80cf 0x20a42148f58816b 0x2d41cc8821038a))) (q (q (w 0x2f9205ac0670ede 0x1e343e28829055e 0x1ea40d981a10376 0x117c033876f016a) (w 0x122c0644067906a 0x378205aca810a8a 0x269434f40c983be 0x106c6a740e98d6e)) (q (w 0x64e463866882e7 0x420ddc2bd0f85 0x181c13741b98372 0x2d0c33441df841a) (w 0xabe14188651072 0x15541aec3851361 0xe5e1ff8c348727 0x30cc6eb8b9f0fcd)))) (q (q (q (w 0xe6e0e187848733 0x54c1cd8d251079 0xe762aa85490737 0xe721ffcea30f9d) (w 0x26843fa439d870a 0x1aa222fcb9f187a 0xd72258c549070a 0x32b44f8435d8a92)) (q (w 0xe3464a826315f2 0x9a44d283230e8e 0x315c2098d9f088e 0x59c42483090266) (w 0xb4017802b00de 0x325c40586151a72 0x264c044877108d2 0x23f42ba81f28267))) (q (q (w 0x315c29b816f09d2 0x2ab46cf841318a2 0x21045ec884904d2 0xac0378167032a) (w 0x202c30a8d39005e 0x2243b88469192e 0x23bc41d42639326 0x317c423865f1086)) (q (w 0x98c09989470666 0xb43b88d3908d2 0x185400280890056 0x325c405899300de) (w 0x98e52a8a608267 0x98c64e805b17b1 0x4ce09987e700ba 0x2432131c6891461))))) (q (q (q (q (w 0x26ca191c53d134e 0x230c6d844bf950a 0x1fd40e287e689ff 0x8ec15941c58022) (w 0xcdc1d442b38136 0xd3c6c385ec8a43 0x5a2b0cb2906b2 0x2e443294575993e)) (q (w 0x17340fd858b02be 0x8bc11d859f04ea 0x284a117cd0514fe 0x17b6179859f9876) (w 0x216a303c2630b99 0x24b42b6869f888e 0x1c0637386ed134a 0xe9c41c83231089))) (q (q (w 0x10cc0a184ed0e02 0x28c4542853d03e6 0xb5412e8b750826 0x6540ce85ed04b6) (w 0x2cdc60f80d701ca 0xe3c15a8a7f02be 0x23c050806f04ea 0x57c0ff8a4882bf)) (q (w 0x24a413a87410566 0x8bc6828a7f0c22 0x57e1c280170aea 0x58c09381d1130d) (w 0x57c710422f9332 0x360469d42b397ea 0xc8e30882d71a3a 0x26c191821916a1)))) (q (q (q (w 0x1a0a10cc15f0566 0x335406e819502ea 0x2e441be8bd9073e 0x57c67f865d02ce) (w 0x86600b82750432 0x8541088217100d 0xc8e2a4895a8567 0xaca2bacedf1111)) (q (w 0xafc73743238646 0x24bc70b45ed856a 0x1c7e4c1882d0e03 0x260c63a831f1925) (w 0x14bc209865f01ce 0x178c1348e451b3a 0x173400b87b5037a 0x161c0e5841d10be))) (q (q (w 0x2d5c3cc838f0d1a 0x325419188790b16 0x22144ad853d070a 0xc7e10b8211042a) (w 0x884728857514c5 0x221418f882d1cf6 0x21e43da81bd0a7a 0x9a410a8385192a)) (q (w 0x217c2e680170bc6 0x84410b81cb083a 0x162c1c7868d0b0e 0x72e445895b0646) (w 0x72c32e865b0e3d 0x6f44ad853d1116 0xc8c43c838f0f6a 0x85c1088385192a)))))) (q (q (q (q (q (w 0x17b453141cb842a 0x1964442882d0442 0x9a400b81cb0caa 0x1ed40de85e30b9a) (w 0x85c1c2838f192a 0x162c10a82110b0e 0x201c19188790d1a 0x72e10b8211042a)) (q (w 0x1a0a18fc27f04d5 0x182c2f045758a96 0x17b62c58587083a 0x14f43da81bd0ddd) (w 0x84464a895b071e 0xc8c43c8215042e 0x5c15f85ed10be 0x32542c585870b9a))) (q (q (w 0x222410a82170422 0x72c5f442b38566 0x84440383850566 0x24020e5c217042a) (w 0x72c1e9421181e2 0x85e32c8b26842b 0xac04b8c1f19e9 0x258c336409781be)) (q (w 0xc8e22985768567 0x4a401580331759 0x226a094c6d101be 0x2a943c143d38622) (w 0x12b2229c7a11132 0x1afc4e381871ad2 0x22742b7872f0e52 0x8344e68555181a)))) (q (q (q (w 0x14f42f5821b047e 0x5c29b85e5158a 0x16402d84bb140a 0x1074305805f0842) (w 0x2ac422d8bad00de 0x7f4725423f8396 0x5dc23a823f0843 0x2eb420e8ab10056)) (q (w 0x37c078860b0946 0x4a426e84df0da2 0x11dc191423f8396 0x2ac2191c1cb0946) (w 0x28a23ac12909ba 0x11d423f844d1ac6 0x37c01581fd0402 0x4a426e8bad047e))) (q (q (w 0x72c2518476889b 0x11d4305808688eb 0x4a411f844d09ba 0x21c04c8322810f) (w 0x134c26e823f089a 0x72c68c40878252 0x59c04380970133 0x141c4764087810e)) (q (w 0x190a04bc1cb09ae 0xd8c49941298396 0x195c3a68cd8847f 0x2bbc43d43238396) (w 0xf1a1b1c8b90faa 0x72c46643c78396 0x11d60e589f8889b 0x28ba256c1cb12e5))))) (q (q (q (q (w 0x72c23b44bb8396 0x135e0e588fc88ef 0x275a283c1cb14e1 0x72c53b45878396) (w 0x17b60e58ada8b17 0x22007c1cb001d 0x72c2e740098396 0x190e0e58bea8b9f)) (q (w 0x1d32377c1cb1719 0x72c360471f8396 0x1d360e588a48d83 0x204a3c2c1cb16d5) (w 0x72c0c0478d8396 0x1e660e58bbe8303 0x27a23d3c1cb0f4d 0x72c48847a98396))) (q (q (w 0x10de0e584368f6b 0x305a3aac1cb0ea9 0x72c51047bb8396 0x204e0e58c109017) (w 0x18ea415c1cb1899 0x72c66d463b8396 0x21060e5896a905b 0x11ca42fc1cb127d)) (q (w 0x72c16344738396 0xd7e0e5835e858f 0x355a43cc1cb1a89 0x72c69d48858396) (w 0x222e0e58a689113 0x37d244ec1cb1be5 0x72c6c648a58396 0xbb60e582ec9153)))) (q (q (q (w 0x2cc245cc1cb17c5 0x72c0bb48cd8396 0x23960e58e6a82ef 0x2cfa3eec1cb0fb9) (w 0x72c16f48ed8396 0x23be0e58a8085bf 0x121a47ec1cb16dd 0x72c1b044878396)) (q (w 0x19be0e5866e86c3 0x3d3a480c1cb1a61 0x72c6a849118396 0x17ee0e585fa925f) (w 0x7720a5c1cb0295 0x72c17c41dd8396 0x7960e581e485f3 0x2522499c1cb1a1d))) (q (q (w 0x72c498493d8396 0x24fe0e58e8c9263 0x17a166c1cb0599 0x72c006405f8396) (w 0x25160e58970801b 0x194a4a4c1cb181d 0x72c44746538396 0x4de0e58136911f)) (q (w 0x2b32489c1cb1225 0x72c6e5495b8396 0xf0e0e583c292c7 0x21b22aec1cb0ab9) (w 0x72c2da486d8396 0x16e60e585b88b6b 0x15a24b4c1cb14d9 0x72c40b45698396)))))))) (q (q (q (q (q (q (q (w 0x25ae0e58b0a902f 0x381246ac1cb11a9 0x72c39049718396 0xf560e583d48e43) (w 0x156a126c1cb0499 0x72c042455b8396 0x18ae0e5862a810b 0xb0a00fc1cb003d)) (q (w 0x72c05a42c38396 0x3260e580c8816b 0x2cf20e5c1cb1a2d 0x22144a349738d7a) (w 0x84e1098659069e 0x25fe42681010695 0x2ae05580870d55 0x1aae3d889211099))) (q (q (w 0x2fa24c1ce0110ad 0x2da40bb49938cb6 0x9d42fb814a934f 0x1bc355414b8c06) (w 0x68c1da83b117ea 0x52e41b814b0f5a 0x180c0a58d811111 0xd2c156871a8297)) (q (w 0x213442a81010682 0x180c13a89211476 0x20dc16c8773035a 0x213a0a5c14b05ae) (w 0x23bc3d887ad034a 0x250c1ec884d0f0a 0x1bc259847302ee 0x107404c87e90a6e)))) (q (q (q (w 0x269a239c3b50762 0x1aae20e80ab07c2 0x5a416688e30dc9 0x212c2398c5910ae) (w 0xd2c38b870d1b4a 0x20344c9884d0202 0x52e1d983b10296 0x17bc360849b176d)) (q (w 0x6f442744738156 0xe3c2a48e170f5a 0xec4263871b1186 0x213451d8855076a) (w 0x126e5cc8385106e 0x1e4442781d30ab5 0x1d2a2adc4f909e6 0x131c24d87131496))) (q (q (w 0xe1441b83410ab6 0x28ec42a83b50762 0x52c3e48b99109a 0xa0442b414b90ae) (w 0x1f2224dc14b140a 0x2643b9816700e6 0x116c222884b0902 0x120603783b30762)) (q (w 0x212c6d2898f0f91 0xec403784811356 0x9a45dd44818766 0x120422582a11096) (w 0x1cdc38786010766 0x1a8c371831b01e2 0xec41db85970e72 0x214424d880d0442))))) (q (q (q (q (w 0xaf43b944818296 0x17bc1c288c1106e 0x1a8c4788857056a 0xec411085970e72) (w 0x156e0a58851076e 0x2032360c00d10ad 0x260a2adc55b0936 0x23c422282b508b6)) (q (w 0x1ce439b86a30e1e 0x126c40682210b2e 0xecc1d8855b1096 0x156e0a58851076e) (w 0x2bac0e78b2d0695 0xcfc5a488368dc7 0x1f243b986e30f22 0x112c6d2806f00ee))) (q (q (w 0x1c6438783370766 0x203411085970e6e 0x52c42883b1076e 0x1b8e1c288568297) (w 0x1b0442a8341106e 0x156c134884b1bb6 0x52e24d84810296 0x12061db83b11405)) (q (w 0x1dcc42782150f21 0x6b40d881a90937 0x1b06055884a8ab7 0x196c03f88d50155) (w 0x3694240884b10a2 0xecc1d8870d11ce 0x1b9c389897f0dd6 0x214c15f855b0752)))) (q (q (q (w 0x1b044bf48898296 0x26941d983b11b4a 0x22bc24088510e26 0x29ac5bf81fc8d83) (w 0xa7418a806f0696 0x292459d82690536 0xbd427686c10f92 0xed41db86410cd6)) (q (w 0xd040a58853057e 0x21443a98713119e 0x212a18ac8af0902 0x674225842f0036) (w 0x59c0cd819500de 0x1f22217c3b30762 0xc64078842f1112 0x269446383150c6e))) (q (q (w 0xe8c37386e90db6 0x21541a088570712 0xc560a58853057e 0x195c38f807f10ad) (w 0xe8e38986c112fe 0xafc42b855b074d 0xe8c373814b10a6 0xe8e41b87c9101a)) (q (w 0x1a8c5da8a01053d 0x214411084810e72 0xc541d181671476 0x52c4298837057e) (w 0x75c0c04315901a 0x1dc427845b0ee6 0x112c45184450f92 0x6061d983b11b4a)))))) (q (q (q (q (q (w 0x1d2218ac6e30629 0x227a1d1c3b50762 0x10be5028315083a 0x25fc1a582110f91) (w 0x16bc5bb4211862a 0x27242bb885508b6 0x4e42a485eb0a0e 0x28145a885cd0c1a)) (q (w 0x52c42983b30762 0xd2e18a884b10a2 0x2c8c42a860d1391 0x213c451870b0eb6) (w 0xedc1d983b10696 0x52c4298851062a 0x1bca1a5c42f1096 0x1eb44518465037a))) (q (q (w 0x14f42a48555109e 0x1dca240c3b30762 0x111442784690422 0xec438787191146) (w 0x212c0a588530766 0x1b92108c34b085e 0x1dcc6a982d3001e 0x17ac15583890b82)) (q (w 0x2bfc30682751952 0xe1441b8a050b9a 0x1d3c2cb821b10ae 0x10bc42582110e6e) (w 0x214c1db83b110a2 0x126a108c3150296 0x1c3419f80751146 0x1c6c38b82ad0f62)))) (q (q (q (w 0x1f244bf81010ab6 0x21341c2815f106e 0x214c1da83b30762 0x84430882950296) (w 0x8445cc8315071a 0x52e18a827510ae 0x298437286891ba9 0x107446a85b71336)) (q (w 0x4e40a5884b027a 0x84418a885704ea 0x57e22d8ed28297 0xec44518445109e) (w 0x146428342118766 0x30f454586e4855b 0x1dcc3e481d71d76 0x187c42584691b4a))) (q (q (w 0x22bc38787470da2 0xec459185af0e6e 0xafc42883b70766 0x52c411812d106e) (w 0x2d144204315901a 0x382a1a5c3bd0a92 0x20746a1442f8be6 0xea2217c42f0bd2)) (q (w 0x20dc16480b30262 0x230c0a58823025a 0xec422587110d62 0x2fa442940b38766) (w 0x208c32f80b30263 0x1dcc2338aed0296 0x1bc3c8819d0392 0xec448189d1032a))))) (q (q (q (q (w 0x52c411811f0766 0x1b4442540b382ae 0x2ce0a588230166 0x126e0a586d11045) (w 0x724225806f1555 0x119c38b87730e1a 0xecc1d88ce5098e 0x212c059884d076a)) (q (w 0x42c3b141c98936 0x208c0e484f50f22 0x213c059884d0296 0x33a45288ba88167) (w 0x1e0442986010e96 0x215c42581670a6a 0x1c942b686d10a7a 0xecc1d884c70e26))) (q (q (w 0x4b441b81bd076a 0x31ea0e4c14b1046 0x3acc2de8755140a 0x14660a5882305f6) (w 0x214429e816518bd 0x1d6c39285970ade 0x228c232870b134a 0xecc1d8851910a6)) (q (w 0x270c0a58823076e 0xccc10d86d11096 0x1964085835b162e 0x13cc27a88550f22) (w 0x20dc0de81c909da 0x5960a58823025a 0x2964451880f0ee5 0x240c4068853198a)))) (q (q (q (w 0x59c17f82a717d2 0xecc1d886d11096 0x208c32f812d106e 0x1eb40b2884d0296) (w 0x22a20e4c84f0166 0x215c5248389071a 0x7244ab833504aa 0x594426865f023e)) (q (w 0x52c41180b30f5a 0xe8c42a40b3909e 0x208c32f8659109a 0x35b437241658296) (w 0x62c4068aff0bfa 0xec407886d11096 0x2cc3e481b10766 0x52c411812d106e))) (q (q (w 0x21520e4ca05109e 0x17ac4298b0714a2 0xec430685cd0502 0x208c368884b076e) (w 0x214a12ac8570296 0x2fa41d1ce61057e 0x1c44385895d02ca 0x95440680811b4a)) (q (w 0xecc1d886d11096 0x20dc05987c90362 0x213c0a58823025a 0x5960e48851140a) (w 0x726055874d1285 0x1bc4298bcd0ee5 0x111422588a308ce 0x1daa12ac3b30762))))))) (q (q (q (q (q (q (w 0xaac28cc711056a 0x6c411c827504aa 0x4b441b80b30f92 0x1824368884b109e) (w 0x9560a5882302ca 0x2e5c38880f10745 0x20346d2818b0102 0x1974368884b04aa)) (q (w 0x2cc3e481b102ca 0x20dc1d983b1109e 0x2ce0a58823025a 0x5960a58b711045) (w 0x1b9212ac8ef149d 0x2f9c18b8b2712b6 0x185418a848110aa 0x2b84425812d106e))) (q (q (w 0x2cc03f81650936 0x52c411865f10ae 0x52c411865f0262 0x230c2908d5c8263) (w 0x2c9c0ce8711078e 0x162c2bb85790302 0xc541e8848110aa 0x2cc368884b10ae)) (q (w 0x214c15f813102ca 0x208c096883717d2 0x212a0c0c80d0296 0x131c36884ed0422) (w 0x2c8c39b870f0e32 0x21341da83b70762 0x196442a88570262 0x208c0b288510302)))) (q (q (q (w 0x39143b941318296 0x23b4134819d091e 0x17bc1a58a13049a 0x2cc41b86d11096) (w 0x60432c8857140a 0x208c096880d02ca 0x2ce09888530296 0xad44948d7b0651)) (q (w 0xa042f588530e62 0x215450f88510b9a 0x9d4528868f16e2 0x208c05988570c1a) (w 0x2ce1d883b70296 0x2bfc706816903f5 0x163c5028131846e 0x25dc31a89188297))) (q (q (w 0x1dda0b2c4650b5e 0x116c23488eb0172 0x18542258479079a 0xad4037858f140a) (w 0x2bfc7368e0c8303 0x2b0476d83a68423 0x60441c82111aa6 0x1d443a388c3134a)) (q (w 0x4b452880610932 0x17342f587411a7e 0x163c502889f0826 0x183413a82ab056a) (w 0x13cc03041818296 0x354c3ba8a5114de 0x3a0442d88590422 0xe3c3a08d3f025a))))) (q (q (q (q (w 0x17342f5861516a2 0x183413a82ab056a 0x26c47ae87ce849b 0x22c04783cd1c1a) (w 0x11e4232843310d2 0x1bc15a8181049a 0xe3c15585eb0826 0x173444f8d3f0e82)) (q (w 0x2bfc0a5827516a2 0x163c50286150c1a 0xe1441e414b825a 0x375c3f341819102) (w 0x22126cb2f1b26 0x4bc30e431595f2 0x61435d89c70296 0xaac2f5806f056a))) (q (q (w 0x1b4413a85cd0e82 0x22f2097ca050c1a 0x1d04155806f056a 0x8e414a80db04ea) (w 0x4c409740db8c1a 0x36e0ad80db140a 0x20742fe891f100d 0x36c0528281111e)) (q (w 0x1d0457f86d102fa 0x9d415585cd051a 0x1fd206dc1310c1a 0x56c475816918fe) (w 0x2f405c82111c1a 0x1c3406d8d5305b2 0x1bc20981850d76 0x9d43a0889f0556)))) (q (q (q (w 0x2bfc30686d10262 0x93a05ecb71140a 0x36e336866b0c8e 0x4be1a08d3f1069) (w 0x2e94403864d078d 0x19fc50285c518f6 0x195c2de8bed0cfa 0x161c2dd85a88423)) (q (w 0x2c241f38bd515a2 0x23bc29442398cb6 0x20ac271810707b6 0x13b40b48b8f0952) (w 0x18dc0c9424f8cb6 0x3a3c0c2817f0d72 0x151c63b81730292 0x1f6c44d8529068a))) (q (q (w 0x16b430489c90f42 0x3a3c2a5857e82ff 0x2e8c35c8187033a 0x2b1444d8529068a) (w 0x2040bf83c70b7e 0x16a400b87a10b5a 0x20d407885fd0222 0x2f542518ad10fb6)) (q (w 0x2c241f38b7f15a6 0x219c304865b1276 0x17920bfc4ed0156 0x9e45ec4193898a) (w 0x32b460e832982d6 0xf6c27481930b76 0x1794251843d078e 0x5ac2118a8717ce)))))) (q (q (q (q (q (w 0x182432d817f04f2 0x3b1c440417f89da 0x1f6c59b88ef002e 0x307c1ed88990f42) (w 0x20d43218107022e 0x93c415853d09c6 0x5a45c784a914ea 0x219c0bf80070016)) (q (w 0x5fe276865b0156 0xcc26e87e907d5 0x1f6c2f887a08327 0x47408885371102) (w 0xf1c49d841b18ee 0x14a2127c4a30952 0x195c4778c871b6a 0x93c27185350d1a))) (q (q (w 0x13b40c987dd10ce 0x28145a880171132 0xaa418d419382fe 0x16946da87a1068a) (w 0x1a3432b8c871136 0x2d4400b82211132 0xaa60788895140a 0x1ad476581ab1101)) (q (w 0x2124617826908a6 0x1f6c3d080810ae6 0x20d449d811d0222 0x3a3a1d1c0f11132) (w 0x104c440818b0aea 0x1e843ed8ec70792 0x45c29e84e30a76 0xe8c5c784a9020e)))) (q (q (q (w 0xeec54f88670552 0x226427680f10326 0x28145a880170442 0x64e41a817f112a) (w 0x3694037819b0fb5 0x1cdc351870f0542 0x226c13489b90e72 0x1a3432b8c870826)) (q (w 0x139c29d88670792 0x225427687e909ca 0x28145a880171132 0x16946bb42a982fe) (w 0x22432b82a10f06 0x66c274826900de 0x22642768cc917b2 0x5c11082a90952))) (q (q (w 0x5fc44a8a0516a2 0xf5444043b1906a 0x11a423287a10f06 0x1d1c3d7804f068a) (w 0x1b5c46786a30e1e 0x226c2d282690542 0x22643468657190e 0x28145a880170442)) (q (w 0x2604150404f912a 0x9a4440853d1d22 0x312463b85371172 0x13a41ee83c70836) (w 0xec43ed8081009e 0xaa4251889909da 0x28145a880170442 0xec641a817f112a))))) (q (q (q (q (w 0xece1f1847509d1 0x12a449d83b110ce 0x88427681930552 0x22545028b51002e) (w 0x238a0c9c83502fe 0x182c54f841d1c5e 0x1e0c01d8e288553 0x61434c87a1033a)) (q (w 0x3d121d8c7bd0e5a 0x110434684e91ce6 0x179c63484310f06 0xa7c13482b50582) (w 0xec435d86d50542 0x88450284ed0782 0xf1a1dac17f112a 0x139c27484a307ba))) (q (q (w 0x13b41da8b810d1a 0xaa443380811132 0x5fc5028b51002e 0x6742bc8ce0876b) (w 0x14bc27283c90ffe 0x13b41da84130a62 0x2040b4815d0292 0x2d4400b82a910ce)) (q (w 0x59c3ed817f140a 0x169419b88b4876b 0x1d6c2c989590b5a 0x1e8435c863d1d1e) (w 0x3c40888189099e 0xaa44338081076a 0x5a40b3893b0fb6 0x8840c9814902ba)))) (q (q (q (w 0x13b444c8b51002e 0x20d40bf8895140a 0x226c19b82108313 0x219c74788e112b2) (w 0x5c5d687a10442 0x17f4019802b0222 0x5fc44a84ed01e2 0x64e0b387db02ba)) (q (w 0x104c29889f50ffd 0x1b5415082690bd2 0x88404081850d76 0x168412c42118292) (w 0x14c416a84e509ce 0x180413a889f1716 0x6743908ce084b3 0x1394251817685ab))) (q (q (w 0x219c1f1841d076b 0x96400b82d50422 0x5740b387db0326 0x180441a889509da) (w 0x64e0bf8a05174a 0xf544248a110f05 0x11742b743b783ce 0x220427d8e57130a)) (q (w 0x3f40a68691076e 0x223440287bd1c52 0x1106059808109da 0xe0c424812f0d49) (w 0x3443d080430882 0x4c0c288e10d6a 0x1b5c49686a107e2 0x20415088cf0dce))))))))) (q (q (q (q (q (q (q (q (w 0x4be0d8891c8087 0x67416a89331102 0x2f6444d82690086 0x13a42518657078e) (w 0x28145d2860109ca 0x13b40c983b310ce 0x20d40bf88950442 0x173c22d87fa8087)) (q (w 0x2f642ec82d51102 0x139c29d878511de 0xf741e384a30a6a 0x28145d280810086) (w 0x64c1d9886702fe 0x744294404389da 0x1b9c5088849149a 0xa843c1889b119e))) (q (q (w 0x9a403780890cae 0x2f640cd819d09d2 0x10c3ed81951992 0x5fc44a84ed0442) (w 0x2562021c193106a 0x1c821d9c1a9067e 0x9a429486b5033a 0xecc4248c2f1392)) (q (w 0x1e843ed88670102 0xac088811d0132 0x5c110804301e2 0x225449d81931e6a) (w 0x6245d28601106a 0x2382021c17f140a 0x27241c1889b05aa 0x1e843ed83b31092)))) (q (q (q (w 0x18040788107022e 0x5a425487e910ce 0x212451c87da8327 0xb7c1718783199a) (w 0xdf45c8880705bf 0xff45e0862f0bb2 0x64c27283eb15ee 0x225427682950442)) (q (w 0x28145d28c7b0c02 0x14ec3f4800702fe 0x2920c9c1690952 0x1cf431783eb091a) (w 0x188c403886d09ca 0x2cdc2e68b9101ba 0x64c00b82a704ea 0x1c0b484a90fd2))) (q (q (w 0x6243008c7b0086 0x20d40bf8a0509da 0x6260b58bd88087 0x10e021800b0651) (w 0x9e42118be91895 0xc541ab85288327 0x106c63b85f90012 0x128c6aa83c70612)) (q (w 0x48459c8b0909d2 0x5fc50281931276 0x13b40218a750cbe 0x2e94459869a8327) (w 0x35541e38081066e 0x2f427484a3002e 0x68c0908b391612 0x59c3de893b0fb6))))) (q (q (q (q (w 0x64c0a4815d02d6 0x197c53a884910ce 0x2814021812d0da2 0x39a2021c4ed02fe) (w 0x4b442488b31cbe 0x1adc36a86e717d2 0x5c04081850d76 0x1f6c0d18121017a)) (q (w 0x5ac0b387bd1276 0x197c0a4815d02d2 0x1b44433812d1092 0xdf4092889a817b) (w 0x24ec3d082790692 0x4b442481210226 0x44e19b881f017a 0x9e4138888503f9))) (q (q (w 0x267c5f488b282ff 0xccc10d812d1092 0x44e32f83370226 0x14f42a58be11101) (w 0x4b44248be70327 0x12a408c882a8347 0x106c1e3411997de 0x8f41cb84a31172)) (q (w 0x197c3048ad316da 0x150c22e84468653 0x2d5c3738645134a 0x1e8444083a51596) (w 0xfc459c83bf0a12 0x106c4ad83c71136 0x212432f888d0826 0x24ec0b68867025a)))) (q (q (q (w 0x68c36882950232 0x2cc05e80430226 0x4b40c9884887e3 0x14d20c9c0430226) (w 0x14da220c4a3178a 0xca422083f10326 0x10c0d181191276 0xa5405e865f0da2)) (q (w 0x2fa444c41938226 0x38c413488c50347 0x4b442483091c3a 0x38c2194c6d110ce) (w 0xca4198833302fe 0x177469f417f825a 0x64c003812102fe 0x1b4443380810226))) (q (q (w 0x279a194c65f017a 0x7bc135840d1022 0x135c36785070b0e 0x116c34b84e909d6) (w 0x111c068814d0792 0x26940c28e3b1b4a 0x9ec14786e70d6e 0xca41be8c19074a)) (q (w 0x4840bf84130836 0x197c40280070026 0x5f405e812d1092 0x2040c987bd0226) (w 0x34605986d110ce 0xdf20bfc1191275 0x5fc13c84231c62 0x2f4096819301a2)))))) (q (q (q (q (q (w 0x1b444338081052a 0x128c416857e81a3 0x220428685750a96 0x6b40d887a10f06) (w 0x3440ce87d30352 0x346096884902fa 0x141c3c184690e11 0x31dc0eb88991166)) (q (w 0x4b4424865f17d2 0x47c0ca86d110ce 0x3443ed890300de 0x4ac00a417f817a) (w 0x1e0c0f982bd06e2 0x219c0968849111a 0x22043de819d0da2 0x46466240158166))) (q (q (w 0x44c0c9817f002a 0x240c0ca806f033a 0xa5406887db023e 0x131200ac0bd0da2) (w 0x18344cd8537085e 0xbca068c2751722 0x223c1558ca30512 0x48411b8d531e62)) (q (w 0x2cdc06884231276 0x5c306827518c6 0x4b432f80bd002a 0x18bc47b84e4802b) (w 0x2d44311886d10d6 0x12a44158a050bc6 0x2e4406e8007171e 0x543068b371e6a)))) (q (q (q (w 0x21ac34940bd883a 0x225463d880705be 0x1c5c7882b140a 0x2e445ec80dd19aa) (w 0x108c00a883506fa 0x2f605e8017083a 0x6a451a88b11b65 0x2f45818c8681a3)) (q (w 0x33544458b8e817b 0xdf45c88bd901ba 0x106c00a80bd0d1a 0x1e84470889a817b) (w 0x113438f82211d22 0x2c2444a80170a0e 0x20d434686090c1a 0x1074433841b002a))) (q (q (w 0x5a449d853102ba 0x44e0b387db0846 0x3a440408c710345 0x1d0428380171102) (w 0x10c5338b671612 0x1074433841b0826 0x444108417f8fb6 0x88447087a1089a)) (q (w 0x64e20e88670836 0x113403a8b210d35 0xb5c12c87831092 0x35ec2fe82d9056a) (w 0x226c16a8193002e 0x160432b8895190e 0x1f6c089817f0cb6 0x5a40b385311276))))) (q (q (q (q (w 0x20d405e814902ba 0x219c211841b002a 0x231c4fd4075883a 0x62205ec6b90c6e) (w 0x44e03a8a25002a 0x21245f483810bfd 0x47400b87db01a2 0x13a43d088670bfa)) (q (w 0xf1c1ee83bf06d2 0x24ec5848e730946 0x29f400a88350226 0x22b2089c075144a) (w 0x1ef43ed872d017a 0x2f60a4815d02ce 0x1c7c3d0889b17b2 0x20d40218113089a))) (q (q (w 0x44e03a8a25002a 0x5c15a860d1af5 0x2b7c4e380810c3a 0x3a4468a84650e52) (w 0x5fe3ed81491102 0x226c05e84550f41 0x238c433817f1632 0x5cc29b8f271276)) (q (w 0x10c421e889917ce 0x5441a80431726 0x1d45128a7d0bd6 0x44c346807882ff) (w 0xed203ac07502fe 0x444108886707c6 0x2f416a87a1089a 0x5441a804302ba)))) (q (q (q (w 0x28940fe8275002e 0x196c44a807504f2 0x195c44d85811702 0x23841db87a08227) (w 0x5fe4f582d50e42 0x152c440812f0ad9 0x233c49686e702fe 0x219c04082a10dae)) (q (w 0x44c29b84750a7a 0x16045c082690086 0x225411086571136 0x1d413a80170cb6) (w 0x2122089c015106a 0x15b45088881149a 0x1b5c467892d0dce 0x14f40ce82a10f06))) (q (q (w 0x4740ca806f0112 0x1f6c0b38a3f1e4e 0x225444d82210226 0x20d4021865b0cae) (w 0x9d400b8269002a 0x1d413c8a2503fa 0x2f41d141138d1e 0xf741df84e90f42)) (q (w 0x10c58484a3078e 0x9d400b8015106a 0x4be03a827903fa 0x6ac26981950fb5) (w 0x2f46af853b033a 0x141c22688810f42 0x1a345128043025e 0x182c43386011132))))))) (q (q (q (q (q (q (w 0x44c30488950442 0x20d403a8275002e 0xde41d140bd802a 0x128c1e38a9116b6) (w 0x2f444d871f1612 0x182c44a88670442 0x44c34686010c12 0x9d400b8015106a)) (q (w 0x1d413c8a2503fa 0x21245618880817b 0x1e84747899711be 0x10c078811108a6) (w 0x7f413a801704d2 0x2f403a8279144a 0x2252089c8990fb6 0x44c5ea83b11bf6))) (q (q (w 0x9a400a88350102 0x28940fe8275002e 0x2f41e0807504f2 0x182c4ec41138fb6) (w 0x14b45f48112825f 0x2c240a4815d06f6 0x195c739812f10ce 0x1d413c8a2503fa)) (q (w 0x14e2089c5371e4e 0x20d444c824f17aa 0xeec13a8017002a 0x14b4739812f10ce) (w 0x9e451281fd1612 0x2f4089865700ea 0x2e945dc8a048227 0x28940fe8b090226)))) (q (q (q (w 0x195c05e807504f2 0x1d42ed89c88227 0x6260e1851682ff 0xa8415a832f075d) (w 0x1ef20c9c22111e2 0x15ac0db853d02e6 0x64c36b892d1a2a 0x8840c4884906be)) (q (w 0x11944e48609112a 0x22640bf82a910ce 0x144c44087a117d2 0x10c32b81130f4e) (w 0x9c41348015106a 0x28940fe8275002e 0x44e05e807504f2 0x28145d288db1131))) (q (q (w 0x5fe3ad88c70b1e 0x5fc0c4cb991129 0x44c44d80bd0086 0x8840c4417f8da6) (w 0x5441a817f0313 0x5fe03a8275002e 0x20d2058c0b10fb5 0x9d400b80150312)) (q (w 0x2e7c3ed418980ea 0x1dc040832f0f06 0xa84037812f10ce 0x5c134817f0312) (w 0x9e451281fd04ea 0x18dc36e417f80ea 0x22040ce806f11a6 0x31dc0ca819b0a7a))))) (q (q (q (q (w 0x10c0b38f27023a 0x7f413a801704d2 0x2f403a8279144a 0x20d40bf88490682) (w 0x626089889b002a 0xa8436e8e5d0da5 0x6243ed41938682 0x20d402181930102)) (q (w 0x9d400b8269002a 0x2124089889b00ea 0x16343ed418982fe 0x66a0d1c06f0102) (w 0x93e08e82118112 0x19bc6ff425982ce 0xad445982bd0f06 0x1d7435181a3053a))) (q (q (w 0x16ac2d685d70cda 0x196c30483e70b52 0x62410d8221112a 0x9d400b82690086) (w 0x1d413c8a2503fa 0x21241a080bd0782 0x226c00a883502fe 0x2c444041138226)) (q (w 0x1e0c47f87bd1132 0xbe40bb8471013a 0xf8c47184591292 0x5fc08988670c16) (w 0x7f405e83bb0782 0x5c13c8269144a 0x226204ec07504ea 0x1b1c22d84691526)))) (q (q (q (w 0x17642ef8849057a 0x9d400b80810bba 0x27420e886700ea 0x1be439040b18f06) (w 0x2254110804f0d6a 0x1a3c3de865b0342 0x9a400a8835010a 0x9d400b80810836)) (q (w 0x2c43c1841d10ce 0x2c603a809d0bba 0x3b3c68d81af194d 0x10c3c180b11102) (w 0x9d400b80810826 0x27420e886700ea 0x225422682388163 0xa8451a82210f42))) (q (q (w 0x219c04086a30d7e 0x225432d85aa817b 0x2122089c21b0442 0x18b444d82e70326) (w 0x3cc3d084d70cae 0x112c1e481130d6a 0x2fe422d80bd0e22 0x20d40218b151132)) (q (w 0x104c13c8269002a 0x17742ec85df0836 0x1d413a80170102 0x2c404e841d10ce) (w 0x6c448e8ce0817b 0x212205ec567017a 0x5f40d48e8f010a 0x62c1e48112810b)))))) (q (q (q (q (q (w 0x1e2c04281138d6a 0x2f444083d50f42 0x9a400a88350162 0x5f42ee85df0826) (w 0x1d413a80170102 0x2c604e841d10ce 0x220205ec0810225 0x3cc05e81ab010a)) (q (w 0xff4314804e810b 0x222c4158af707d6 0x2143d08db50976 0x24ec0b48b8f0952) (w 0x5441a80810162 0x9d400b827904d2 0x17642ef841b0826 0x107443380750bba))) (q (q (w 0x346c363404f813a 0x74c03782bd1102 0x6540cd87831092 0x1e8461b8a991e42) (w 0x37fa042c16710ce 0x226422d8d1b0172 0x104c0218c7117f2 0x107443380750bb2)) (q (w 0x6540ce819b013a 0x10e02787db02ce 0x195c14e88bb1dcd 0x1e0c0538e73057a) (w 0x29340eb85071092 0x66c0ce80431102 0x106c1348015032a 0x1f6c042812b02ce)))) (q (q (q (w 0x177c2ec85dd009e 0x9d400b809d083a 0x24ea00ac07504f2 0x52021c11d022e) (w 0x59c021819b00de 0x1d413c804f0fb6 0x10e037898e802b 0x1bda027c52b1115)) (q (w 0x13a411283dd0102 0x1a2c514871f0dde 0x174c1c28b8f0712 0x33fc347804f002e) (w 0x107420d8043002a 0x1bdc6138c0080eb 0x2f62042c06f02e2 0x2d5427285d90a62))) (q (q (w 0x2e3c00a83bd07ba 0x186c70f8618813b 0x16bc4dc88af0e8e 0x27f443088631b22) (w 0x2ddc67e87ce8163 0x1f5c3ec85af161e 0x17bc05880810faa 0x3084636806f0bd6)) (q (w 0xd40148741002e 0x1a0c272806d0792 0x130c04e85871026 0x197c20d841300de) (w 0x2e645028ca90cae 0x1a345c78085002a 0xa6021841d00ea 0x90412983851e1d))))) (q (q (q (q (w 0xe24004409d806e 0x31b404e803d0163 0x240205ec06f002e 0x1b405e873d0712) (w 0x113426a84d10d06 0x2e3c0428029119a 0x107420d804300de 0x1d43468ca90cbe)) (q (w 0xa600a8b99140a 0x3cd400b809d18d9 0x7ba089c06f000e 0x1bc636828b070a) (w 0x1d0439e824482ef 0x44c0bb801702ff 0x1394226874d081a 0x197c20e804300de))) (q (q (w 0x14ac25685490a5e 0x32a4014855500da 0x2e6450280750d1a 0x3642089c41b002a) (w 0x298c11081898642 0x50c182837d04d2 0x78c15a8dc102de 0x344c0bb828b018a)) (q (w 0x243c0bf801718da 0xf7420183fd0802 0xd74036811309aa 0x15242aa84ad0a9a) (w 0x197c65480290a5e 0x2e6450280750d1a 0x106c021806f002a 0x2044d14029883a)))) (q (q (q (w 0x353444f40759a5a 0x44e3068741184e 0x197c466844d0179 0x20b40a1809c817b) (w 0x2f427284a301de 0x94c1c78293018a 0x197c4ea8241041e 0x2ba42f08ca90d1e)) (q (w 0x4bc6368015140a 0x289408980170086 0x9c01a806f0052 0x232c0f7828a813b) (w 0x2e6404e40bd89ae 0x2fa41328036813b 0x196c1f385a91476 0x136c1ee880a81df))) (q (q (w 0xf1c251880a82ff 0x5fc01b803f0317 0x3bc5028ae90d1e 0x4bc6368015013a) (w 0x289408980170086 0x5da01bc06f0052 0xf7401f84110a0e 0x31b44838b5b077e)) (q (w 0xdc346807f0316 0x44c00b8043025e 0xa4532806f144a 0x182c69e4037802a) (w 0x80437b808102e2 0x28940898017006e 0xa603780430052 0x300201bca250841)))))))) (q (q (q (q (w 0x1bdc0fd81710e82 0x204192403f80de 0x41404ecd2d00ea 0x1a3c4e484d909c2) (w 0xe2464488a91732 0x152467584ad070a 0x32a404980ef98da 0x5c5818b8f020e)) (q (w 0x2e3c59b855506ba 0x106c20e803f02d2 0xa400a8c1f006e 0x24e0b38674806f) (w 0xa401b811f022e 0x4162ee837c806f 0x5c47368c1f144a 0x412089c60b0102))) (q (q (w 0x4be0b48a2501ba 0x4bc37b8cc30125 0xdc30680170226 0xe1472740378052) (w 0x1f5c3ea82210127 0x218c6c880928227 0x1cbc35181130102 0x33ac0bb845b0ade)) (q (w 0x14dc29e854906ba 0x2f6413485dd14ca 0x344c0888025000e 0x2eb408e85fd002e) (w 0xdc090806f0066 0x1fc30486010052 0x3362049c68d002a 0x152429681770e9a)))) (q (q (q (w 0x19fc04e411382ba 0x30420384051b82 0x33ac0bb81ef0922 0x32240368c6d00de) (w 0x128c416409d9a4e 0x27418b84e30aee 0x5741c68113070a 0x1804304807f0126)) (q (w 0x48400380150d1a 0x5c6368111004a 0xcc5d6811d0bfa 0x24e0378029006e) (w 0x196c2e582670161 0x128c1918cd906de 0x1214247882d0916 0x15dc1c680bf03d2))) (w 0x2c600383170af2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53337727782236466855428567070469783581),(1,14647012050793696149510),(4,98967590600839),(6,1139547611097301070),(7,98967590600851),(8,657604719695413264),(10,2064599),(11,1425454),(12,74960485185573317100970048),(13,113811534536858),(14,8377647825138995449960361045000223),(15,9335174015815440072885),(16,130857051201611),(20,118207567446031),(27,118206762106895),(28,14362787926),(31,7600770207383070752783),(33,10671538191),(36,1121512319182250137),(37,4381495706021261461097490666356870),(38,128103306305670),(39,9076793497993940131990),(47,15168299147),(48,136351187067000),(51,12214255649),(56,1107986124788383891),(58,2765619113909524816905032669913543021955383311),(60,1112519964274278570),(61,2007261),(63,16980558029),(66,71938687037277818965770255),(67,14161666199),(73,131406069055503),(75,71939093122386155447443598),(76,13892796558),(78,104090518058149369281430597872404022102822590003407094932593565711),(84,927837191354318991),(85,127008090284239),(88,344403144324033657816370552231534481440903),(89,67),(90,4564089391981328001740232128168081),(94,12455277986255910465868427271412298209610392853743574052831367),(99,557135888315051691075982991500),(100,123709554925713),(102,9150666050926625734753),(103,7932964726946336424000),(104,2914878327861612371993),(105,9335174030106943537182),(106,557138306314228841378277933192),(109,62476170250782487533876831007606669346),(112,9076626847212588228755),(113,14765605011),(115,1035928528602734689),(116,8377244298097395011658538738245649),(118,544757696257681158551681302668),(119,189338818394676159098285591444688054088717982815748111),(126,8296213649545309759541139105619982),(130,131405264076954),(140,7933027793835337662611),(145,6715326496793754263686),(146,136901480046743),(147,963870386017198219),(148,123709487816849),(150,1581239),(151,131406069162131),(152,124257096294567),(153,7084265876919166050368),(154,76473450493239896713838736),(155,139103322185881),(156,16980222127),(157,1139534414742757527),(158,1040445325121503367),(163,16711999663),(165,927842140297240679),(167,19948530528354027813552134),(169,1008911879848075288),(173,131953677688944),(175,139103322177617),(178,299615645461932316532146823200),(183,1112507318345924655),(185,14765629597),(187,2821349195178991560180990839123297323291369487),(189,995394484165582994),(192,15033172032),(196,569514684466311547505743290383),(199,1013428126544494616),(200,720663361822548110),(220,44131105699797613446176797),(221,2089303614924388980454844436455438),(224,1008911879848984609),(226,67706930105748257946779681),(228,1040453024387555530),(229,123709890961623),(237,824258249289285766),(238,132506251927705),(239,8892366571509669814445),(240,711652313672458273),(242,123708950913169),(246,827018303150502081075037265934),(248,61056435924611024069853206),(252,247723820377620494),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(258,24846642993039092099235815724867576661325478240270),(259,92918531571846),(260,95117554827398),(261,99515601338502),(264,716157013214765191),(265,136901480063111),(266,139103321661585),(267,76473745650164371560243383),(268,127005137035310),(270,86743637538542289527496718),(273,8855364976076176875535),(274,9335174016365330169934),(275,34155991687204313848209440),(276,10847144912192706764806),(278,788223404620783751),(279,7896075758343074078859),(287,1085473624411078809),(289,1035923583082487942),(291,1035927981531652230),(292,123314603015258981840576578),(293,8892371086655310094505),(294,7084373970457988309056),(295,968361341395017863),(296,931039717331005828323848421448),(298,1085491219751624904),(300,118208171483271),(305,139104127434899),(309,163830185680906),(311,71939572589096243238903976),(315,1035927981598695563),(318,1080987069898670224),(320,139104396001455),(321,9150512907648506642489),(323,1139544860908675226),(331,123709487775768),(333,11142342363015744405542),(337,9150620984692910014584),(339,14429839519),(340,1135039062660997255),(342,1013429227600076998),(343,614080526249628212967766605856),(344,1400878),(345,1544801199621603384),(349,122105197422654854925770786),(353,1040449722094108819),(354,1121523865061089449),(355,121510599155912),(358,139104395862223),(360,1040437628540108969),(365,11141234734),(366,9150666047630171045977),(373,1080969475833340078),(374,74357239909521693131063441),(375,1080969475564880016),(376,6789194545579405934697),(384,100067639189650),(385,5010351926908345023831010790695056),(387,623997044508981743847139074215),(389,7969808679346279465096),(390,616568497062287809880083726488),(391,123708816728209),(392,1135030265761964121),(394,1121496924610199687),(395,1139534415548588247),(399,163834547757066),(402,9150296712870456139806),(403,8855446079355061403737),(405,1112489724684222615),(413,123617129618052973334986786),(417,113810125070481),(421,139104395993289),(422,6752323580377926148246),(424,139103322103955),(425,279803768576640410460558196758),(426,255041945144283810672975011862),(430,1139532212364083233),(432,1121498023584948377),(433,41210733378186127722210277296003301398),(435,1121502421899804825),(436,13893181582),(437,6775141882200729405055887107940362),(440,11806208971939372072977),(441,614092615507828886501460099206),(453,9150449851753615007760),(456,9298028302446233854097),(457,1139533865859399713),(459,9076870067984570851494),(460,64986847074673984699244608),(461,1008911880117485601),(462,139103053217825),(469,16174997687),(473,195614173281012359341489201174),(476,123708548259985),(479,1108003719323263111),(481,1085495068646383831),(482,139102651064474),(483,14228750536),(485,3579060206902842753046),(487,16980295885),(488,15101247693),(489,1135043460573347929),(490,15100747921),(491,6309079233575879180302),(495,71939646596776409353732231),(502,1049465171377447046),(505,544983387359043609),(506,337600986290238424101368404097590279389319),(508,1008923428546789520),(509,34155991682703462462791694),(511,8264852999535111446558),(517,74962256302728110751015062),(519,279803768576604373966018437152),(522,181424519471114),(523,123709421117645),(524,8855405529915917942896),(532,14564114486),(533,589327770461642793920592470030),(534,12986944724889504055321),(537,1080987069696835665),(538,8154402232967904018479),(539,114912522731674),(540,14362599563),(541,435806883542358030672054009992),(550,119311441690777),(551,74356870938581184680190095),(555,8892402623948336267424),(559,8265109706913365500000),(560,932341341542989959),(561,2398324453952106733582),(565,18777373921608059924054163248659177506),(566,554662123266328911722218397792),(569,9335137995815588126927),(571,123709286916303),(572,34156139261164601313984526),(577,4564072061425240925225399421698192),(579,9335174030111238922385),(580,7084265881866364264481),(587,12987016787981905813536),(592,1540278906014392339),(598,16980353224),(599,1121528813870252208),(600,1139532212229767201),(607,9334998362782501650465),(615,16624574865262352122691598),(619,9076766470348458893447),(639,1950120765420855328),(640,116010222043283),(641,1117015867454496920),(643,123709622509772),(652,184180076453920),(654,2398328957002448101393),(657,1117015867454570701),(658,616568497505045712391198146712),(659,5030631860934444735308793803636880),(683,1139534415279685789),(686,1121520013012082833),(688,5050929129748203969374188018786476),(689,5030646720749273539746773452537990),(692,132506251952281),(697,34154552728566677006180377),(698,15101214877),(708,37221467107853044957138850601087918112),(709,136904298930380),(712,68010010169432699044372513),(714,257522661221303457866307723295),(717,72846488535412481375682727),(718,16577749191),(719,139104395542696),(721,1085498367649914929),(722,1135043460975173737),(728,2454431560583041301546289728946210),(729,7896026202252887867535),(730,1121528812729393357),(732,9298280541963484373192),(736,13577312604387052888081),(737,12215115915),(739,8892393607402762928297),(742,15839543471),(744,74357424381469331744760014),(758,123709622419609),(763,1085494515534741673),(765,1139522869333844115),(766,11745288327),(767,1135039063399170220),(771,1139534964632969363),(785,72846525437937515333279914),(789,1013424279059439769),(793,7600878292668978028559),(797,869293696008708231),(807,120960843432138),(808,136355885252788),(809,98967590600871),(818,1020099166546597742856454406176),(823,132505379938449),(825,1139510772826964022),(826,819739804375793798),(827,12987485171139580911648),(833,14765670557),(835,12322933991431280402446),(842,11031603344631304355874),(843,14942159955973048975366),(845,19647110820264355939172366),(846,3449143),(847,100953571006960863132860430),(850,166580374143008),(851,139104395853993),(852,1008911880117420065),(853,132506655056079),(854,3481873),(855,1945599024791339022),(857,15436734619),(858,14206428078128464511811598),(859,3383583),(862,9150593972441799458873),(863,3547423),(865,1013430875927601309),(866,1085494517682487497),(868,5030631862445970836595770831593519),(870,96718234826095207838384153),(872,1695927),(874,3481903),(876,594269252609454745176567570470),(877,3383607),(879,6288141257870824840332470433357874),(880,2810167),(887,1139547610761756872),(888,1040432681274720406),(890,14942313105852063088706),(891,711649014735487006),(893,1080944184179867760),(894,15052993570294320398402),(895,702641815480746012),(896,36573585126071831024295968),(897,127005338247303),(902,3481935),(903,3514703),(905,3383639),(906,8855256894083166822423),(910,255044967790932804960025493521),(911,136903762043084),(913,1116972981198831736),(915,7859263322892843270280),(917,34156139369260889183739936),(921,299615645461855750389538013198),(922,139104597278829),(925,15168037037),(926,11745435790),(928,11745411214),(929,136905775481002),(930,1013410532143874201),(933,139104597450972),(938,98968060395688),(940,1540347081171591238),(941,3449191),(943,1035946124077547667),(944,9076834028190153687187),(945,87421711753366),(946,9335174029561080242357),(947,864778000343892001),(949,238048629882912),(950,824246703410593939),(957,2454411749009051610380375347691542),(962,14832697501),(964,14765703373),(966,1139547060267811016),(970,53801368229771473083162638),(972,136903761952921),(977,1945617168411000880),(978,1445717610041311280),(980,9076766470348458942617),(983,15938531872421481742374),(984,26297162157928485549760526),(986,1040449725315334286),(989,119311106113690),(992,15839371434),(993,255041945181199821217651351566),(1001,968374535803076641),(1006,113812876869786),(1007,34156139369260888915304480),(1009,819735405792378934),(1011,864771402066083904),(1012,14094557338),(1014,14508844000472858901004302),(1015,1013396787845799966),(1016,4169256920475211399182),(1018,1008886590141939808),(1019,184172560121888),(1021,63472184558449734371762190),(1023,23879015370781403396653070),(1024,7084261378266736893985),(1025,16510673103),(1027,138550546104488),(1028,1135030261869862945),(1029,139102315430088),(1033,139102315413658),(1034,12987052816778589241376),(1035,453139555692417297216544383126),(1036,130857051963435),(1037,44131105699797613446176793),(1038,1085468127255675049),(1043,100954604024632839628259342),(1045,1040449725516693654),(1046,123709286916241),(1056,1085491220020134100),(1071,123709890896079),(1078,1085466478256726191),(1084,100617327837352),(1090,9076626847213393600647),(1093,9076793497994342793366),(1095,8892154900677848809638),(1102,1139547060267384985),(1103,15168258223),(1104,72543851175597252340236432),(1106,123709823328401),(1107,1008911880251703329),(1108,98967590625448),(1109,911181903773496907051444265040),(1111,3383655),(1113,1135039060378001455),(1115,9150621011627119288416),(1117,2629935),(1119,871584749913088801011032358944),(1121,3547457),(1122,279798327561762288056119066655),(1123,3449209),(1124,299615645498780756036223762457),(1125,9150593986187708997784),(1127,3383599),(1128,26599578134303431016497166),(1130,14564319436),(1131,36574286124865180886564896),(1132,12986944725439260139551),(1134,2892063),(1135,279803768576604364068803043350),(1137,13960339591),(1138,16979918987),(1140,14765670607),(1143,15101305032),(1144,11142297321521979711530),(1145,3023151),(1146,11806425149669892284448),(1148,534855083486380604860457410698),(1149,4381525416582241217224683948228744),(1150,123709890822301),(1151,1008911880251637793),(1152,8781460923237484789902),(1154,11437526296992653131814),(1155,1108003719860527254),(1156,14508844018487257410519054),(1157,8855365002462174257199),(1158,121508920557632),(1159,139104396050640),(1160,1013430876665798801),(1161,123709823656095),(1162,15168299178),(1163,1139543212849643722),(1165,2398292919958622093326),(1166,16912719936),(1167,824258249557852310),(1168,15503909039),(1169,14765211723),(1170,1013428124329910414),(1171,12618117929805699014681),(1173,12618009843414642122777),(1174,3514721),(1175,100616723824797),(1176,132504104591520),(1177,123705796829338),(1178,609136020496080757305138954390),(1179,2744623),(1180,15033671776),(1181,138548264124550),(1182,139103321718943),(1183,98967926169768),(1184,13892771987),(1185,1040449725382910154),(1186,72846562295386971605172393),(1187,136901547188390),(1189,16712081591),(1190,132502896615590),(1191,8301989711202151415872),(1192,1445722008624758840),(1193,11843201539279130247199),(1194,19647073926779507122053142),(1196,195611453197918226425913270294),(1197,9187446939189165613191),(1198,3449175),(1199,2810143),(1200,26599578080260235488075790),(1201,15100805277),(1202,1108013067184693287),(1203,15168299163),(1204,15101272217),(1205,1139544862318510256),(1206,103367622153040725921095702),(1207,130853696299163),(1208,139104865886425),(1209,51512615428902368443526764086327394335),(1210,9150593984536427307062),(1212,37222603098597377640277620367771664520),(1213,113810192195723),(1214,1135013221050490926),(1219,788217906391629963),(1220,87421711753363),(1221,87971601784979),(1222,113643491678320666228826199),(1223,10671538318),(1224,1108004270018576531),(1225,16175128791),(1226,7932924192900087103622),(1227,53801368292831764477640735),(1228,96217938968715),(1230,932341340804694166),(1231,2398292928205429145614),(1232,118208238706835),(1234,3383631),(1236,34155733468823776454246414),(1238,2744607),(1239,16980394189),(1240,1008911880251736097),(1242,279794095989347741577211330592),(1243,1121528812326477993),(1244,13208413754460270542886),(1245,19647110820264355939139598),(1246,34155991763778151360233489),(1247,8855148809893817745441),(1248,626472924366146531271154008233),(1249,1107986675685073043),(1250,12987052816778924843040),(1251,3481969),(1252,16712057047),(1253,15973564589),(1255,1076461478293586070),(1257,7084382987553988771984),(1261,65289669010057027776749704),(1262,1121530462130856089),(1264,9298240007911865663622),(1265,13872496542762679066649),(1266,135797739929686),(1267,2398292928205697581070),(1269,9298167931629888307354),(1270,1116976274834137143),(1273,14765670559),(1275,1860050973440532502),(1279,124825907809688310046449686),(1281,13208332681418425950255),(1282,1884387),(1283,130857051578507),(1284,1085468127255699591),(1286,611615225895481759578772078736),(1287,616568496804033405491057180817),(1289,139104396001450),(1290,1855545173246074912),(1291,7084369466306188484638),(1292,136905774252086),(1293,932332544376094855),(1294,16712130787),(1295,16577749175),(1297,58034195383254618657267743),(1298,14430060691),(1299,9298023800496880582810),(1301,279794095952431733781381193750),(1302,130857052061901),(1304,14765670547),(1305,1080969475833340048),(1307,130853629173902),(1309,2040039),(1310,139096073543773),(1311,9113659957393749131406),(1312,134704537428114),(1313,1085497268072218825),(1314,9076834012796386721939),(1315,71939646596776409152430217),(1316,11946770591),(1318,1013416029702013078),(1320,16712057015),(1321,1693481561116835896),(1322,968374535870005312),(1323,1080959577744744497),(1325,1116998270905163831),(1326,74357424376962983069401231),(1327,74357424376962983069401222),(1329,2398292928205697630240),(1331,1108003719927357575),(1333,118208171499662),(1337,74356022203704008348475417),(1338,118761685704851),(1340,1116998273120706712),(1341,824246703410585742),(1342,15839346858),(1346,139103322128538),(1347,1720459),(1348,74357424232830200660017286),(1350,8264852999535111446559),(1354,123709555318944),(1355,9150598488137598763160),(1357,123709823721632),(1360,9187577558422571786409),(1361,1013397337668722827),(1366,16980222106),(1367,123705729687699),(1368,13960339654),(1369,12986944727638752886809),(1370,130857387712679),(1371,1121531563521802409),(1372,1108003719927636118),(1373,8154384215269987958920),(1375,14094540954),(1376,100617059295367),(1377,1013430876196315281),(1378,9076870067984033980582),(1379,824256599686324359),(1380,16926990841650492131688462),(1383,124808664072351),(1386,34155733486843123370377230),(1388,29319698144468883111936022),(1390,1135039062660997267),(1391,29319698112917294823981070),(1396,139104194674893),(1398,29319698112943136233275424),(1400,13577312604388730871887),(1401,1085494515534766247),(1402,12987052816778052313120),(1403,1049465170840576134),(1406,1107986124989735047),(1407,15168037003),(1408,869291496448458889),(1410,100617327558790),(1412,1108004270019068039),(1415,34156139369260888311283782),(1416,74357424381469331744735432),(1417,100616522227758),(1418,279803768576604378913216659487),(1419,1121496924475826326),(1421,255044967754003262176997064721),(1422,10551929453568162258970),(1423,139102315061402),(1426,1107986125526737046),(1427,76473745677191467822153941),(1429,139104865886413),(1431,824246153520504977),(1433,1080992019110232231),(1434,29319845718421472788537369),(1435,11946811546),(1436,972895730502393991),(1437,11946680459),(1440,16712081639),(1442,139104395927753),(1445,100949475365906288218857546),(1446,824254950284402785),(1447,1085495068646301872),(1448,138554573078703),(1449,623984043648969891204080984081),(1450,1139547061006074068),(1452,1504311682318065678),(1453,1108013615867830422),(1456,34154552733070276633559054),(1457,4888650045273050160963861810184224),(1458,1445681871819456526),(1464,1892535),(1465,9298240007917235052746),(1466,14094516383),(1468,614088082036005331642054951046),(1469,2015439),(1470,16443416783),(1473,58034047809302028981575737),(1474,10551929453568162258958),(1477,8781442908838840983698),(1479,14765711507),(1480,12148097178),(1481,16174915754),(1482,15973802167),(1483,16175128759),(1484,1892567),(1485,15532703509395867631641),(1486,14362468491),(1488,819754099772031030),(1489,15532703502796717482006),(1490,16175087821),(1491,931024605758134528723592339478),(1492,136355885244596),(1494,13893157006),(1495,534855084482648927517646463110),(1499,1139547061006074073),(1500,9298280541963484332243),(1502,87421443268750),(1504,1085498367919333575),(1505,13577312604388730609711),(1507,8892402627796627103889),(1508,74357719601440901564014758),(1509,8486466157489234174016),(1512,72846377850447738093035690),(1514,1040450275608019079),(1515,12215279762),(1516,100066967896210),(1518,1504313881341321230),(1519,39881383643388025501506792008601681967),(1522,1013430876934234265),(1523,1802379),(1524,2015473),(1526,9298280544712934490313),(1531,8781690624962771632329),(1532,29319698112943136232964110),(1533,1950094375933706257),(1534,106114214731921),(1537,70427603630808318149271692),(1539,869295894964723857),(1540,1040428282691272873),(1541,788217356300263559),(1545,14765670539),(1546,1950152650117210126),(1548,1135012671227527324),(1549,36574286124867380379582496),(1551,98416425255046),(1553,100067303440523),(1554,1040432681274695830),(1555,8781438389294415822982),(1556,67707852650140067815456912),(1557,139103456034984),(1558,67707557569739948162424879),(1560,1135039063399309484),(1561,968361891486474387),(1563,968361341193633816),(1568,130855440588843),(1569,279803768244540444497489870862),(1570,1134993977180282895),(1571,2271889873847502041422045460684834),(1575,116009148244110),(1577,824246153117778006),(1578,4543735167950094162212433896407070),(1579,117661301424274),(1581,103366957998188231465033759),(1582,6752224487990373728342),(1583,8523224525001234464906),(1584,8486511180284925698087),(1586,9187564047075276095689),(1587,123709554950301),(1588,130857051988138),(1589,711647911263723535),(1590,927828394320977935),(1593,846820507706706249576388157522),(1594,87421443252359),(1595,15101173914),(1596,871577493332486215196691660830),(1597,16175087789),(1598,26296202859679909463449614),(1599,12322934001327489499150),(1600,827016490278240978391219650574),(1601,1013430876934512797),(1603,1135039063466459306),(1604,7600923336362504347663),(1606,788217906391621767),(1608,96218744242310),(1609,810742502202261534),(1610,864790096045736000),(1612,1085464278964977830),(1613,9113556364152797864000),(1616,963870386419859479),(1617,1071958427885191337),(1618,139104396050608),(1621,139103388950701),(1622,1108013067185733798),(1623,1080977169931051089),(1624,1008893738108371040),(1626,9150634504838647824564),(1627,29319845682389375690997777),(1628,8855401009271242760281),(1629,927828394523099279),(1630,702645114417717281),(1631,9150449851754554531870),(1633,7932924197847889428614),(1635,9150666030035837517881),(1636,968383331963191431),(1637,510083890325488161882828259462),(1639,911198830801286066893874798640),(1640,41210936217157393979016444960349552672),(1641,39881383643377746458808254021031510048),(1642,116010692018355),(1643,1121502421430042769),(1648,1135030261868929055),(1649,8892141388778314014750),(1651,34155733468823776118824992),(1652,139104395952309),(1653,8265069173412978876431),(1654,139104395796656),(1655,1117015863091470423),(1656,1117015867252736089),(1659,1080981022584717456),(1661,6752183951195412414550),(1663,2015407),(1664,7600743172038122463310),(1668,14094123101),(1669,8855364996965891448886),(1673,7600878300365559554063),(1674,12987016787981637378080),(1677,1135020365459497041),(1679,1135033563759697991),(1683,864778000343957537),(1684,824246703410593945),(1685,71937838563618769689755786),(1686,41210936217151951820151936521968410656),(1687,9298240007917234651306),(1689,1116991675178483832),(1690,1138781),(1691,5111677285572139992328991894929439),(1692,1080969473349263407),(1694,8781668103662005731462),(1695,15973671095),(1696,8855364983772758269967),(1697,124806650757288),(1700,138554908500148),(1701,13872496542763753201720),(1705,96218408689799),(1708,1139547059932266605),(1709,1107986675684991111),(1713,124258371362986),(1714,12618036865563303231567),(1717,609131789255712079714479849502),(1720,10335526995),(1722,589329282504815960585776996486),(1724,9076766459352336089223),(1725,1071953480082866331),(1726,8486430102296889712670),(1727,12953305118),(1729,9187523507530797351073),(1730,1753227),(1732,2398328957552807952398),(1733,810742502202212376),(1735,927840490828922958),(1736,8486430115490425069607),(1738,16175194158),(1740,963870386016215063),(1743,24181431311148993462222862),(1744,9150620988537844391975),(1745,279803768724178316658479456278),(1746,12322780866295170981919),(1747,100949106358957323512569887),(1750,8855473096552094556231),(1752,1441214007527989280),(1755,8486322015906839584791),(1756,255039526407083772286255489046),(1757,108202661276645097285771311),(1759,8781668080573134094475),(1760,8855301948225745174700),(1761,8855365002463449587776),(1762,826974172819597133426425659462),(1763,12322888959833724805134),(1764,1013416029702013070),(1766,127007485706375),(1767,1121523313090437255),(1770,14765645971),(1771,87421711687819),(1772,6774933944245207009745702155051039),(1775,1013428677307007121),(1777,13577312602188029632529),(1779,16510754991),(1780,8855148809891133005857),(1782,13577312604387119996975),(1783,1139543212379472041),(1784,9150296712869919252510),(1791,132506990543024),(1792,139104395854000),(1796,14508844018487257410486286),(1799,1085497268072161425),(1802,11142189240628413808657),(1803,1441218405574565920),(1804,157784281120800),(1805,36573216069575572493426702),(1806,9298023803246062305434),(1818,3210026233041166532633),(1819,1121528812259319953),(1820,129757540114602),(1821,10551893420373096783894),(1822,86441406191725022686732313),(1824,75263602025642968384438417),(1825,34156139337725794375295008),(1826,2914878323463230324753),(1828,9076626847211648532614),(1830,1139543212379414673),(1831,747778050492341194612722188326),(1832,279803768724178326555694850080),(1835,123314123386407213708361757),(1837,1693419986250825779),(1840,8782892480194392264016174996783118),(1842,240186664156269352916145717279),(1846,113260100632654),(1848,1116998272919207993),(1849,1108004270018519175),(1850,532372252084288517796600668304),(1851,8154420235271450837128),(1852,9150512902143969075257),(1855,1080962878159519856),(1859,130857319915659),(1861,1135012669682884639),(1863,1134993977985212441),(1864,1135030262004154401),(1865,87421443268753),(1866,31132238179530654429216782),(1867,67705232969259177191153689),(1868,111611772813446),(1870,1035941177416278153),(1873,711654513232846881),(1877,8486367031562886520896),(1879,2072715),(1880,1135024764042879065),(1882,1139516268639993920),(1885,824246703410520199),(1886,135801967935574),(1888,100949475365906288218857486),(1890,7932924198398517723281),(1892,824252750724522122),(1893,1013428676904624273),(1896,11409399883),(1897,139103322177744),(1899,1139541562776739987),(1904,16926990787607296603275286),(1905,8855364983771751915550),(1907,96723215973969593341706272),(1908,1040450275608043655),(1909,118208171581593),(1911,15827815375333176762400),(1913,8855473083357954695207),(1914,1013428676904345745),(1915,195611453197918226425913270297),(1916,8855446047466539458593),(1918,39881383643391652943156538081409073288),(1919,1121528814205796521),(1920,4178651795082777512440015679045646),(1923,8560262142083443318919),(1931,74357793392920246273507478),(1932,14508844018487257410486289),(1933,87421711728785),(1935,10588822942266880737311),(1938,123705729720470),(1939,14765605023),(1943,74961887183172657987985472),(1948,1121496924475957398),(1949,7932964730244871307328),(1950,1504317179809054790),(1952,9335137963375833579550),(1956,1071950180943773742),(1957,1508731716511252494),(1958,7084369463005371957271),(1960,2015278),(1964,1139534415279677597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520818 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c403a8ee10649 0xd8c1108d131912 0x33ac689865b0cae 0x1d4562809c80eb) (w 0x48407880150922 0x5240498031004a 0xcc5d68ceb1d46 0x4742fe801700de)) (q (w 0xa401b811102ba 0xb94004407588b6 0x7bc060807519d2 0x5c63680b1070a) (w 0x1bc0198bad0bfa 0x47401280310222 0x5401b80290242 0x541c6815d00da))) (q (q (w 0x31b4058815d02ee 0xcc5d685fd002e 0x94018811100de 0xdc0148121023a) (w 0x17d43e04025802a 0x14bc03c868e8063 0x24c00a8031004a 0x24c347402586f2)) (q (w 0xa4012853509be 0x2f6413880ee80eb 0x2eb40888121000e 0x17f400b806f0066) (w 0xd740128aad0126 0x47400a80750aaa 0x547578029006e 0x28dc5c88900804b)))) (q (q (q (w 0xa630682750e7a 0xea2019c6571115 0x1a94150403796ca 0x5bc01b82bf1de6) (w 0xde32f865b070a 0x229c693812903c1 0x1e6106826e80eb 0x1e3c3b881a70f8d)) (q (w 0xe541c8409383c2 0x1c5978cca813b 0x2c608a81510016 0x24ca060cac30a0d) (w 0x22043ed80ef82ae 0x6d40e181a90f7a 0x54648e8113833a 0xdfc2a380b5100d))) (q (q (w 0x22043c189130702 0x1ef474781b70366 0x674089884902a2 0x22040948782816b) (w 0x1f6c74781ab034e 0x5460df83708227 0xc520abc41317f1 0x17645aa41718426)) (q (w 0x41c289899082ef 0x1bc0a48028820f 0x7c20bfcb85163a 0x21f42618715064e) (w 0x15244e2887c8317 0x2d6c5e441938a7a 0x13b452941a38cb6 0x1bec1f38bd5195a))))) (q (q (q (q (w 0x68c2568b8f17ce 0x182432d821b01e2 0x20c436f89050632 0x32b20d1c69d118e) (w 0xf9c11e8bd50816 0x12b45c78be719f6 0x69e32f84c31132 0x10640d4ceaf1131)) (q (w 0x104c3e987fe8367 0xf243eb86830292 0x263c25688131016 0x197c52e8ab909d6) (w 0x9644bc41b590c6 0xe3c657806d036f 0x21f46e081c317f2 0x29e4276840d0f3a))) (q (q (w 0x241c59c83bf0a12 0x104c20d83c712b6 0x218c09688450cbe 0x9444c81b30da2) (w 0x7860d48b0502b6 0x128c0f083770a6d 0x6cc44c8025036a 0x6dc52b41b58da2)) (q (w 0x1cbc6e0806d1cc2 0x143c45f840d14f2 0x3be44838b39077e 0x1554256855110fa) (w 0x211432f853d0a92 0x6de0ad8017025a 0x28ec0d3839717a9 0xccc0db81b50c12)))) (q (q (q (w 0x22640d9865f0da2 0x69e0d48b05004a 0x69c118838d0ea9 0x6a444c8b0505f6) (w 0xc44ad80bc834f 0x1474150877f04d2 0xc5c3eb8de90d4a 0x6dc25184e9131e)) (q (w 0x9c5338035005a 0x9409688450da2 0xe3c0ad80170352 0xcdc19a821b1132) (w 0x6cc32f81a70662 0x7ec0b48118806b 0x56c0d38335006a 0x1b4432f81b30352))) (q (q (w 0x13c097868e806b 0x5a45128b8f155a 0x13e44c8a870df6 0x12a405eceaf0df5) (w 0xeca027c899009e 0xf543bf411981e6 0x26fc0d281a110fa 0x279a097c7b90fae)) (q (w 0x15d443e41a7856a 0x6543eb812f0362 0xbf400d41a9833a 0x1ba470b41b382d2) (w 0x226430381a3036b 0x281441881a90682 0x2afc01988971056 0x52019ca3102d2)))))) (q (q (q (q (q (w 0xcc42281a3870a 0xbfc0038c1f05ea 0x225a019c0e50016 0x1c0471c8cff143a) (w 0x6a629e82750d12 0x1e7444b87991c81 0xe3473f8e350e02 0x2afc17a88991062)) (q (w 0x2a1443e81bd0a7a 0x226458f87b9108a 0x6a400b8cb70efe 0x1ee443e8845037a) (w 0x226458f8a85070a 0x6cc431803310e2 0x14ec29e88310826 0x39451882ff05fa))) (q (q (w 0x2c00380d7183e 0x116c59a403382d2 0x19c41b084110f3a 0x3bcc53182b504ce) (w 0x20c41f78dad048e 0x5c32c8a3b0b92 0x39a06bc26910e2 0x225c38088311aea)) (q (w 0x39fc347804701ae 0xe242ee82710bbe 0x204c003887106fa 0x21f465b877f108a) (w 0x28c429e8899150a 0x14ec2098b37002e 0x11e0b487e910c6 0x331c1be8269006d)))) (q (q (q (w 0x13c01a80250cae 0x22640038385008e 0x5a40198b37002e 0x20c45b880e6806f) (w 0x3ce40c540478e02 0x14ac02388970092 0xcc00382870ace 0xf1c254887101be)) (q (w 0x11e0b48aad094e 0xa1a027c549050d 0x13c43e80470a7a 0xdf41c482711cfe) (w 0xdc1c288450066 0x211201bc89902d2 0xe141c7804f1df2 0xcc0b4803706fa))) (q (q (w 0x375403d80379132 0xdc03d8534808f 0x2dc4448404f82d2 0x3d406883551062) (w 0xf1c20980490f3a 0x5c43883cf0a6e 0x3d2c64040d1966e 0x1bc13484131de6)) (q (w 0x29247938a3b1e72 0x21c406f8047189e 0xdc328807b0952 0x2cdc00b804f094e) (w 0xe341c48e7f02d2 0x4bc06840d79132 0x211473f80d70fae 0xe341c4807b0ca2))))) (q (q (q (q (w 0x226401b838f070a 0x12a4023886302d2 0xce019804f094e 0x14d43c484a7078d) (w 0xcfc0a840378f0a 0xe0598002808f 0x1bd2027c0b30d2d 0x2cc37e40d18166)) (q (w 0x4be05985b081af 0x53a0a8c0b31cad 0x2cc00e414f8166 0x3f605980fc803b) (w 0x11aa0c5c0b30491 0x2cc00041a98166 0x2ce0968c9a8003 0x5f61ff817d1519))) (q (q (w 0x20020d9c65717d1 0x4b412641b78912 0x7860e58316837b 0x8ba0f1c657141d) (w 0x183403c41fb825a 0x836096837280f3 0x2de2109c6590ac1 0x2bcc4a6422f825a)) (q (w 0x32fc62a87d88473 0x724502805e847b 0x2c62b841f0a6e 0x34f202fc16b083e) (w 0x17c100805f1baa 0x27442440e381c6 0x6c474887830f42 0x22043ed81af0356)))) (q (q (q (w 0x1e842868a948483 0x9060ce82410226 0x1392122c09d1d21 0x12cc73b865b1d3a) (w 0x18ac1e38ddf05da 0x11341228ecb0af2 0x2202122c241033a 0x212474581b10192)) (q (w 0x1e8422687db048a 0x320a064c2410226 0x212444082458a96 0x6840d681af0f7a) (w 0x1e8422680c90f06 0x3263ed82410226 0x6b43de82451091 0x156464141138342))) (q (q (w 0x6840d687bd1092 0x17b43ed83d50f06 0x1f6c08987828483 0x9041e383b90bda) (w 0x44c05a87a08227 0x90603b8bf88227 0x1c72122c1d10331 0x3dc124c8751d62)) (q (w 0x25f2126c8750f42 0xd9c1bf82b50f86 0x2694392857107a6 0x20d42b388751b8e) (w 0x7ec49d4265825a 0x64412280170212 0x934132806f00ee 0x7ee44a812d106a))))))) (q (q (q (q (q (q (w 0x65c64681631275 0x1bc03b8191002e 0x24ec0b189868323 0x5a122c98b191a) (w 0x21240c882450376 0x2254126887503f6 0x6ee03b81ba8323 0x6462c784670321)) (q (w 0x10fc49d8c9100c9 0x59c7938c0b13d6 0x159c2228413177a 0x6ec00b81c7079a) (w 0x9340c881d11092 0x27ca032c87508ce 0x15bc29e898f0eb2 0x1c2c4d2895d0e4a))) (q (q (w 0x21d41e6846700ca 0x15bc2808d0880cb 0x371c49d89a50e4a 0x1bc0c680950136) (w 0x21240dd801700ca 0x21d4233819103a2 0x40458d4065849a 0x19643a80650fb6)) (q (w 0x23643068a5107a5 0x26945fd8725002e 0x1f6c6228dc70e22 0x21d423380af0ace) (w 0x19441a812d1092 0x356c4e181fe812b 0x10e432c835b162e 0x15c43d083d3131e)))) (q (q (q (w 0x21d44d28725085a 0x10c6e340af8ace 0x20d443a8467015e 0x3c4021c09500ca) (w 0x9240858042815f 0x19441a8095015e 0x196068873e8087 0x2562bc885f0af9)) (q (w 0x22057c341174d 0x282440e888f123e 0xa24004418d846e 0xac0c68a331946) (w 0x9d4155808b025a 0x14d20c8c60d046e 0x2d44450854906ee 0x356c1968a050cbe))) (q (q (w 0x9d40c68191184a 0x1c015808b013e 0x1524674408b846e 0x8dc0458740813f) (w 0x13246b8856c8117 0x1b9c3768713125a 0x21941a28792831b 0x6ee20e80e28323)) (q (w 0x6c442441c791c6 0x11943fd41b18fb6 0xf3427a896083a3 0x2ac28188d483f7) (w 0x8de08b82c283ff 0x2e82122c9510751 0xec185424999d2 0xa5c3cb424d8222))))) (q (q (q (q (w 0x9be619846c84cb 0x15e213ac5091d95 0x25c05540c18182 0xf6c1e340978f6a) (w 0x35628680d484f7 0x224354811d0ec5 0x144c73942878346 0x3bac354428b8cae)) (q (w 0x8c04481a301aa 0x3560ce811d032a 0x354185850d050d 0x664011811d033a) (w 0x15e206ac11d033a 0x67400a839d03c2 0x35404481a30382 0x35608e819d0332))) (q (q (w 0x51420886571969 0x2ce41df83dd049a 0x4443c2803b0a22 0x67445389b111fe) (w 0x15f20ccc0d50346 0x6660ce81990396 0x72e0cc819d0af5 0x68c06a81731361)) (q (w 0x72c4538199089a 0x276a0b9c1a301aa 0x1a41e3800907ba 0x197c1b6406980d6) (w 0x32c1458e7304b6 0x51407580690186 0xec0b9824d027e 0x229c4d888ff0222)))) (q (q (q (w 0x3540d1819d0396 0x349c094809280d3 0x143447e857880d7 0x67404988ff0ece) (w 0x1a420480d50346 0x229c0948d2680d3 0x3540d180690076 0x3540d1806a80d3)) (q (w 0x30c2868c668187 0x5ec2bc40eb833a 0x1434185813f01d6 0x1c0ce80c30222) (w 0xe3c064406980d2 0x1a445381111362 0x2202034c1a301aa 0xf543b340c38362))) (q (q (w 0x82c1b640c99a4e 0x12940a080451d8a 0x20b45d784b70e4e 0x1a40d1847f0916) (w 0x434286819d03c6 0x1160ce850d0afa 0x5a06ace8b0fb5 0xe3c06140eb85b2)) (q (w 0x4fe0d181119362 0x68c09f812b00d5 0x63c10a801480d7 0x1ae0d1813f00d6) (w 0x1ac3b3838f1091 0x8543b3406b8346 0x4fc0d18075071e 0x2f62035c01500d6)))))) (q (q (q (q (q (w 0x6740ca811f1342 0x58c0cb805b00d6 0x362a03ac06b033a 0x81c10481bf124a) (w 0xa9c00880a70416 0x67403589a10fce 0x1aa008c0690346 0x4a42c84045808a)) (q (w 0x1ac4d087e7008a 0x4403481a3033a 0x206c61b401180ea 0x25ec3f38f250686) (w 0x67403589a10022 0x6e203ac0690346 0x1d42c886ff008a 0x68c008897b0fce))) (q (q (w 0x67403589a100d2 0x117c0db81948023 0x6741cd86a9021a 0x4403580690346) (w 0x9bc0e18398808b 0x11477581530382 0x6740d1806b0022 0x19fc130830c8023)) (q (w 0x97c2d44045809a 0x1c1420a404d84a6 0x45c27340038006 0x13040a140698952) (w 0x1d6167801680d7 0x5a094c26d002d 0x38ec00b412b8e7a 0x306c4fb8724827f)))) (q (q (q (w 0x6441e41419566 0x51622d8b628033 0x5a0b1c17f002d 0x5fc09f40298052) (w 0x257405784c8827f 0x5a057c8c70d3a 0xb2c03c414b8296 0x26dc00b4079825a)) (q (w 0x5ee44f801682e7 0x6d20c7c2b51235 0x38640bf4199815e 0x6c601986fa82ff) (w 0xaba0dac2cf03bd 0x6e643088650b5e 0x7220dfcf1f1709 0x2ac2398b45058e))) (q (q (w 0xb2423786648393 0x77e0378ade8397 0x78e05583e10559 0x2ac04b84ed03bd) (w 0x12d440940978c1e 0x2cac67683c712d6 0x9362568ce883bf 0x1bb4000892d1029)) (q (w 0x94e70b800188ca 0x96e16684ad038d 0x25a136c101015d 0x14443ee845b0292) (w 0x107405583e11286 0x9563628254812f 0x9be477885f17ed 0xa1e1ec847b08a1))))) (q (q (q (q (w 0xa2e2c1858515e1 0x1ff2147c611002d 0x1e72149c1f50536 0x5c15f8a57042a) (w 0x10e0218782852f 0x6ea0a1c5ed0285 0x48407341bb8a96 0xabe7228782855b)) (q (w 0x385c161cd0b1029 0x1c6c38988c30e4a 0x1df2163c4f318e6 0xb2643d879b042a) (w 0x205429e845b038d 0xa0e3c60b138a 0x371c225842500a6 0x60c0a481f08007))) (q (q (w 0xb2e32483c680a7 0x61a167c65919fd 0x269439786bf03da 0x1e643c941ed8e4a) (w 0xb665b9853685ab 0xb7e25185051621 0xb9e2f784871c01 0x7a42bc8ecb11dd)) (q (w 0x3694256892285db 0x9ea17ac3c907b6 0x196c27384e90946 0x13cc46e805284f7) (w 0x15a2029c41d038e 0x340443242f983ce 0x1ae431c8b9a85ff 0x4045c288d11592)))) (q (q (q (w 0x113413d4305868a 0x23545dc88e88617 0x1aac36285b50b72 0x6843de4315883a) (w 0x15ec54d8494862f 0xc8e08080528643 0x96c2f78bc11561 0xa2c6e2425b859a)) (q (w 0x13bc2328497079a 0x281c6df428b89e2 0x3dc4ff89e2859b 0x5a0c8c7930322) (w 0x105c46a43259ac6 0x158a04ac09503c6 0x8ac00b43278402 0x91e14a82468457))) (q (q (w 0x5a194c60d002d 0x26c00b423b8476 0x29e14a80a68137 0x5a051c2950145) (w 0xb5c00b42ab8556 0xba614a82e885af 0x5a139c273002d 0xa9400b408f811e)) (q (w 0x2b614a80ac854b 0x5a050c0a1002d 0x184c00b42d385a6 0xbbe14a82ee865f) (w 0x90a198c2951155 0xa544e94243852a 0xcd614a87608667 0x5a1a1cc27002d)))))))) (q (q (q (q (q (q (q (w 0x18ec00b435f9846 0xd9e604801686c7 0x5a116c22d002d 0x328c00b436d9716) (w 0xdce64c801686df 0x5a1bbc99d002d 0xa5405443919a56 0xe566bd80168153)) (q (w 0x5a1cbc461002d 0xa5454443999aa6 0xe8e14a875e873b 0x29121d7c81d002d) (w 0xa540ed43b1852a 0xece57f801683b7 0x5a1dac999002d 0x2f4400b43b79bce))) (q (q (w 0xf76480801687b3 0x5a1f1cb37002d 0x24c400b43eb8e76 0x56e0ad801687df) (w 0x5a1f8c5cd002d 0xa0400b43ff9956 0xbae14a82ea8503 0x5a200c5f7002d)) (q (w 0x4e400b413d827a 0x100e56080168273 0x5a202c96f002d 0x21b400b4409911e) (w 0x8e611c80168817 0x5a09ac2950269 0x289c00b440d96a2 0x10562fe80168823)))) (q (q (q (w 0x5a20bc623002d 0x1c0c00b44199242 0xa8e1518016883f 0x120a030c061002d) (w 0x253400b4421852a 0x10b62cd8016884b 0x5a217c29511f1 0x6d400b4431969a)) (q (w 0x9de13b8016836b 0x5a153c2a7002d 0xa5405841318262 0x51e0a380168163) (w 0x5a168c2d1002d 0x1e400b408b8116 0x5fe0bf801680f3 0x5a14ac295052d))) (q (q (w 0x19843474017859e 0xb3e3308f50852f 0x19f221ec66117d1 0x65a165c5bf0596) (w 0x440ce81950b66 0x1106300825a887f 0x51627981451029 0x6742ab835d0af1)) (q (w 0x249c27c82b288a3 0x23d446187ae8567 0xf3415944538b5e 0x11564e08c948567) (w 0x162c049830f1a4d 0x38a187c4510a3e 0xaa620e82a916e6 0xf1a228c49d0a65))))) (q (q (q (q (w 0x195c38f8bed05be 0x104c79e8c6485bf 0x2e942f789170dde 0x73407744598c02) (w 0x73609b8f5881df 0x4dc10a84b117c9 0x118607b80ae88bf 0x315a0e6c1cd08bd)) (q (w 0x33a464a445f883a 0x952233c38d0d4e 0x78c1e8841d11aa 0x49e0e7812684ab) (w 0x19fa235c6e10635 0xb2e32a87990596 0x13a20b0c16106ed 0x15743c143778792))) (q (q (w 0x6743ed80d5035a 0x11b628980aa835b 0x32f4293855f0d85 0x115a237c011033a) (w 0x115e6ca848f01d6 0xd0a238c1dd0ecd 0xcbc02f839102c2 0x116c19840a18142)) (q (w 0x21ec678858882c3 0x375c3d9432f90fa 0x28a198c1c10fea 0x38c2568369050e) (w 0x28e305805f083a 0x38e14f89650891 0x2ef2143ce610d5d 0xca44e44369814e)))) (q (q (q (w 0x11ce1fd87688723 0x75c77a88ef0af1 0x146c477891088eb 0x11ca23ac4750a2a) (w 0x11ba239c7cb18da 0x8cc32941cd839a 0x38402c8e488467 0x19641ad8d2914f6)) (q (w 0x6f40e1833080b3 0x54c1cd816d165e 0x1660ce8ebb00b2 0xaea070c0e70fe9) (w 0x375c74b40d181a2 0x6740e081531d76 0x14ec19a8c5682db 0x10e0218894837b))) (q (q (w 0x54435f802501f9 0x1cac27e87511796 0x1f943ef8af1161e 0x1eac7558839107e) (w 0x211c41e88211362 0x10741c288450f8e 0xc942f5838f0826 0xac450283f1081a)) (q (w 0x13b405980e882a3 0xfec4de87471796 0x1dc403782b50c3e 0xaac41c8dc311fe) (w 0x10c41cb839905b6 0x20f442185af019a 0x4b40ad87c7108e 0x2ce158832902a2)))))) (q (q (q (q (q (w 0x186432386450351 0x231c4e38d4b199e 0xe942d786e90dd6 0x21943f5885d10b6) (w 0xfc42f58e7910c6 0x9463f40e9940a 0x1d1c1e689a50072 0x5462d78af1161e)) (q (w 0xe415a80250d35 0x2f640bf8149072a 0x20c401987d7198e 0x6a61d082b10652) (w 0x111c6a586450315 0x1adc4d288c701fa 0xe437386e9004a 0x1ecc35e817f074a))) (q (q (w 0x20a43e788770fe6 0x3f61d089b102a2 0x1d4443986bf02c5 0xad40e8861d004a) (w 0x21fc1ca853108ca 0x3f441982a30fb2 0x10740d4832901d2 0xfc42f583250826)) (q (w 0x2814206838f1362 0x3a605983a10562 0x218443d82530f6d 0x3a441788931106) (w 0xe3c20e89b10352 0xac4502840d064a 0x56a059c0b30742 0x119423c40e98296)))) (q (q (q (w 0xad4074887b10c2 0xaac209841d00de 0x4c419285eb05b6 0xac41948a0507e2) (w 0x5ea059c0b302b6 0x2d2a074c41d140a 0x20f44218163135a 0x20e441088450f8e)) (q (w 0x20940b187ca81fb 0x2f5c072826282a3 0xfc11683dc82c7 0x1114225843300de) (w 0x60a0bfc2b10652 0x5fc1e68d7d1b6e 0x1b9c35b89a502a2 0x5240b482b5074e))) (q (q (w 0x58c1be8389080a 0x26c41c8803901fa 0xffc1c78413070a 0xfc420683b3064a) (w 0x2cc1588329140a 0x2ce059801701d2 0x251a07ec41308a1 0x251a0a8c3590456)) (q (w 0x316c432417f860e 0x25d427987d91126 0x19820c1c03918e6 0x28141408f51002a) (w 0x5e40ba80ca8317 0x10420bccbc7073e 0x19bc05d854f07de 0x28c41b9825702f2))))) (q (q (q (q (w 0x32ec072840b001e 0x36540148bd91722 0x62e0c580b282f3 0xe9c4108b1d0f8d) (w 0x32520d4c8c30d7e 0xf640bc422b8712 0x5741c780eb07c6 0x3a41f789b111fe)) (q (w 0x67405981b50562 0xac40bc83e2845b 0x2204021886684a7 0x94c1ca80eb0087) (w 0x1d0c1168281082e 0x27240da82b101d2 0x2cc6ca868f143a 0x2814098418b8316))) (q (q (w 0x4c615883e30812 0x82c20a8b130659 0x21e42cf839f0612 0x5ac0b4839500ea) (w 0xac41d7892f0262 0x2cc098c12d1b2a 0x38439140b38316 0x62e1458d1481c3)) (q (w 0x8b61c28a050819 0xa94454834f128d 0x3a094c1510252 0xa9c1674151871a) (w 0x32c212bc0b304a7 0x52c43d41b7836e 0x284098815b019a 0x28612b80b30806)))) (q (q (q (w 0x5ca066c16d0735 0x5d42b28d2f07f2 0x14d43aa81950d12 0x33541f583f101ba) (w 0x28145168bd9011e 0xac401483e31722 0x59c05082a70652 0x263a047c0e90166)) (q (w 0x4a613981291d92 0x292409283b51609 0x66a094c4030252 0x4a4047414b9d92) (w 0x2512047c0b30142 0x2a142a28c3105a6 0x12a45c7800f014a 0xa463483f107d6))) (q (q (w 0xac45ec8b910652 0x281404782cf06be 0x5dc29b40a181d2 0xac45ec40b38a92) (w 0x2d3a050c0a1000e 0x2e44007412987b2 0x3a6401584e482b7 0x125417983fd0256)) (q (w 0x7842bb8579017e 0xa041c28f510cc2 0x31a419280e9011e 0x28141f8828d0652) (w 0x19841e185768257 0x10341db84170c4a 0xe5429785310256 0x23c194832507e2))))))) (q (q (q (q (q (q (w 0xac40508169140a 0x4ae519839e8143 0x5b60c28b1d0c65 0x15dc2bd85ed03d5) (w 0xc941f8852f0c4a 0x3ac16b8b9302ba 0x5ce19482b1072a 0x9e011802705b5)) (q (w 0x67422b84710125 0x105c09481788127 0xf8c1f8838505ae 0x23c158822d00f2) (w 0x5cc1164079940a 0x1e603c8a05011e 0xf8c1f881630819 0x105c0bc4129940a))) (q (q (w 0xac41f183f11426 0x4a407481b5140a 0xbcc1b786808253 0x1a1405f8495080e) (w 0x162c14685770af2 0xfc4206836d0a5e 0xca4158832518d2 0x28404780e902d2)) (q (w 0x5cc0948a0500f2 0x1e6502808f0252 0x293460c40a184a6 0x3bc04d8163183e) (w 0x9dc1f5802907c6 0x23c7a88a1d0e86 0x59c15880a100f2 0x3a1c582407980f2)))) (q (q (q (w 0x22c194802907c6 0x1a6a04dc079011e 0x5c69982151706 0x278405282b51446) (w 0x82c10387e70686 0xe5437b80850412 0x4b40ae816902d6 0x1e4047808b0652)) (q (w 0x26c0a480e90562 0x2d5200bc0790262 0x1e62a48a85094e 0x5fa045c9630191) (w 0x197c6bc408f8cb2 0x5c0b3809a8143 0x349c4528766802f 0x225a04dc38f06ba))) (q (q (w 0x2fe41888451c2e 0x14d2074c9731051 0x6c65d412991de 0x5c0a8836705a6) (w 0xac45ec8b910052 0x2e4400d413187c6 0xa2455a82aa82a3 0x2e44147800f02c7)) (q (w 0xac4098840d17b2 0xb4c1b34131802e 0x1c0a880a50262 0x5c014835f17b2) (w 0x1d52014c2b107c6 0xe92052c38d1722 0x2941be413192a6 0x10942f9842c814b))))) (q (q (q (q (w 0xf8c5c887550816 0xac400b80290802 0x5461a081be8053 0x5ea064c0c91361) (w 0x10740b4816b0402 0xac400b813d0052 0xe470d87e6827b 0xc9c4f0865b070a)) (q (w 0x1c8c04287e30dee 0x5ac0b48017051e 0x386c41e40858052 0x10cc40a88290f9e) (w 0x2d54260814282e7 0xc842ea81eb0d16 0x5cc2a488a10a66 0x196c01c81a90e5e))) (q (q (w 0xdbc12f804d0b4e 0xe141c6813905e6 0xad40b4815d0292 0x105420f8029072a) (w 0xbc030806f004e 0xa3c158823b1e92 0x9e09e8085002e 0xa24095837f06c5)) (q (w 0xe54042841f004e 0xa400b828f02ba 0x350a013c13d0562 0x284a026c38106fe) (w 0xe9c42440619856 0x1f6c0b686b70dce 0x1d403084190072 0xe5415a82d701d6)))) (q (q (q (w 0x10040148149051e 0x4f400b82b1004e 0xb44026840c804f 0x322026c017070a) (w 0xa4026806182ba 0x23fa026c0270562 0x5641b640758126 0x24c03a89b101d6)) (q (w 0x9c0ce804d07de 0xac40148017051e 0x9c1478b94804f 0x9e00b8147002e) (w 0xe3414781630819 0x5c01382b10432 0x5c11c82188053 0xaa200bc029004e))) (q (q (w 0x34da013c385140a 0x21d444c818109e6 0x104c1d080151136 0x28146bf8e9105b2) (w 0x9d447780c08053 0xa40f4868f0cc2 0xa60138385002e 0x20d444a8b530f05)) (q (w 0x13600a88751132 0x9c02683830051 0x10ea013c017070a 0x2aea014c1e91602) (w 0x27ac29b85031ce6 0x141c62b407598ae 0xf403a82ed18ee 0x9e434681fd0706)))))) (q (q (q (q (q (w 0x1345fe82e10bba 0x22a400b83850c16 0x1b2201ec02704e2 0xe46788ca103e2) (w 0x2b4014817d144a 0x2ff401e80070706 0x1774454804d05c2 0x5c13c82710c16)) (q (w 0xaa2013c027070a 0xe1450280298c16 0x219c7588b14807b 0xb6444084131132) (w 0x6745fe8a051392 0x1d666b81e91afe 0x14dc6a480150a49 0x1d434685dd0a76))) (q (q (w 0x1345fe8cd703d2 0x9c44548365007a 0x9e0138385002e 0x219c2d283450565) (w 0x22643d08835112a 0x297c01c8bfd1136 0x2f64003837d01ba 0x2814643868d0c16)) (q (w 0xb041fd403d870a 0x1e0c43385a51a3e 0xe401e8c6d1132 0x1c66a80dd14be) (w 0xdf4346860b0eaa 0x5c643838117b2 0xf60138385140a 0x19ec55b85c90f75)))) (q (q (q (w 0xd94026ca3100f6 0xdf4346875519aa 0x2814643838117b2 0x9e013803d070a) (w 0x279a01ec09b1361 0x5bc0128075857e 0xefc0fe407b8cc2 0xb1c432408598ae)) (q (w 0x2e1409f8ceb1912 0x60c07440938202 0x26e01c869d12ba 0x1ae46d880931041) (w 0xe411e809b0dd2 0x334c7288d2c8127 0x28940428e710032 0x127429e84ad0126))) (q (q (w 0x2dec2ee853b0a6e 0xf403d82790d1e 0x24e00b8269071e 0x1ec204dc0750031) (w 0x265c04088211796 0x26a056c039047a 0x2b40128a25010a 0x14dc0dc853d095a)) (q (w 0x24c2ee863f0c6e 0x1ec13c868f16f6 0x9a41ba838f007a 0x177429b4085802e) (w 0x1ec04285490d1e 0x9a41c7803d002e 0xe401282a080f7 0x331c3738131119e))))) (q (q (q (q (w 0x20c477980bf108a 0xe3c01e807b0fae 0xf60138269002e 0x2f2c3e387b11041) (w 0x1e3a03dc0391912 0x1652042c83d042a 0x21242d288670682 0x226441a87db112a)) (q (w 0x24e00a889b10ea 0xa6c14e88f10311 0xa4049409b857e 0x9c00b8093940a) (w 0xddc4dc403d807a 0xe43ad816f089a 0x3cc08086d30f1e 0x88435a8e4f01e2))) (q (q (w 0x210c42388211912 0x2852056c0170f8e 0x281448a809b119e 0x30668989e68137) (w 0xafc50289150136 0x9c48a8031015a 0x26e502803d002e 0xa8446786e7017d)) (q (w 0x245404d8ef31a82 0x281401e8017004e 0xf2423287328137 0x5bc22684e9107a) (w 0x1e3c01c80f1042a 0x88477b859512b2 0x2b62d780171042 0x74405fccd506f9)))) (q (q (q (w 0x2b47388215107a 0x20e411085af0db2 0x210c42388211912 0x9c48a80310f8e) (w 0x3a6502803d002e 0x1b3c164831f0b81 0x271c441804f0002 0x87c07c8051029e)) (q (w 0x1a6c3758d910442 0xd0447a8b611376 0x5c15f846303ee 0x46d0899e8003) (w 0x5c15f8a05122a 0x3ae10a885a8003 0x15cc14187931cca 0x9414c80810072))) (q (q (w 0x9c48a800118da 0xafc04d8a05007a 0x20a2000c01701d2 0x187c22d8d0b1da6) (w 0x20cc3b585af0ea2 0x2454000882f0852 0x3a415f8a05007a 0x8842294001802e)) (q (w 0x1f543e287d9142e 0x5c01380e90002 0x40198bd88003 0x2fc25f4001807a) (w 0x24c01e80270002 0x1e3a000c027002e 0x1ad425680f30092 0x26420e806f0a6e))))))))) (q (q (q (q (q (q (q (q (w 0x270201ec0170fd2 0x1e3c04dc03906c2 0x322435a80f30202 0x9a41388c95007a) (w 0x8843e38aad0002 0x5c01388211086 0xe340248c94807b 0x195c1e284e7078e)) (q (w 0x4043c780390f32 0x208455680f101e6 0x1ec1c68454817f 0xcdc34e831d0c7e) (w 0x2fc71d89590d72 0x88401e89151072 0x5c3e388431042 0x2ab40008027140a))) (q (q (w 0xafc1108a62807b 0x1243cd40bf802e 0x1bc29b8463095a 0x1263f48099083a) (w 0x124430808113cd 0x9a413888a9017e 0x5c01e82bf0002 0x3a64cf80168093)) (q (w 0x3a404082d50449 0x5c15f8aad0ae6 0x27940838bd881d3 0x246a07cc6630072) (w 0x118c3cd80f90202 0x3a46c882210102 0x9c5028049122a 0x5c01e82bf0002)))) (q (q (q (w 0x26403787948093 0x9a406080170036 0x12400b803d057e 0x1d603a80168037) (w 0x1c1c1e4836b0891 0x3c4028801d09d2 0x23d44dd869b0dce 0x270419b801d857e)) (q (w 0x1f8400b80391432 0x371c0af88288183 0x1d405280c11d82 0x2094689876b0e22) (w 0x20bc214801b122a 0x2ab40008a050092 0x6e00b803d057e 0xf415f826914c5))) (q (q (w 0x6c3e287d50442 0x1fc400b4049802e 0x18f44578a0280eb 0x88447a89b50dce) (w 0x9fc34a831e8183 0xf543e78e4301d3 0xce419e833f0f0e 0xe46be80bf0182)) (q (w 0x1d40128c6d00fa 0x88402489150f96 0x1efc3e887d50f8a 0x5c502803d0036) (w 0x10dc32b89068037 0x1074471808718ae 0x40404d403d8fd2 0x350408c86b50f3a))))) (q (q (q (q (w 0x7f473f803d10c6 0x4134827904e2 0x211477988310fae 0x5c0198aad004e) (w 0x6c0198bd90036 0x219c0808db88037 0x20d445987db112a 0x281400a88750052)) (q (w 0x6e01380170036 0xc3c014c38f1361 0x21240d680c2807b 0x400d803d0093) (w 0x38dc3c14001804e 0x209a00dc80710ce 0x1aec134870d122a 0x4041108b850d6a))) (q (q (w 0x204039801a804f 0x1714317845b004e 0x21d4403866105c6 0x31ec1c28be9002a) (w 0x5ba03ac601140a 0x77c1348661034e 0x281400b8a1317d2 0x54444d409b8c02)) (q (w 0x26c00a88751092 0x2fc012843c817f 0x116c15a8d9e817f 0x22a477f841319da) (w 0x3448b86ef04d2 0x31ec00b8a130bde 0x168c3f640f98c02 0x201c08080270b8a)))) (q (q (q (w 0x2e9407c801510ea 0x5c110860118f6 0x1cc006801a820f 0x1d405f81070102) (w 0x31ec5d280170442 0x3e404d400d940a 0xe1412d8d130037 0x28145d28017106a)) (q (w 0x6a039c0010c02 0xe1412d88610102 0x2e9400b800d112a 0x1982006c601140a) (w 0x34c5f4809b004a 0x1cc00687db070a 0x36502800118f6 0x2d4403823f0f41))) (q (q (w 0x1e8200dc19d070a 0x2d406180d503ba 0x1cc01e843c80e7 0x31ec00680110036) (w 0x2e42000ca050002 0x3c478b400d84d2 0x1c7c19b86790636 0x6e325820f003e)) (q (w 0x1f6a00fc3891129 0x3435a40758712 0x5443a8101002e 0x20404c8866801b) (w 0xe2400b800d00de 0x5c000801f0442 0x20d2006c00100ea 0x36000800d0712)))))) (q (q (q (q (q (w 0x34000837f00e5 0xe4c2af835c803f 0x34000801f19d2 0xdfc0248092803f) (w 0x5c00f800d0002 0x9a000c0010712 0x2ac45d6845b00de 0x18fc26683c91a3e)) (q (w 0x1ae434e895d063a 0x20d40808221163a 0x5443a88950fb6 0x40a48a05002e) (w 0x7e1bc8a12801b 0x5c4488db11085 0x36b2013c6b70dce 0x18fc03d84cd057e))) (q (q (w 0x9c11084cf053e 0x7c1c286b3002e 0x25740808a05001a 0x2c7435d86d50d72) (w 0x12600081490072 0x1ce6a08db11911 0x2c7435b86e70092 0x1acc0a480170072)) (q (w 0x4006801f070a 0xf246d24049940a 0x195c38f822509c6 0x11342724075802e) (w 0x464770879d01e2 0x1ee00b8845198e 0x2b4049c4d714b5 0xafc0b788470fce)))) (q (q (q (w 0x242c6d283c900f6 0x17a4209853100ea 0xa7c1508d3904d2 0x1b5438680270442) (w 0x12401281850d76 0x5a40a4801715d2 0x7c1c286b302d6 0x9e5028001001a)) (q (w 0x210c4cb83890601 0x5a400b889110c2 0x3400f83850d66 0x242a024ca050002) (w 0x88414f84cf1b76 0xe1435980170092 0x404502800d003e 0x1aec36a86b90eb6))) (q (q (w 0x1cc0008149163a 0x5c58e86b70dce 0x7c1c286b30292 0x1ce5028001001a) (w 0xec1df8e731df9 0x4643ce8295089a 0x34e415a88450df6 0x179a03ac0171216)) (q (w 0x242988aa10d0a 0x2c9c00d8b09078e 0x26bc346801f0e3e 0x24a00dc38d140a) (w 0x211c4dc80ad0792 0x1d415f87e70036 0x242c134838d00da 0x88414f82a11a72))))) (q (q (q (q (w 0x1a743ad86d50092 0x940c286b90d76 0x1a344d780730072 0x1acc1c2801f004e) (w 0x5c0ae816902d6 0x340008149140a 0x9e1c2800c8037 0x17ac47888f30c39)) (q (w 0x238c2f0826908b6 0x126305841d122a 0x5c3e382bf1d29 0x36c407487a480e7) (w 0x62a03ac2bf0536 0x233c387892d0e8e 0x1f3c77180750dae 0xcfc19c8787042a))) (q (q (w 0xe46be80c1067a 0x1cc0128c6d00fa 0x1f5c15f80490f96 0x5a40b5801f0dee) (w 0x1f5411080270f8e 0x5c00d87bf0fa2 0x6e0068001140a 0x1e52013ca05003d)) (q (w 0x5c41883890602 0x1244b38d128093 0x9c0b483851042 0x5c006801b0f8a) (w 0x1f92006c001140a 0x2d6200dc1f70526 0x86c4878cad08b6 0x3c45d1831b0b5a)))) (q (q (q (w 0x202a013c65b04f6 0x15dc25a845b17ba 0x1524420834b0e96 0x9c3e681450f9e) (w 0x17bc3e58b2b12e2 0x269436d86e901a6 0x385c376892d0dce 0xe143e3838d1e82)) (q (w 0x7946f840278c12 0x1f3c23e813516c6 0x5c0e487cd028a 0x17bc30483850f8e) (w 0x324c6718dee8093 0x31ac70784ad19d2 0x24b402487cb004e 0x3d0465f8e170dda))) (q (q (w 0x5c1c685ef01a6 0x9e00683850f8e 0x126276850718f1 0x12b44098c131ad5) (w 0x16b465683db09ba 0x12413d80f11746 0x1bb449686e90cb6 0x5c1c287c711ea)) (q (w 0x13b42f68c788093 0x1d6771881480e7 0x1da467b8d590b81 0x1f5c03982150aee) (w 0xfcc51540738f96 0x1cc03dc7871942 0x1f3403a87cf0a92 0xa7413480310092))))))) (q (q (q (q (q (q (w 0x86c46789c7125a 0x2d8437386eb0dda 0xafc65f87d911ea 0xe143e380270fae) (w 0x1263e58017001a 0x16b446789a501c5 0xafc47a82270dce 0x3451d804880e7)) (q (w 0xa746208dec8093 0x1b9c37588cf138e 0xf3c165407d857e 0x1e1c19b8cbf08da) (w 0x1da403e86cd06e2 0x238c5d6845b011a 0x12420e80a307ca 0x18241c287c7002e))) (q (q (w 0x12601387d7001a 0x1d43e7821500f5 0x1f6447a86ed125a 0x1f3463687c7197e) (w 0x9c3eb8385004a 0x3451d8049002e 0x1d66e680a2804f 0x5c024806f004e)) (q (w 0x25c413d4027801a 0xe2469940499656 0xe9c15a807b9bde 0x61c35b86e71c2e) (w 0x24e1c6804901e2 0x1b9c70b818f00f5 0xe40808b850d6e 0x29f203dc38d0126)))) (q (q (q (w 0x8aa049c42304f2 0x12b2056c3851bde 0x111c22d84671486 0xa7413485e50826) (w 0x1b5438680ad056a 0x264c01c8b850d76 0xe1400b807b1072 0xe34013800d0c12)) (q (w 0x39346c7407b8bde 0x1ec0408c6d0712 0xe34013800d002e 0xc2a03dc00d1476) (w 0xde401840ad955a 0x2fe3ce830b155a 0x994060c0310615 0x1cc462846504d2))) (q (q (w 0x5c07880f3017e 0xfdc62340738cb6 0xbdc4638ba30cd6 0x2b2435c82bf0c6e) (w 0x1cc0c381f91376 0x302039c0170b1e 0x26ec134879f01e2 0x225c15f88c508c6)) (q (w 0x265a039c01700e6 0x2fe556803106f6 0xc2c060c0f11235 0x331c4f682bf017e) (w 0x1ce00b838500e6 0x1e4c0a480f10159 0xa0c231869b1e02 0xe1400b80731216))))) (q (q (q (q (w 0x1ce006802700f6 0x19ac33484f7188d 0x23d431b82f7112e 0x231c0808c7d1376) (w 0x2e1435b86e70d72 0x34c6d88cc681a7 0x7e435b86e701ab 0x1cc01c8101170a)) (q (w 0x9c00683850b1e 0x19da039c01700f6 0x1adc774883d0e4a 0xf040c283270f1a) (w 0x5240b4816b0776 0x3cc3c780ad0616 0x18241c2884501e2 0x185c6ec40ad8cb6))) (q (q (w 0x25645d1821b0b5a 0x13ec21380d681d3 0x368c46f8c4315ea 0x296c19d8215107a) (w 0x5c69c82b901d2 0x211c422883f0fca 0x1aec38686b9070a 0x35e0c386b70e4a)) (q (w 0x9ec091813b1079 0xf9c17a845b08ca 0x19ac65680e309da 0x2b245d186370b5a) (w 0x1ae4463865b070a 0x61c35d870d0daa 0x9a401887ed0436 0x3401380171c12)))) (q (q (q (w 0x14f424b890c81c7 0x296c18580cf17ce 0x3824134803101c6 0x61c35b872501ae) (w 0x5c013865b015a 0x211c03d88451072 0xc6006838500e6 0x396c1f984f30109)) (q (w 0x2e1435c88c718fa 0x2b66e18814810b 0x34e410a8a5b0109 0x812042c847002e) (w 0x8542bb877108b6 0xfcc335878f09da 0x20fc63e863705ee 0x1aec35686b9118e))) (q (q (w 0x356430e40cf970a 0xe2c2bb846919ee 0x33c52d821512d2 0x24340428e090fda) (w 0x271c39280ad107a 0x2e1435d86b7043a 0x211c01880390202 0xe140398839108a)) (q (w 0xc600b807b004e 0x2bc17f84f301d5 0xea401c86e90202 0x242c4328283004a) (w 0xc40408c8918da 0x5c03d8027070a 0x1ce51d800c8063 0x25c41e40318062)))))) (q (q (q (q (q (w 0x1cc01383850032 0x66018800d03c6 0x1af4616807d0751 0x2ac404b845b10fa) (w 0xf84304841d03fe 0x7240f18019004a 0x9c0068385002e 0x1cd200cc0730062)) (q (w 0x253c30e807b96fa 0x20f4486845b1a72 0x1d402988e3011a 0x2e1435d89c70146) (w 0xe1442281010886 0x1d6037807480fb 0xe14423801700fa 0xc4006860904b6))) (q (q (w 0x9c00c803900e6 0x1cc2c780d480fb 0x6c35b86e700fa 0x9c5c286bb0daa) (w 0x341c280190072 0x3400b8075002e 0x1824018825b0062 0x30413d4019801a)) (q (w 0x6e00b82bf017e 0x1b3c114820304d5 0x1a6c028804f0d96 0x9e15f88c516c2) (w 0x17ac2bb8cf716a9 0x152410a876f0b82 0x246c6cc82c31052 0x1cbc3a8801b0072)))) (q (q (q (w 0x10a441882bf0ed6 0x209441983851042 0x166400f401b802e 0xad434781df194a) (w 0x19ca018c6091236 0x29043a540519bde 0x20a454280790a92 0x20cc34d81450292)) (q (w 0x92203ac0390bde 0x271422d853d0d4e 0x9740354079902a 0x15244208ba10e96) (w 0x10a403a8337013e 0xe403c8829056a 0x1dac3978833071a 0x3c46cc8051056a))) (q (q (w 0x6c1c689930062 0x20843e280171a26 0x1cc0068609070a 0x1ec6f6401b8032) (w 0x20a422d8477086a 0x1d4405181c711c6 0x5c15f876b0e5e 0x1cc41983851042)) (q (w 0x3400d80ab0072 0x20c2018c0190852 0x6c304803104b6 0x345200cc019001a) (w 0x6e433888107a6 0x111c30e82691da1 0xc616084691e32 0xf5427683050f41))))) (q (q (q (q (w 0x6c018878305da 0x1c34392884910ce 0x1adc44c889b138e 0xe40808b850d76) (w 0x6451d8017002a 0xd04069401b801a 0x5444d880510ea 0x163c00b8a3b0036)) (q (w 0x643ed8019001a 0xc627c83048037 0x18d4128845d00c9 0x23441e58815093e) (w 0x1e8417c83d30302 0x1c9444688670062 0x1ae435b889b118e 0x2e6401c8101170a))) (q (q (w 0x28ec30a858f1092 0x14600680190036 0x2e8c27b82f7188d 0xd041368c7d1376) (w 0x2e140fc86b91136 0x5c00a80390202 0x14451d86150b1e 0x1f6c00d8019001a)) (q (w 0x64433401b8032 0x1f6c00d80170102 0x36c4424401b8032 0x1e840f3809480a3) (w 0x226c02980311102 0x1adc37380511476 0x40444c8017170a 0x24ea018c01510ea)))) (q (q (q (w 0x2645d6816907ca 0x546c2803100de 0xc6006801b0032 0xe444083231135) (w 0x3400a8255062a 0x1f6c018801b0032 0x3600c88350032 0x2f9c04982911861)) (q (w 0x6e5b8800c8033 0x256c24b8d350fcd 0x1fec38f84a303da 0x322441e8dc300fe) (w 0xe8c09688451072 0x3432f80170036 0x265416288e48063 0x85c274895b15ee))) (q (q (w 0x1fc3ca871f024a 0x5c1d18025006a 0x6c01880518cbe 0x29ca018c015001a) (w 0x33443c78337110a 0x74425183c7077e 0x211c41e80e7055a 0x14e32f812d1072)) (q (w 0x232c1fa80cb0151 0x5240fa801d078a 0x98434d8b61118a 0x2840f78711066e) (w 0x8c457e8e61164a 0x4b4070806d0242 0xafc1c7865f0746 0x34b442d401d802e)))))))) (q (q (q (q (q (w 0x1e5443c801d15fa 0x197c1c6807f00a6 0xe8c75780e1004a 0x6c0068031002e) (w 0x7600a800d006a 0xe8c09680511d69 0x17245994031802e 0xd61ac82c5128e)) (q (w 0x541c681710061 0x20b473a89068063 0x15e42e884a30f1a 0xe3c0f085490aee) (w 0xc4028c65f025a 0x5400d800d003a 0x1e3c27689dc803b 0x7ec4d483351482))) (q (q (w 0x20f441d8bcb03a2 0x210c42288391912 0x132018c659025a 0x363c73680df06b2) (w 0x5c3ca8997007e 0x340b88b050cb2 0x5c4582839d0362 0x5c7578031071a)) (q (w 0x343b28659003a 0x1c4476040318036 0x220443a80810ed6 0x226443388491166) (w 0x4b400b8031112a 0xc600e801b001a 0x20ec01fc4f302c9 0x211441c8847107a)))) (q (q (q (w 0xcbc43f40539086 0x11e2032ccf119ce 0x104c295868b0bd6 0x11940e8842b1752) (w 0x845e1406b8102 0xf3438887511b4a 0x22dc43d88690ed6 0xd5c08789cf00d6)) (q (w 0x2c143aa80650462 0x28141c6899705f6 0x8600b82bf1d5e 0x15b46678a3d1319) (w 0x13cc39787510eba 0x216c43288590ed6 0x5c15f802110c2 0x3f2010c12d00a6))) (q (q (w 0x1cbc6d38d650326 0xe92032c7110e36 0xaec3b5406b868e 0x3ec0a6804f00d6) (w 0x230c35f8e3b030a 0x1ee40d8801300ca 0x225c43882dd1122 0x221c3fe8d4110c6)) (q (w 0xe3c75780530042 0x6c006812d002e 0x2202010c031003a 0x225443383d302ca) (w 0x8444c889b10ea 0x8600d801d0062 0xd411289971929 0x3abc2c581b1160a))))) (q (q (q (q (w 0x1d94096801707a2 0x74006838d02e2 0x1a6a018c0210036 0x4c19b84a10006) (w 0x2c1404787110e36 0x347c04089970ed6 0x201443388491166 0x226443a8d85112a)) (q (w 0x340188017025a 0x15da018c01b003a 0x371c209845b0c9e 0x5842bb404f9b4e) (w 0x38f43c78137042a 0x1c444d286bf0e8e 0x3224423883b009e 0x4b400b88431072))) (q (q (w 0x15da029c549001a 0x187c2f5845b176e 0x16bc3b587511786 0x19615f887310de) (w 0x1046f182ef05e1 0x1e6c1648337042a 0x1d4407d80f5004e 0x159c3fc876b1236)) (q (w 0x4c00b8081057e 0x9c3fb804e804f 0x2c143aa823100ca 0xc4c040899705f6) (w 0xafc2a4838d025a 0x1dac3d14027802e 0x1e4c09b857708b6 0x219442c85af1192)))) (q (q (q (w 0x14c15f802710c2 0xc400e801b002e 0x842a4800d1d5e 0x1dac71e8294804f) (w 0x224402787110d7e 0x3504431884510e2 0x340968549004e 0x8400e801b002e)) (q (w 0x1e0c1ea87a0804f 0x2041fd88c90083 0x212445985a51a3e 0x226444d887510ce) (w 0x840188027002e 0x6c006812d003a 0x345427684e8803b 0x3984143872f0792))) (q (w 0x197c01286f70242 0x4b43e382bf0746 0xec406f804c8043 0x324c37b835902d2) (w 0x19643b2838d02e2 0x13ceaf002e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126456052301978),(1,55497358127634859519078475643517779974),(4,98967590600839),(6,12215107616),(7,98967590600851),(8,1761313),(10,2064599),(11,46),(12,16913399947),(13,15503441952),(14,1080977170870042655),(15,139104396001435),(16,2564878371075869034358120236316273913515737118),(18,1761295),(19,76473745650164369345200158),(20,1139533863913242657),(25,16107331696),(26,9187559539076259831977),(27,963880281957417107),(28,14362787926),(30,1139547607808589857),(31,36574175471427284665753632),(32,138553564790800),(33,76170813146919522501001248),(34,616568496471883907630749524102),(35,11806208971389616201745),(36,9335169526511276056726),(37,4381495706021261461097490666356870),(39,55499832910939357936917172300317712398),(40,626472621765734228141666656414),(44,75263897277147432445157409),(47,1695883),(48,105563720736801),(51,12214255649),(52,1108004270018650259),(53,1441218405574549536),(56,1107986124788383891),(67,14161666199),(69,1013415480013340705),(76,13892796558),(77,5132063720829625164721513059057678),(78,1135013219506790545),(80,968375087236694151),(82,139099630796954),(83,7600707155339020124207),(87,127243907022870158676254742),(88,7600882804521855770671),(89,9335169517713907605658),(90,16911704089),(94,1139542656919060592),(97,1135030264285872161),(99,557135888315051691075982991500),(100,105563720744993),(102,554655172791416352246323486753),(104,2028448957264014182868043046445090),(109,62476170250782487533876831007606669346),(112,74961887327287846869483654),(115,1035928528602734689),(118,544757696257681158551681302668),(119,15100797085),(124,76473745654665771358781454),(130,131405264076954),(136,123158188507169),(137,1135030814846992417),(146,136901480046743),(147,64684246689392452439253131),(148,123709152624794),(150,1581239),(151,299613227610234533879222730786),(153,7084265876919166050368),(154,76473450493239896713592879),(160,2454411750218014355008347789533206),(165,6752278533935486582922),(169,1008911879848075288),(171,61356564410153483244929038),(173,774712605671637139),(183,1112507318345924655),(184,136901479989383),(192,15033172032),(198,97021979058146242017361942),(200,562208948899739891632966866540585575628855),(204,36573253062148410816331798),(209,1761473),(211,6530440161910302441486),(217,16712081623),(219,8265006123571911639073),(221,1071980420265123974),(222,74357424372454983852048431),(224,1008911879848984609),(226,67706930105748257946779681),(227,12987440139541353783328),(229,124523824041332731275378705),(230,5132063720527209305414868398514209),(237,824258247678541871),(239,9335169526511745499290),(253,255044967754003262176997089294),(254,94018043199622),(262,74962477438437426713411718),(264,716157013214765191),(265,616566079173746092971843313836),(273,8855364976076176875535),(279,74961924036115215426863238),(281,1040432131317530791),(283,127008022716563),(288,240186966941230172021448769553),(289,1035920284480225327),(290,36574286084320138245832736),(291,1035927981061619759),(293,8892371086655310094505),(294,139104395788469),(295,968361341395017863),(300,118208171483271),(311,8781690634309560033482),(318,1080987069898670224),(331,1117023564908380342),(343,76167639653834974201987104),(358,1071980966866837643),(366,9150666047630171045977),(367,76171514199764313826771148),(371,1139547611097071761),(372,7084346956007787855919),(373,1080969475833339951),(384,100067639189650),(385,5010351926908345023831010790695056),(390,616568497062287809880083726488),(392,1135030265761964121),(395,1134992870219178001),(405,1112489724684222615),(409,7084382987553854324783),(422,6752323580377926148246),(424,139103322103955),(425,279803768576640410460558196758),(426,255041945144283810672975011862),(436,510079356632272149642579329071),(440,11806208971939372072977),(461,1008911880117485601),(469,16174997687),(472,9076834012794776084527),(476,123708548259985),(485,3579060206902842753046),(488,15101247693),(489,1135043460573347929),(490,15100747921),(491,6309079233575879180302),(495,71939646596776409353732231),(502,1049465171377447046),(505,544983387359043609),(508,1008923428546789520),(519,279803768576604373966018437152),(528,4564072061425240857668656097787951),(535,534855083486272515170798485551),(537,1080987069696835665),(540,14362599563),(542,1117025214175822006),(543,6715330999843625779233),(544,16980517071),(551,74356870938581184680190095),(556,100954641111851646654734406),(559,117661636968594),(560,127243907022870158676254745),(565,1544765462204956694),(569,4178567610930157226200157911375902),(570,136904298455185),(579,9335174030111238922385),(599,1121528813870252208),(639,1950120765420855328),(643,123709622509772),(652,184180076453920),(657,1117015867454570701),(718,16577749191),(730,1121528812729393357),(737,12215115915),(739,8892393607402762928297),(765,1139522869333844115),(767,1135039063399170220),(823,132505379938449),(826,819739804375793798),(835,12322933991431280402446),(847,100953571006960863132860430),(851,139104395853993),(852,1008911880117420065),(862,9150593972441799458873),(872,1695927),(874,3481903),(877,3383607),(887,1139547610761756872),(888,1040432681274720406),(902,3481935),(905,3383639),(906,8855256894083166822423),(911,136903762043084),(930,1013410532143874201),(945,87421711753366),(949,238048629882912),(950,824246703410593939),(957,2454411749009051610380375347691542),(972,136903761952921),(980,9076766470348458942617),(1006,113812876869786),(1012,14094557338),(1015,1013396787845799966),(1025,16510673103),(1027,138550546104488),(1028,1135030261869862945),(1034,12987052816778589241376),(1035,453139555692417297216544383126),(1036,130857051963435),(1046,123709286916241),(1071,123709890896079),(1102,1139547060267384985),(1104,72543851175597252340236432),(1108,98967590625448),(1113,1135039060378001455),(1117,2629935),(1123,3449209),(1124,299615645498780756036223762457),(1127,3383599),(1131,36574286124865180886564896),(1143,15101305032),(1146,11806425149669892284448),(1149,4381525416582241217224683948228744),(1156,14508844018487257410519054),(1163,1139543212849643722),(1173,12618009843414642122777),(1178,609136020496080757305138954390),(1179,2744623),(1180,15033671776),(1181,138548264124550),(1182,139103321718943),(1183,98967926169768),(1184,13892771987),(1187,136901547188390),(1189,16712081591),(1194,19647073926779507122053142),(1198,3449175),(1199,2810143),(1201,15100805277),(1206,103367622153040725921095702),(1208,139104865886425),(1213,113810192195723),(1220,87421711753363),(1221,87971601784979),(1231,2398292928205429145614),(1232,118208238706835),(1252,16712057047),(1253,15973564589),(1267,2398292928205697581070),(1269,9298167931629888307354),(1273,14765670559),(1279,124825907809688310046449686),(1282,1884387),(1286,611615225895481759578772078736),(1289,139104396001450),(1293,932332544376094855),(1294,16712130787),(1295,16577749175),(1298,14430060691),(1302,130857052061901),(1309,2040039),(1311,9113659957393749131406),(1312,134704537428114),(1313,1085497268072218825),(1315,71939646596776409152430217),(1316,11946770591),(1318,1013416029702013078),(1320,16712057015),(1322,968374535870005312),(1329,2398292928205697630240),(1333,118208171499662),(1338,118761685704851),(1342,15839346858),(1346,139103322128538),(1355,9150598488137598763160),(1361,1013397337668722827),(1366,16980222106),(1367,123705729687699),(1368,13960339654),(1375,14094540954),(1379,824256599686324359),(1383,124808664072351),(1386,34155733486843123370377230),(1388,29319698144468883111936022),(1390,1135039062660997267),(1391,29319698112917294823981070),(1398,29319698112943136233275424),(1410,100617327558790),(1437,11946680459),(1440,16712081639),(1456,34154552733070276633559054),(1466,14094516383),(1469,2015439),(1479,14765711507),(1480,12148097178),(1483,16175128759),(1486,14362468491),(1490,16175087821),(1502,87421443268750),(1509,8486466157489234174016),(1515,12215279762),(1516,100066967896210),(1519,39881383643388025501506792008601681967),(1523,1802379),(1524,2015473),(1533,1950094375933706257),(1537,70427603630808318149271692),(1539,869295894964723857),(1546,1950152650117210126),(1551,98416425255046),(1556,67707852650140067815456912),(1560,1135039063399309484),(1575,116009148244110),(1577,824246153117778006),(1579,117661301424274),(1582,6752224487990373728342),(1583,8523224525001234464906),(1584,8486511180284925698087),(1590,927828394320977935),(1594,87421443252359),(1595,15101173914),(1597,16175087789),(1604,7600923336362504347663),(1622,1108013067185733798),(1628,8855401009271242760281),(1630,702645114417717281),(1633,7932924197847889428614),(1635,9150666030035837517881),(1636,968383331963191431),(1642,116010692018355),(1643,1121502421430042769),(1648,1135030261868929055),(1649,8892141388778314014750),(1655,1117015863091470423),(1656,1117015867252736089),(1661,6752183951195412414550),(1677,1135020365459497041),(1679,1135033563759697991),(1683,864778000343957537),(1684,824246703410593945),(1692,1080969473349263407),(1695,15973671095),(1709,1107986675684991111),(1714,12618036865563303231567),(1726,8486430102296889712670),(1727,12953305118),(1729,9187523507530797351073),(1732,2398328957552807952398),(1735,927840490828922958),(1736,8486430115490425069607),(1743,24181431311148993462222862),(1746,12322780866295170981919),(1747,100949106358957323512569887),(1752,1441214007527989280),(1761,8855365002463449587776),(1764,1013416029702013070),(1767,1121523313090437255),(1770,14765645971),(1791,132506990543024),(1792,139104395854000),(1799,1085497268072161425),(1802,11142189240628413808657),(1806,9298023803246062305434),(1821,10551893420373096783894),(1832,279803768724178326555694850080),(1840,8782892480194392264016174996783118),(1848,1116998272919207993),(1849,1108004270018519175),(1865,87421443268753),(1879,2072715),(1880,1135024764042879065),(1886,135801967935574),(1892,824252750724522122),(1899,1139541562776739987),(1905,8855364983771751915550),(1907,96723215973969593341706272),(1911,15827815375333176762400),(1923,8560262142083443318919),(1933,87421711728785),(1939,14765605023),(1943,74961887183172657987985472),(1949,7932964730244871307328),(1958,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2520818 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1f34013803f0fb1 0x5c0068eaf0042 0x1f5c3e5801b0faa 0x743ed801d1dc6) (w 0x1e1c3f784728043 0x16bc3e688c91afa 0x1f5401387d900a2 0x1f1c3eb82bf0036)) (q (w 0x1f3c00b800d025a 0x743ed801d0042 0x6c4a5800c8037 0x345cb801a803b) (w 0x369c49b829c8043 0x9a40ef883b056a 0x284c00f8d3f0826 0x20e400b8601122e))) (q (q (w 0x210c5028849025a 0x340968c89025a 0x7401080170036 0x77c28c8da6804f) (w 0x245c00f8ebd0826 0x281444d889317d2 0x69a018c0170c02 0x284c00f81df04d2)) (q (w 0x25b201fc601002e 0x4ba026ce3b12be 0x199c6b28347093e 0x1174463895d0cd6) (w 0xf346d38aed0e16 0x22a4016834c80a3 0x1b4563845b018a 0x5240ae837b15be)))) (q (q (q (w 0x1c0028c570bd2 0x359201dc03b021e 0x144385863512ba 0xadc01d84131b4e) (w 0x242201dc081056a 0x369400184131032 0xec3b580038e22 0x7ec3d0804d01f6)) (q (w 0x21d41888043079a 0xfc44a8805002a 0x281463d8601174a 0x39c00980170102) (w 0x20401f88810062 0x1e82009ca05002e 0x13e447787830772 0x9a4265804f1c2a))) (q (q (w 0x17a44ae86d50e1a 0x38ec20986b90d76 0xf3400b808106aa 0xaf4001403b90ea) (w 0x1e841ea878317f6 0xec07f80f501f6 0xf3440280170102 0x22540098d3f10ea)) (q (w 0x28140408031007e 0x363a001c601002e 0x31b44f340138712 0x9a415a801305ca) (w 0x219c509801f03be 0x343008c7b0006 0x84502801d0036 0x338a001c027002e))))) (q (q (q (q (w 0xfc0ef8c6d0712 0x4b43e387db003e 0x7400b8003001a 0x6c0108a050c02) (w 0x4b4797883c8007 0x3436880028027 0x361c280288007 0x1ef43c1809d0f41)) (q (w 0x6940d7800d1092 0x3600181810356 0xe1444e89631a4d 0x1e0a00dc003033a) (w 0x1e841ea8963062e 0x674006801b016a 0xa2006ca3b0006 0x44a00dc0030036))) (q (q (w 0xc00880c307a2 0x341d08a3b0036 0xc01e801a801b 0x761c28ce08037) (w 0x1ef40cf81a10081 0x34000815d003a 0xa00ec003070a 0x74006800100c2)) (q (w 0x22c09680c28003 0x4b4001819d0036 0xd6c4a340018002 0x6e0888002801b) (w 0x6744b180c90005 0x18c2001c01b0006 0x35fc001401b85ca 0x1a433a40018002)))) (q (q (q (w 0xe412c86570e3e 0x33ea001c00102ce 0x196462982110762 0x40b380170006) (w 0x65401580a68007 0x3324053401d832e 0x195c08687a90336 0x356c121401f802e)) (q (w 0x3432c8c5d006a 0x1e6400f803906b6 0x28ec001801d03e6 0x59c1c78aad1d5e) (w 0x66a001c001002e 0x3600b80a7183e 0x3d346e184f515b1 0x130c41e8bcb0f1e))) (q (q (w 0x31847778d90803f 0x298c29e80218dda 0x29244f98269074e 0x5c15f8c1f01be) (w 0xa61eb8a48804f 0xc66308e511b21 0x1724133899f066e 0x14f41ba82bf014a)) (q (w 0xafc0148cd513e6 0x2dc05c802905fa 0x9c0cd819500de 0x3a4c2fd801f057e) (w 0x5c12386750066 0x42e18a3b0006 0x845314027955a 0xe92010c2bf1b62)))))) (q (q (q (q (q (w 0x32e401ac33f031a 0x8443e879d1062 0xef425589f30a7a 0x7c13485d90dde) (w 0x31d45ec8c5701e2 0x2ab401380070422 0xc2618001002e 0x7e00081671476)) (q (w 0x19d41c78bbd03e5 0x5c000801d014e 0x3c1c2e488a88043 0x1e641c486ef0336) (w 0x315c0f985d90212 0x2f64138838f155a 0x170c00e8021000e 0xc2618001002e))) (q (q (w 0x40b3801f04fa 0x6f45828104803f 0x5c2013c0171d5e 0x29440b38027071a) (w 0x130c51d801f0cb2 0x65a001c0010006 0x7e041819b024e 0x29c33a81170335)) (q (w 0x9e00085c3002e 0x20d475880f706a5 0x1e8443388811a3e 0x3a4c00a803b8072) (w 0xec44c403d8066 0x19d463a824f0077 0xc00085c3007a 0x54021403d9476)))) (q (q (q (w 0x59c01e8a3b0006 0x84c378403d8002 0x24ec1be8285022a 0xcdc207403f960a) (w 0x1c6e78c5f1d62 0x220400c8609007e 0x226400a884910ce 0x211201fc001002e)) (q (w 0xc01f40418266 0x73c694403f807a 0xf342098aed1d62 0x21d40de804308ca) (w 0x544338881112a 0x400b803f1132 0x59c01e86590006 0x195440180038002))) (q (q (w 0x3940378028807b 0x1365bd8002807f 0x13e00085c30ce9 0x13456e868d1dad) (w 0xf45028003009e 0x13604387e8807b 0x401e80519436 0x1b4400081670006)) (q (w 0x3a4c33a40038006 0xe3c354839b003e 0x6540cb802b0022 0x1a3a00fc001033a) (w 0x37c5248b750bba 0x445ce8675183e 0x6740ca81970056 0x31846c4403d8002))))) (q (q (q (q (w 0x21240e182bf067e 0x1954019898b02a6 0x5c5ce803d0cea 0xac03780670022) (w 0x40ce8195032e 0x71201ec003003e 0x25ec04881c10206 0x42c02c81c080a7)) (q (w 0x40b38195007a 0x2d82001c003033a 0x1bc0b78e710062 0x9c49a853d039e) (w 0x2e3c4d084a914d6 0x400b8117046e 0x39c44ff88d68063 0x21240108e931e9a))) (q (q (w 0x211c40a84f30e4a 0x441e88211b86 0x64201ec00b0006 0x1ba44328825118e) (w 0x39c4773840f0dce 0xda202cc2bf19de 0x1e5a030c00b1d26 0x1ba443f882908c2)) (q (w 0xafc6778ee700b2 0x1840198003007a 0xe201ec0170002 0x13c019803d0062) (w 0x39c43bd40318006 0x474084803919e2 0x211c099819b01e2 0x211441e88211b86)))) (q (q (q (w 0x2f5c014403d800e 0x1c0008017004a 0x21940e5877480cb 0x1bc14e8d9f119e) (w 0x31d408484330336 0x16601e82bf00b2 0x31d40788cef015d 0x385403787790336)) (q (w 0x1b9c37488cf053a 0x21fc35e882911ea 0x315c209805910b6 0x5c15f80650072) (w 0x2f641348003007a 0x1660008031000e 0x5c1278d3900c9 0x40018031007a))) (q (q (w 0x3b9c03580d080cb 0x5040c685410a7e 0x221c38a879d0796 0x367a033c8970ffa) (w 0x31d469c84330446 0x22641c787b900ce 0xe462b82dd0826 0x218c43e8cc700ca)) (q (w 0x5c5ec826900b2 0xc018803d000e 0x113c53540318002 0x402f86751e76) (w 0xf6018801702de 0x1cbc5248d391829 0x71c072806f0122 0x400b87e90132))))))) (q (q (q (q (q (q (w 0xe4018805f0cea 0x20f40018847007a 0x1fa401f8098807b 0xcc15f8001002e) (w 0xf400b805f0cea 0x401880510062 0x8ca018c00102ce 0x4540388389071a)) (q (w 0x29544248439041a 0xc009865d0002 0x2c1401440138062 0x5c00a80251d5e) (w 0x1bc0a540258002 0x10e458280291492 0x960008017004a 0xafc45980330179))) (q (q (w 0x4c0188017004a 0x2841c78c288027 0xb432f80151ce6 0x21942798858804b) (w 0x1c4439784470ae2 0x104c27f87110d3e 0x286c003802518ae 0x66c0378211032a)) (q (w 0x286c10884330236 0x1c08d819b0082 0xb740ab8c568053 0x10cc0378007004a) (w 0x844014887d10c6 0x46c50d819b032a 0xc00080170026 0x8bc07040138062)))) (q (q (q (w 0x40b38012804b 0x2f7c56a89388027 0x2dd44f984130a7a 0x18406f839b19e2) (w 0xc00b8b9d0cea 0x65c015806f0022 0x4c0ce8167032a 0x59c00f88990002)) (q (w 0x102001c0010026 0x65c3b68d29019a 0x14c001401f833a 0x6540cb802b003e) (w 0x4c0ce800102ce 0xb94310830c8007 0x154c16f4013818a 0x7e4e48603071e))) (q (q (w 0x7c0f9866f0025 0x134c251810d008a 0x28fc0cd81971392 0x16c62b853b1e4e) (w 0x2f6433a806300ae 0x24d2009c0030002 0x2e405d84af0952 0x45c4d0819b014e)) (q (w 0x116200fc00b0cae 0x24ac42487170e1a 0x208441c8bcb0f1e 0x24fa014c039107a) (w 0xc6173838905ca 0x1e8441a8eb10069 0x3c460f8a490062 0xc601c800b0002))))) (q (q (q (q (w 0x27ac2ec8b91100d 0x18bc1738dff0b8a 0x65478d80bb0172 0x31ec03080310336) (w 0x18045f48a1d145a 0x10a018c001002e 0xad417340338042 0x318444080f712aa)) (q (w 0xcc01888290f2e 0x2d0401c80610016 0xc60018001002e 0x121c1c486a7127d) (w 0xce17385ef1426 0x37fc2e285d902b5 0x2ec05c89eb0c5e 0x31ec30080331e36))) (q (q (w 0x6540cd8be9143a 0x2c00b819b014e 0x28740188028806b 0x7c0308be91682) (w 0x5c00080030026 0x2e470080148027 0x26840cd80a70176 0x17ea00fc00b022e)) (q (w 0x842f78aad1c1e 0x8600580030002 0x1b6c15b875701b5 0xf2c0c683191dce) (w 0x219c40280f707e6 0x226c3d08849106a 0x185401080319ce2 0xc00f8cf10072)))) (q (q (q (w 0x402780610026 0x7c21e858f002e 0x402780130006 0x3dc0cc4021802e) (w 0x21fc41e88290f2e 0x7c01c8cf10042 0x5c009804f00c2 0x72009c0030002)) (q (w 0x5c1c7803303e6 0x11aa00fcbe9143a 0x3dc19f84cb0442 0x20d47588d1f112a) (w 0xa400f80390f42 0x28745a08005002e 0x4c0018be90cae 0xc0470e401f8002))) (q (q (w 0xba4037820f01f2 0x4243b18a0d0336 0x2e942ec801f18ea 0x2f64138801718ae) (w 0x287432b8013000e 0x7e000800317d2 0x66c03780490135 0x474010c0150002)) (q (w 0x93400440298002 0xf7a004c2e51c1e 0xba43138493046a 0x77c3308009026a) (w 0xc300801717d2 0x17642ef841b04e2 0x260038bd918ae 0xe463a8cf10061)))))) (q (q (q (q (q (w 0x1e0c68d82408063 0xc401cc3d310ce 0xc60038c570826 0x24018858f052d) (w 0x185400080170052 0x7c00186010026 0x4740d98020803f 0x3e2010c0010006)) (q (w 0xcc1c4877900ee 0x2202014c881002e 0x106c2ef80290012 0x216c001802118ae) (w 0x4c0038bd9003e 0x241d580028013 0x387405d86a68027 0xa140cd81f31152))) (q (q (w 0x2c40308a4903b6 0x94582876d022a 0x7e3008a51002e 0x205c19983f911f5) (w 0x4d40f98a1f0bc6 0x17bc4b8838d03be 0x294400b838f0d1e 0x40ca80030c02)) (q (w 0x8c01680390043 0x84462b819b0826 0x10e400f80070236 0x180452880170026) (w 0x4e00480030002 0x180400f8d3f0871 0x220200fc0030002 0x66c011802d0042)))) (q (q (q (w 0x7c003811b0422 0x2600480010026 0x148c10783090095 0x15941cf83bb0b6a) (w 0x272c0ba81f30882 0x12a425380d9032a 0x250420e8dd50122 0x13c30280990fd2)) (q (w 0x14400480030002 0x2436880090002 0x22a2004c00102ce 0xe1c24685bb0036) (w 0x2dd413885d9006e 0x18406f8a490736 0x10e4027801d183e 0x440018017003e))) (q (q (w 0x6740ca81970056 0x171a009c0010012 0x2dd401b85d9091a 0xe6c1c388a905ca) (w 0xdf40fe806101be 0x31ec166801d183e 0x5c3008013140a 0x65c01580110006)) (q (w 0x4004819d032a 0x712001c00102ce 0x24435481c11312 0x25ec0ca81970056) (w 0x31d40db4013833a 0x4c0aa86a90736 0xe00080090006 0x401381d51341))))) (q (q (q (q (w 0x32a004c12d009e 0xfa42488c03148e 0x1b42b282e1077a 0x2afc4f98acf001e) (w 0x65406f80dd06fe 0x1841c1838103aa 0x4e3048385002e 0x6e20980391101)) (q (w 0x4c0538c4f16ea 0x13c00483850b86 0x28ec00b8001025a 0x92c1be40138006) (w 0x37c06e800f16ea 0x761c0819506fe 0xeb455f830316e9 0x34053837d189e))) (q (q (w 0x4c5f4801d03aa 0x4096804f0b86 0xea009c003002e 0x76001812d070a) (w 0x12f42e283650d01 0x27cc00785650972 0x2e9401a80df06fe 0x2fa433083830702)) (q (w 0x4c1c28a05003a 0x5c02780610012 0x26001812d0002 0x65a009c1a30005) (w 0x7e0ea801d8112 0xe1451d801b18ad 0x4c1c280070086 0xc00b8009003e)))) (q (q (q (w 0x2600081670002 0x1f7200dc41d1449 0xeec5168b7b0b3a 0x182c1c2841d13d6) (w 0xc00983830012 0x2022004c00102ce 0xe14096804f0706 0x40ca81970056)) (q (w 0x59c004819d0006 0x330c02740038002 0x260008b8f17ce 0x13c01381d71341) (w 0x33ea009c0030002 0x47c53a8be90032 0x242a480130cbe 0x31dc00084c30a0e))) (q (q (w 0x75c0ca40098006 0x313c06f8013814e 0x290c17580c68033 0x1b400fc297041e) (w 0x387413885d90bba 0x20b40ca8c1f06fa 0x2a1463b81d708ea 0x645ba8129077a)) (q (w 0xc0048439009e 0x219a010c001002e 0xdf41348849055e 0x645428021001a) (w 0x10e40018017009e 0x66a006c0010012 0x2c141be8ec90026 0x5c0048439001a)))))))) (q (q (q (q (q (w 0xdf2004c0030002 0x2a8c0ca8b051d92 0x36001800103ae 0x2400180ef0001) (w 0x4e1a880028013 0x2ac418483ed1b05 0x65470e8b7b0cc2 0x2504072826f10be)) (q (w 0x43f4841d1baa 0x4c027860b0006 0x6ec004804f0036 0x1b4400180090c16) (w 0x142c73940098012 0x2cc00a40138cae 0x31dc28384e50946 0x4c0038bd91992))) (q (q (w 0xc000811d0336 0x75c00e40158012 0x11c45d8e148033 0x1e8443388350f06) (w 0x2284542401b9092 0x1a2c5208a84803b 0x7600e85ef0a92 0x2400c8007002a)) (q (w 0x5c00d80010006 0x2f6413480030032 0x117c0008009000e 0x5600a8009000e) (w 0x219c3c18d1f0d0d 0x398443a88990e22 0x28ec5f48d390082 0xe3432c819b00de)))) (q (q (q (w 0x6400381710026 0x4e08d819b1436 0x5c2178c770a0d 0x6e000819b0006) (w 0x347c2d6865d1959 0x1c4c46384c70cda 0x91437386e90c6a 0xd2427c82bd06e2)) (q (w 0x21d43d088490f06 0x1400d801d1136 0xbc50d8019000e 0x4c08d819b005a) (w 0x40018009002a 0x4240274005802e 0x1d140e98aaf032a 0x260008003000f))) (q (q (w 0xc00080070009 0x32c2458128800b 0x301c54b826100da 0xe0c2e182e119ae) (w 0xe041bf800f01be 0x3724015804f1342 0x400181d9149a 0x1fa42104007825a)) (q (w 0x13c4d080df000e 0xac0ec812d002e 0xc0008a4d1b92 0x1c557804e800f) (w 0x4b45268dc90056 0xa003c0030002 0xa007c00108ea 0x1c002819d127a))))) (q (q (q (w 0x122c00f40138002 0x1b41cf85dd0bb2 0x31dc077853b0252 0xdf41388011002e) (w 0x37c0018aa3183e 0xac006800f087e 0x140ce8195032e 0x4c00380090002)) (q (w 0x17fc1e080ec8013 0x1040e68cbd1862 0x29f40928be90522 0x15402e8d290656) (w 0x2c2e182791676 0xac0018017014e 0x40048195032e 0x1340038005033a))) (w 0x1c002819d032a 0x81670002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h61 h93 h94 h95 h97 h109 h111 h117 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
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
  have good : Claims4 f s2520818 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4013,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R u127 (R u117 Z2834 117) 127)⟩,⟨⟨Z320,(R Z4140 u62 62),Z320,Z320⟩,(R u18 Z1089 18),Z2047,(R Z3123 u128 128)⟩,⟨Z531,(R Z1285 u121 121),Z2247,Z3644⟩,⟨(R Z746 u47 47),(R u94 (R u93 Z1528 93) 94),(R (R Z2538 u97 97) u121 121),Z3916⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,Z935,(R u117 Z1894 117),Z2892⟩,⟨Z346,(R (R Z1155 u31 31) u55 55),(R u57 Z2080 57),Z3337⟩,⟨Z558,Z1370,Z2269,Z3745⟩,⟨Z779,Z1606,Z2640,(R Z3939 u62 62)⟩⟩,⟨⟨⟨Z175,Z4072,Z175,Z175⟩,Z965,(R u98 Z1950 98),(R (R u57 Z2936 57) u59 59)⟩,⟨Z400,Z1192,(R u98 Z2163 98),Z3488⟩,⟨Z614,Z1401,Z2344,Z3813⟩,⟨Z795,(R u98 Z1739 98),Z2682,Z3962⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1010 82),Z2016,(R Z3068 u121 121)⟩,⟨(R u65 Z449 65),Z1225,Z2216,Z3578⟩,⟨(R u109 Z657 109),Z1436,Z2374,Z3868⟩,⟨Z819,Z1789,(R (R u117 Z2747 117) u125 125),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z902 82),(R u98 Z1838 98),(R u127 (R u117 Z2843 117) 127)⟩,⟨⟨Z331,Z4146,Z331,Z331⟩,(R u94 (R u82 Z1113 82) 94),Z2054,(R u94 Z3223 94)⟩,⟨Z543,(R u94 (R u82 Z1325 82) 94),Z2254,Z3680⟩,⟨(R (R Z750 u31 31) u47 47),(R u94 (R u93 Z1533 93) 94),(R u98 (R u82 Z2583 82) 98),Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,Z941,(R u34 Z1911 34),(R Z2906 u128 128)⟩,⟨Z350,(R Z1176 u95 95),(R u109 Z2103 109),Z3357⟩,⟨Z564,Z1382,Z2275,Z3761⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),Z2645,Z3944⟩⟩,⟨⟨⟨Z187,(R Z4078 u62 62),Z187,Z187⟩,Z970,(R (R Z1983 u47 47) u55 55),Z3003⟩,⟨Z404,Z1202,(R (R Z2193 u47 47) u59 59),Z3498⟩,⟨Z618,Z1413,(R u109 Z2358 109),Z3828⟩,⟨Z805,Z1746,Z2693,Z3967⟩⟩,⟨⟨⟨Z287,Z4115,Z287,Z287⟩,Z1023,Z2021,(R (R Z3093 u59 59) u64 64)⟩,⟨Z486,Z1229,(R Z2221 u111 111),Z3616⟩,⟨(R u109 (R u93 Z663 93) 109),Z1440,Z2448,Z3897⟩,⟨Z823,(R Z1794 u97 97),(R (R u117 Z2752 117) u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4023,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z909 82),Z1850,(R u127 Z2850 127)⟩,⟨⟨Z335,Z4154,Z335,Z335⟩,(R u94 (R u82 Z1120 82) 94),Z2058,Z3317⟩,⟨Z547,(R u94 (R u82 Z1332 82) 94),Z2258,Z3688⟩,⟨(R Z771 u95 95),(R u94 Z1538 94),(R (R Z2615 u55 55) u59 59),Z3926⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z951,(R u98 Z1932 98),(R Z2911 u128 128)⟩,⟨Z377,(R Z1180 u95 95),(R u98 Z2145 98),Z3399⟩,⟨Z585,(R Z1390 u95 95),(R u109 Z2320 109),Z3784⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),Z2655,Z3950⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z985 18),(R Z2005 u111 111),(R Z3015 u121 121)⟩,⟨(R u1 Z417 1),Z1213,Z2199,Z3536⟩,⟨Z645,Z1425,(R u109 Z2363 109),Z3832⟩,⟨Z809,Z1765,Z2699,Z3973⟩⟩,⟨⟨⟨Z304,Z4120,Z304,Z304⟩,(R u117 (R u93 Z1058 93) 117),Z2039,Z3107⟩,⟨Z512,Z1233,Z2228,Z3620⟩,⟨Z704,Z1445,(R (R Z2460 u47 47) u64 64),Z3903⟩,⟨Z827,Z1799,(R u117 Z2782 117),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R Z916 u66 66) 82),(R u117 Z1881 117),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z342,(R Z4164 u62 62),Z342,Z342⟩,Z1141,Z2062,Z3327⟩,⟨Z554,(R (R Z1364 u31 31) u59 59),Z2265,Z3722⟩,⟨(R (R Z775 u95 95) u111 111),(R u94 Z1542 94),Z2622,Z3933⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4067,(R Z165 u2 2),(R Z165 u2 2)⟩,Z961,(R u98 Z1943 98),(R u57 Z2922 57)⟩,⟨Z387,Z1186,(R u98 Z2154 98),Z3463⟩,⟨Z597,Z1395,(R (R u109 Z2327 109) u125 125),Z3792⟩,⟨Z791,(R u34 (R Z1729 u2 2) 34),Z2678,Z3957⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1000 82),(R Z2010 u111 111),(R u127 Z3051 127)⟩,⟨(R u65 Z441 65),Z1218,Z2206,Z3543⟩,⟨(R u93 Z650 93),Z1429,Z2368,Z3860⟩,⟨Z813,Z1778,(R u117 Z2736 117),Z3979⟩⟩,⟨⟨⟨Z314,Z4134,Z314,Z314⟩,(R u117 (R u93 Z1069 93) 117),Z2043,(R Z3118 u128 128)⟩,⟨Z524,(R u57 Z1251 57),Z2233,Z3637⟩,⟨(R u94 Z717 94),(R u94 (R u93 Z1481 93) 94),(R (R Z2484 u111 111) u128 128),Z3909⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),(R u117 Z2789 117),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4014,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z890 18),(R u98 Z1829 98),(R u127 Z2837 127)⟩,⟨⟨Z328,Z4141,Z328,Z328⟩,(R u82 Z1103 82),Z2051,Z3220⟩,⟨Z539,(R u94 (R u82 Z1319 82) 94),Z2250,Z3661⟩,⟨(R (R Z747 u31 31) u47 47),(R u94 (R u93 Z1529 93) 94),(R u34 (R u18 Z2557 18) 34),(R Z3917 u62 62)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,Z936,(R u117 (R u109 Z1898 109) 117),Z2898⟩,⟨Z347,Z1161,(R u109 Z2091 109),Z3339⟩,⟨Z559,Z1371,Z2270,Z3756⟩,⟨Z780,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2641,Z3940⟩⟩,⟨⟨⟨Z176,Z4073,Z176,Z176⟩,Z966,Z1958,Z2965⟩,⟨Z401,Z1197,Z2170,Z3489⟩,⟨Z615,Z1403,(R (R Z2354 u45 45) u62 62),Z3817⟩,⟨Z796,(R u98 Z1740 98),Z2690,Z3963⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1011 82),Z2017,Z3071⟩,⟨(R u65 Z450 65),Z1226,(R Z2217 u111 111),Z3579⟩,⟨(R u93 Z658 93),Z1437,Z2375,Z3881⟩,⟨Z820,Z1790,(R (R u117 Z2748 117) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4019,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),(R u98 Z1839 98),(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨Z332,Z4150,Z332,Z332⟩,(R u82 Z1114 82),Z2055,(R (R Z3224 u125 125) u128 128)⟩,⟨Z544,(R u82 Z1328 82),Z2255,Z3683⟩,⟨Z751,(R u94 (R u93 Z1534 93) 94),(R u98 (R u82 Z2586 82) 98),Z3922⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,Z948,(R u34 Z1916 34),(R Z2907 u128 128)⟩,⟨Z351,(R Z1177 u95 95),(R (R Z2114 u97 97) u121 121),Z3359⟩,⟨Z565,Z1383,(R u109 Z2307 109),Z3762⟩,⟨Z784,(R u94 Z1644 94),Z2646,Z3946⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4079,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z973 18),(R (R Z1984 u47 47) u55 55),Z3004⟩,⟨Z405,Z1210,(R (R Z2195 u47 47) u59 59),Z3505⟩,⟨Z619,Z1421,(R u109 Z2359 109),Z3829⟩,⟨Z806,Z1751,Z2694,Z3969⟩⟩,⟨⟨⟨Z288,Z4116,Z288,Z288⟩,(R (R Z1048 u29 29) u53 53),Z2025,(R (R Z3094 u59 59) u64 64)⟩,⟨Z498,Z1230,(R Z2222 u111 111),Z3617⟩,⟨(R u109 (R u93 Z664 93) 109),Z1441,(R (R Z2456 u47 47) u64 64),Z3899⟩,⟨Z824,(R Z1795 u97 97),Z2753,Z3993⟩⟩⟩,⟨⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u82 Z910 82),Z1852,(R u127 Z2852 127)⟩,⟨⟨Z336,Z4156,Z336,Z336⟩,(R u82 Z1121 82),Z2059,Z3318⟩,⟨Z548,Z1341,Z2259,Z3716⟩,⟨(R Z772 u111 111),(R u94 Z1539 94),(R (R Z2616 u55 55) u59 59),Z3928⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,Z952,(R u98 Z1936 98),(R u61 (R u57 Z2917 57) 61)⟩,⟨Z378,(R Z1181 u95 95),(R u98 Z2148 98),Z3439⟩,⟨Z588,(R Z1392 u95 95),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3787⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),Z2656,Z3952⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4095,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z997 82),(R Z2006 u111 111),(R Z3016 u121 121)⟩,⟨(R u65 Z434 65),Z1214,Z2200,Z3539⟩,⟨Z646,Z1426,(R u109 Z2364 109),Z3833⟩,⟨Z810,Z1769,(R u117 Z2729 117),Z3974⟩⟩,⟨⟨⟨Z308,Z4122,Z308,Z308⟩,(R u93 Z1063 93),Z2040,Z3111⟩,⟨Z518,Z1234,Z2229,Z3632⟩,⟨(R u94 Z705 94),Z1446,(R Z2461 u64 64),Z3904⟩,⟨Z829,(R u34 Z1803 34),(R u117 Z2783 117),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4030,(R u1 Z101 1),(R u1 Z101 1)⟩,Z917,(R u117 (R u109 Z1886 109) 117),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z343,(R Z4167 u62 62),Z343,Z343⟩,(R (R Z1151 u31 31) u55 55),Z2063,Z3328⟩,⟨Z555,(R (R Z1366 u31 31) u59 59),Z2266,Z3724⟩,⟨(R (R Z776 u95 95) u111 111),(R u94 Z1545 94),Z2624,Z3934⟩⟩,⟨⟨⟨Z172,Z4068,Z172,Z172⟩,Z962,(R u98 Z1944 98),(R u61 (R u57 Z2929 57) 61)⟩,⟨Z388,Z1187,(R u98 Z2157 98),Z3464⟩,⟨Z598,Z1398,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3793⟩,⟨Z792,(R u98 Z1735 98),Z2679,Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4105,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1007 82),Z2011,(R u127 Z3061 127)⟩,⟨(R u65 Z443 65),Z1222,Z2210,Z3572⟩,⟨(R u93 Z652 93),Z1430,Z2369,Z3861⟩,⟨Z814,Z1780,(R u117 Z2739 117),(R Z3980 u62 62)⟩⟩,⟨⟨⟨Z315,Z4135,Z315,Z315⟩,Z1076,Z2044,(R Z3119 u128 128)⟩,⟨Z525,(R u93 Z1262 93),Z2235,Z3639⟩,⟨Z719,(R u93 Z1490 93),(R (R Z2485 u111 111) u128 128),Z3911⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),Z2793,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4015 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R u127 Z2840 127)⟩,⟨⟨Z329,Z4142,Z329,Z329⟩,(R u94 (R u82 Z1107 82) 94),Z2052,(R u94 Z3221 94)⟩,⟨Z541,(R u82 Z1322 82),Z2252,Z3665⟩,⟨(R (R Z748 u31 31) u47 47),(R u94 (R u93 Z1530 93) 94),(R u34 (R u18 Z2560 18) 34),Z3918⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,Z938,(R u34 Z1906 34),Z2901⟩,⟨Z348,Z1167,Z2094,Z3341⟩,⟨Z560,Z1375,Z2271,Z3758⟩,⟨Z781,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2642,Z3942⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,Z967,(R (R Z1979 u47 47) u55 55),(R u57 Z2968 57)⟩,⟨Z402,Z1198,Z2174,Z3495⟩,⟨Z616,Z1404,(R u109 Z2356 109),Z3823⟩,⟨Z797,(R u98 Z1742 98),Z2691,Z3964⟩⟩,⟨⟨⟨Z244,Z4112,Z244,Z244⟩,(R u82 Z1012 82),Z2019,Z3091⟩,⟨(R u65 Z452 65),Z1227,(R Z2218 u111 111),Z3613⟩,⟨(R u109 Z659 109),Z1438,Z2381,Z3895⟩,⟨Z821,Z1791,(R (R u117 Z2750 117) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),(R u98 Z1840 98),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨Z333,(R Z4151 u62 62),Z333,Z333⟩,(R u82 Z1115 82),Z2056,(R u127 Z3257 127)⟩,⟨Z545,(R u82 Z1329 82),Z2256,Z3684⟩,⟨Z752,(R u94 (R u93 Z1535 93) 94),(R u98 (R u82 Z2587 82) 98),Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,Z949,(R u34 Z1922 34),(R Z2909 u128 128)⟩,⟨Z352,Z1178,(R u34 Z2128 34),Z3395⟩,⟨Z573,(R Z1388 u95 95),(R u109 Z2309 109),Z3763⟩,⟨Z785,(R u94 Z1646 94),Z2647,Z3947⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4081,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z981 18),Z1988,Z3007⟩,⟨Z406,Z1211,(R (R Z2196 u47 47) u59 59),Z3517⟩,⟨Z620,Z1423,(R u109 Z2361 109),Z3830⟩,⟨Z807,Z1763,Z2696,Z3970⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4117,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u93 Z1051 93),Z2028,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z509 u66 66),Z1231,Z2223,Z3618⟩,⟨Z671,Z1442,(R (R Z2458 u47 47) u64 64),Z3900⟩,⟨Z825,(R Z1796 u97 97),(R (R Z2778 u53 53) u62 62),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z912 82),(R (R Z1877 u45 45) u53 53),Z2859⟩,⟨⟨Z340,(R Z4157 u62 62),Z340,Z340⟩,Z1129,Z2060,Z3321⟩,⟨Z550,Z1355,Z2261,Z3719⟩,⟨(R (R Z773 u95 95) u111 111),(R u94 Z1540 94),(R (R Z2619 u55 55) u59 59),Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4049 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,(R u98 Z1937 98),(R u61 (R u57 Z2918 57) 61)⟩,⟨Z383,Z1182,(R u98 Z2151 98),Z3445⟩,⟨Z590,(R Z1393 u95 95),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3789⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z2665,Z3954⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4099,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z998 82),(R Z2008 u111 111),(R u127 Z3049 127)⟩,⟨(R u65 Z437 65),Z1215,Z2204,Z3540⟩,⟨(R u93 Z647 93),Z1427,(R u109 Z2365 109),Z3854⟩,⟨Z811,Z1770,(R u117 Z2732 117),Z3975⟩⟩,⟨⟨⟨Z309,(R Z4123 u62 62),Z309,Z309⟩,(R u117 (R u93 Z1064 93) 117),Z2041,Z3113⟩,⟨Z519,Z1235,Z2230,Z3633⟩,⟨(R u94 Z713 94),(R u94 (R u93 Z1478 93) 94),Z2474,Z3906⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1812 34),(R u117 Z2787 117),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,(R u117 (R u109 Z1892 109) 117),(R (R Z2883 u55 55) u64 64)⟩,⟨Z344,(R (R Z1153 u31 31) u55 55),Z2064,Z3333⟩,⟨Z556,(R (R Z1367 u31 31) u59 59),Z2267,Z3726⟩,⟨Z777,(R u94 Z1546 94),Z2634,Z3936⟩⟩,⟨⟨⟨Z173,Z4070,Z173,Z173⟩,Z963,(R u98 Z1948 98),(R u61 (R u57 Z2930 57) 61)⟩,⟨Z389,Z1190,(R u98 Z2160 98),Z3465⟩,⟨Z610,Z1399,Z2329,Z3794⟩,⟨Z793,(R u98 Z1736 98),Z2680,(R Z3960 u62 62)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4106,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1008 82),Z2013,(R u127 Z3062 127)⟩,⟨(R u65 Z446 65),Z1223,Z2211,Z3575⟩,⟨(R u109 (R u93 Z654 93) 109),Z1432,Z2370,Z3864⟩,⟨Z816,Z1781,(R u117 Z2742 117),Z3981⟩⟩,⟨⟨⟨Z316,Z4137,Z316,Z316⟩,(R u18 Z1082 18),Z2045,(R Z3120 u128 128)⟩,⟨Z529,(R u93 Z1267 93),Z2240,Z3641⟩,⟨Z724,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2486 u111 111) u128 128),Z3912⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),Z2794,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4016 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z901 82),(R u98 Z1837 98),(R u127 Z2841 127)⟩,⟨⟨Z330,Z4145,Z330,Z330⟩,(R u82 Z1109 82),Z2053,(R u94 Z3222 94)⟩,⟨Z542,(R u82 Z1323 82),Z2253,Z3670⟩,⟨(R (R Z749 u31 31) u47 47),(R u94 (R u93 Z1532 93) 94),(R u98 (R u82 Z2577 82) 98),Z3919⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z940,(R u34 Z1910 34),Z2904⟩,⟨Z349,Z1171,(R u109 Z2097 109),Z3351⟩,⟨Z562,Z1381,Z2273,Z3760⟩,⟨Z782,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2643,Z3943⟩⟩,⟨⟨⟨Z186,Z4077,Z186,Z186⟩,Z969,(R (R Z1982 u47 47) u55 55),(R u57 Z2969 57)⟩,⟨Z403,Z1200,(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨Z617,Z1407,(R u109 Z2357 109),Z3826⟩,⟨Z804,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2692,Z3966⟩⟩,⟨⟨⟨Z275,(R Z4113 u62 62),Z275,Z275⟩,Z1021,Z2020,(R (R Z3092 u59 59) u64 64)⟩,⟨Z455,Z1228,(R Z2219 u111 111),Z3614⟩,⟨(R u109 (R u93 Z660 93) 109),Z1439,Z2435,Z3896⟩,⟨Z822,Z1792,(R (R u117 Z2751 117) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z907 82),(R u98 Z1841 98),(R u127 Z2849 127)⟩,⟨⟨Z334,(R Z4152 u62 62),Z334,Z334⟩,(R u94 (R u82 Z1119 82) 94),Z2057,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨Z546,(R u94 (R u82 Z1331 82) 94),Z2257,Z3686⟩,⟨Z755,(R u94 (R u93 Z1536 93) 94),Z2594,Z3925⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,Z950,(R u34 Z1923 34),(R Z2910 u128 128)⟩,⟨Z353,(R Z1179 u95 95),(R u34 Z2135 34),Z3397⟩,⟨Z574,(R Z1389 u95 95),(R u109 Z2311 109),Z3764⟩,⟨Z786,(R (R Z1657 u95 95) u128 128),Z2652,Z3949⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4085,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z983 18),Z1997,Z3010⟩,⟨(R u1 Z411 1),Z1212,Z2198,Z3524⟩,⟨(R (R Z643 u29 29) u45 45),Z1424,(R u109 Z2362 109),Z3831⟩,⟨Z808,Z1764,Z2697,Z3972⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,(R u117 Z1053 117),Z2031,Z3100⟩,⟨(R Z510 u66 66),Z1232,Z2224,Z3619⟩,⟨Z680,Z1443,(R (R Z2459 u47 47) u64 64),Z3901⟩,⟨Z826,(R Z1798 u97 97),(R u117 Z2781 117),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4027,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z914 82),(R u109 Z1880 109),Z2878⟩,⟨⟨Z341,Z4163,Z341,Z341⟩,Z1135,Z2061,Z3325⟩,⟨Z551,(R (R Z1363 u31 31) u59 59),Z2262,Z3721⟩,⟨(R (R Z774 u95 95) u111 111),(R u94 Z1541 94),(R (R Z2620 u55 55) u59 59),Z3931⟩⟩,⟨⟨⟨Z139,Z4065,Z139,Z139⟩,Z960,(R u98 Z1942 98),(R u61 (R u57 Z2919 57) 61)⟩,⟨Z384,Z1184,(R u98 Z2152 98),Z3460⟩,⟨Z595,Z1394,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3791⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),Z2670,Z3955⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4101 u62 62),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z999 82),(R Z2009 u111 111),(R u127 Z3050 127)⟩,⟨(R u65 Z440 65),Z1217,Z2205,Z3542⟩,⟨(R u109 Z648 109),Z1428,Z2367,Z3858⟩,⟨Z812,Z1777,(R u117 Z2733 117),Z3977⟩⟩,⟨⟨⟨Z310,Z4133,Z310,Z310⟩,(R u117 Z1065 117),Z2042,Z3117⟩,⟨Z522,(R u57 Z1239 57),Z2231,Z3635⟩,⟨(R u94 Z716 94),(R u94 (R u93 Z1479 93) 94),(R (R Z2482 u111 111) u128 128),Z3907⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R u117 Z2788 117),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4033 u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,Z934,(R u109 Z1893 109),(R (R Z2884 u55 55) u64 64)⟩,⟨Z345,(R (R Z1154 u31 31) u55 55),(R u57 Z2067 57),Z3335⟩,⟨Z557,Z1369,Z2268,Z3729⟩,⟨Z778,(R u94 Z1552 94),Z2635,Z3938⟩⟩,⟨⟨⟨Z174,Z4071,Z174,Z174⟩,Z964,(R u98 Z1949 98),(R u61 (R u57 Z2931 57) 61)⟩,⟨Z399,Z1191,(R u98 Z2161 98),Z3467⟩,⟨Z613,Z1400,Z2342,Z3799⟩,⟨Z794,(R u98 Z1737 98),Z2681,Z3961⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1009 82),Z2014,(R u127 Z3063 127)⟩,⟨(R u65 Z447 65),Z1224,Z2212,Z3577⟩,⟨(R u93 Z656 93),Z1433,Z2371,Z3866⟩,⟨Z818,Z1782,(R u117 Z2745 117),Z3982⟩⟩,⟨⟨⟨Z318,Z4139,Z318,Z318⟩,(R u18 Z1083 18),Z2046,(R Z3122 u128 128)⟩,⟨Z530,(R u93 Z1273 93),Z2242,Z3642⟩,⟨(R Z745 u31 31),(R u94 (R u93 Z1527 93) 94),(R Z2487 u128 128),Z3914⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),Z2805,Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
