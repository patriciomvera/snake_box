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
private def s2067173 : Store4 := (node (node (node (node (node (lf 90119) (lf 106114751783057) (lf 66528037642281) (lf 11677728814)) (node (lf 95667176464518) (lf 136902151184567) (lf 136904768684216) (lf 15435874400)) (node (lf 12550627475) (lf 5436416009) (lf 3457359) (lf 12550627475)) (node (lf 6715398561535624495238) (lf 14564368533) (lf 12483493912) (lf 6715398561535624495238))) (node (node (lf 11208302727) (lf 1466419) (lf 15839543466) (lf 131953610063926)) (node (lf 12013707411) (lf 102816351084699) (lf 3547567) (lf 12013707411)) (node (lf 18144022437905) (lf 1679563) (lf 3514795) (lf 18144022437905)) (node (lf 8560118009301034123400) (lf 66526963769369) (lf 10469531676) (lf 8560118009301034123400))) (node (node (lf 2885902347) (lf 1515701) (lf 9298240007367613317292) (lf 12885606464)) (node (lf 47830836371475) (lf 16980025501) (lf 3195173) (lf 47830836371475)) (node (lf 106113677893777) (lf 43435743043599) (lf 3375481) (lf 106113677893777)) (node (lf 1450157) (lf 16980353237) (lf 786462) (lf 1450157))) (node (node (lf 95118293082253) (lf 100617260679318) (lf 2007157) (lf 704590)) (node (lf 119309428072601) (lf 811075) (lf 3473729) (lf 119309428072601)) (node (lf 1876141) (lf 131955422757064) (lf 100065222246416) (lf 1876141)) (node (lf 96218677297294) (lf 860261) (lf 704547) (lf 96218677297294)))) (node (node (node (lf 1335431) (lf 132504104607917) (lf 132506789404841) (lf 131953073193006)) (node (lf 114909770817679) (lf 106115288703129) (lf 16980484317) (lf 15436914790)) (node (lf 10478164982626875817996) (lf 14027399367) (lf 3424599) (lf 10478164982626875817996)) (node (lf 3825606697) (lf 1540279456911474758) (lf 10201251864) (lf 3825606697))) (node (node (lf 11208417415) (lf 102816485367955) (lf 1941613) (lf 1523779)) (node (lf 12013756563) (lf 12953542813) (lf 3490073) (lf 12013756563)) (node (lf 53328528793617) (lf 6241755211) (lf 3457383) (lf 53328528793617)) (node (lf 102815948431499) (lf 119311240331416) (lf 15369207836) (lf 102815948431499))) (node (node (lf 11476787339) (lf 31339772698647) (lf 1657386792527921200) (lf 126456722931776)) (node (lf 100615582834835) (lf 1135012671294636188) (lf 3457327) (lf 100615582834835)) (node (lf 105563922071696) (lf 1504246261309030414) (lf 3506553) (lf 105563922071696)) (node (lf 15906218125) (lf 16980353181) (lf 16643981342) (lf 15906218125))) (node (node (lf 25840603766799) (lf 35737953558553) (lf 1117027413064843444) (lf 15435874382)) (node (lf 7969822186296669536392) (lf 1876169) (lf 3178821) (lf 7969822186296669536392)) (node (lf 30239724199943) (lf 1728595) (lf 9664315408) (lf 30239724199943)) (node (lf 35737416622097) (lf 2007269) (lf 15436374118) (lf 35737416622097)))) (node (node (node (lf 89070240874630) (lf 132503030800529) (lf 136905372803241) (lf 105565330604086)) (node (lf 7674566190327676371080) (lf 136902151184553) (lf 3227907) (lf 2064485)) (node (lf 1288047087694594070) (lf 14564335817) (lf 3211609) (lf 1288047087694594070)) (node (lf 11342766217) (lf 1777753) (lf 131951596797976) (lf 11342766217))) (node (node (lf 9740205152083657170950) (lf 819754100241744018) (lf 16175177933) (lf 1523813)) (node (lf 99516339658901) (lf 12550774941) (lf 3391773) (lf 99516339658901)) (node (lf 35736342732817) (lf 100344827939109294114947084) (lf 3244397) (lf 35736342732817)) (node (lf 11745452171) (lf 1728715) (lf 1335326) (lf 11745452171))) (node (node (lf 13624500363) (lf 1396146124410372118) (lf 132506990739632) (lf 639043)) (node (lf 1253401) (lf 175926222913568) (lf 3375413) (lf 1253401)) (node (lf 1466531) (lf 53331750412361) (lf 3416479) (lf 1466531)) (node (lf 1360113478899417102) (lf 53332555735073) (lf 12214255651) (lf 1360113478899417102))) (node (node (lf 43432789794827) (lf 66524816023605) (lf 1693419988130267192) (lf 786518)) (node (lf 17044376608787) (lf 125358554317000) (lf 3342661) (lf 17044376608787)) (node (lf 127005338443943) (lf 1744981) (lf 131951059927056) (lf 127005338443943)) (node (lf 62126769446929) (lf 128108608643239) (lf 2064419) (lf 62126769446929)))) (node (node (node (lf 2617368583) (lf 8855234388183685070992) (lf 9150666052578913616040) (lf 12214599734)) (node (lf 7674638256168252833928) (lf 9150449853405299277976) (lf 3350935) (lf 16913317990)) (node (lf 18144022470681) (lf 14564270217) (lf 3408225) (lf 18144022470681)) (node (lf 15637815465) (lf 53332287348761) (lf 95667980976156) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 12416622771) (lf 15906480301) (lf 16644522104)) (node (lf 17044108140563) (lf 16980123829) (lf 3473695) (lf 17044108140563)) (node (lf 53330676293657) (lf 15906480269) (lf 3482023) (lf 53330676293657)) (node (lf 7315267629) (lf 1810525) (lf 12885426206) (lf 7315267629))) (node (node (lf 95117487743115) (lf 100617327796375) (lf 958515) (lf 15435874371)) (node (lf 88520954929289) (lf 106115221553312) (lf 3522871) (lf 88520954929289)) (node (lf 1417385) (lf 53331750363153) (lf 9663922192) (lf 1417385)) (node (lf 96768768688294) (lf 1585320401054597152) (lf 12885426211) (lf 96768768688294))) (node (node (lf 96216999387275) (lf 101717107974297) (lf 136905641107641) (lf 16107044950)) (node (lf 10537361555) (lf 47834057990151) (lf 3342667) (lf 10537361555)) (node (lf 100617059360903) (lf 14564368595) (lf 10200793112) (lf 100617059360903)) (node (lf 132503030849709) (lf 127558852591782) (lf 105564793733166) (lf 132503030849709))))) (node (node (node (node (lf 9518817198302440800262) (lf 132504104607919) (lf 108807456308923179341512744) (lf 11677769774)) (node (lf 1187857) (lf 101717107875993) (lf 139104664527069) (lf 16107044960)) (node (lf 12550627467) (lf 7047159881) (lf 3490127) (lf 12550627467)) (node (lf 8486285992611741450374) (lf 16443482325) (lf 105563317338136) (lf 8486285992611741450374))) (node (node (lf 10134610055) (lf 3691405331) (lf 15839346858) (lf 136351656640566)) (node (lf 10403111059) (lf 102816283967642) (lf 3326217) (lf 10403111059)) (node (lf 35736342749209) (lf 13758980235) (lf 3539297) (lf 35736342749209)) (node (lf 1400875) (lf 103972048106303450790821912) (lf 10469621788) (lf 1400875))) (node (node (lf 9597722763) (lf 16443187381) (lf 1974385) (lf 12885688384)) (node (lf 30238650327047) (lf 16979959965) (lf 3309861) (lf 30238650327047)) (node (lf 106113677861009) (lf 1504246261309063238) (lf 3424633) (lf 106113677861009)) (node (lf 11879686285) (lf 14832803997) (lf 1875998) (lf 11879686285))) (node (node (lf 112710479126669) (lf 1515577) (lf 139104933028053) (lf 786510)) (node (lf 6789122479188201341064) (lf 11953940565911115726914) (lf 3506497) (lf 6789122479188201341064)) (node (lf 1876149) (lf 114912656949392) (lf 12483428368) (lf 1876149)) (node (lf 1450033) (lf 1876195) (lf 1335382) (lf 1450033)))) (node (node (node (lf 1204363) (lf 132503030833297) (lf 136904835915977) (lf 136351119769646)) (node (lf 114910844559503) (lf 136902151184565) (lf 139104597410012) (lf 16107044965)) (node (lf 14832378013) (lf 14564270279) (lf 3473751) (lf 14832378013)) (node (lf 7046897705) (lf 1540279456911474710) (lf 10201333784) (lf 7046897705))) (node (node (lf 13355901063) (lf 102816619585683) (lf 62129722466349) (lf 1523790)) (node (lf 14161436819) (lf 16980123835) (lf 3522841) (lf 14161436819)) (node (lf 53330676293663) (lf 7315497035) (lf 3506535) (lf 53330676293663)) (node (lf 12550774955) (lf 1810643) (lf 131951865233436) (lf 12550774955))) (node (node (lf 13624270987) (lf 1396146674501828646) (lf 1657386792527724592) (lf 131954281152576)) (node (lf 100615582834823) (lf 1581121) (lf 3506479) (lf 100615582834823)) (node (lf 352291) (lf 1504245711217672206) (lf 3539321) (lf 352291)) (node (lf 1433647) (lf 139103053652125) (lf 2064414) (lf 1433647))) (node (node (lf 43432789811215) (lf 66524816023607) (lf 1135041811574325428) (lf 16107044942)) (node (lf 7969822190145161576584) (lf 1745101) (lf 3195205) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 5839167571) (lf 9664380944) (lf 56628540203047)) (node (lf 62126769446959) (lf 1892455) (lf 16107044899) (lf 62126769446959)))) (node (node (node (lf 1105927) (lf 132504104607889) (lf 136904835670185) (lf 12214362166)) (node (lf 7674638247921714299016) (lf 136902151184537) (lf 3260675) (lf 2064613)) (node (lf 1288047087694594062) (lf 15638077641) (lf 3244381) (lf 1288047087694594062)) (node (lf 15637749927) (lf 53332287348821) (lf 136349643374616) (lf 15637749927))) (node (node (lf 84122371432583) (lf 837768498751226002) (lf 16175177901) (lf 1876154)) (node (lf 117108525703317) (lf 16980074669) (lf 3359007) (lf 117108525703317)) (node (lf 53328528777233) (lf 14027432139) (lf 3285391) (lf 53328528777233)) (node (lf 12550758539) (lf 1728667) (lf 11677319198) (lf 12550758539))) (node (node (lf 7453250302387237781643) (lf 101717107957927) (lf 132506990543024) (lf 704579)) (node (lf 84628054252200188107210772) (lf 1441187618644951072) (lf 3359031) (lf 84628054252200188107210772)) (node (lf 1859747) (lf 62128917192783) (lf 3383707) (lf 1859747)) (node (lf 1360113478899384334) (lf 1585320401323098192) (lf 12215148598) (lf 1360113478899384334))) (node (node (lf 25840603750407) (lf 66524279119897) (lf 1693419988130136120) (lf 827478)) (node (lf 17044376608779) (lf 1630279) (lf 3162439) (lf 17044376608779)) (node (lf 100616656707719) (lf 6241820755) (lf 136349106503696) (lf 100616656707719)) (node (lf 91882494582086001678942224) (lf 127558852821190) (lf 2064547) (lf 91882494582086001678942224)))) (node (node (node (lf 4764852231) (lf 8855301943827497320592) (lf 15906660555) (lf 12214640694)) (node (lf 1812111379) (lf 12550824107) (lf 3449251) (lf 136355548954736)) (node (lf 18144022470673) (lf 15638012041) (lf 3440993) (lf 18144022470673)) (node (lf 12416524425) (lf 66526426882073) (lf 100066027552796) (lf 12416524425))) (node (node (lf 2885787659) (lf 1482931) (lf 139104396091597) (lf 2064570)) (node (lf 30238650343447) (lf 12953428125) (lf 3490079) (lf 30238650343447)) (node (lf 53330676293649) (lf 8707854109071898132620) (lf 3506545) (lf 53330676293649)) (node (lf 11879686315) (lf 53332555767837) (lf 548894) (lf 11879686315))) (node (node (lf 112709673787531) (lf 101167352135846) (lf 7852417075) (lf 16107044931)) (node (lf 101715631349911) (lf 581699) (lf 3350935) (lf 101715631349911)) (node (lf 1482921) (lf 62128917192721) (lf 9663963152) (lf 1482921)) (node (lf 792729753094504590) (lf 1859683) (lf 12886237248) (lf 792729753094504590))) (node (node (lf 96216999387271) (lf 136901614297269) (lf 136905574121688) (lf 16643981398)) (node (lf 102814874558603) (lf 98531217821732469624815622) (lf 3391821) (lf 102814874558603)) (node (lf 127005875364007) (lf 16443416787) (lf 10939990040) (lf 127005875364007)) (node (lf 106114751783081) (lf 127008761233574) (lf 11677491246) (lf 106114751783081))))) (node (node (node (node (lf 1138823) (lf 132503030849681) (lf 136905372803303) (lf 15369355310)) (node (lf 82209907429036952849072140) (lf 136901614297257) (lf 16980549869) (lf 16643981408)) (node (lf 1286173) (lf 5973286921) (lf 3539279) (lf 1286173)) (node (lf 8486322021408760414342) (lf 16443416725) (lf 10201096216) (lf 8486322021408760414342))) (node (node (lf 11208351879) (lf 102816619602099) (lf 129757540335786) (lf 16912924726)) (node (lf 12013723795) (lf 12953542837) (lf 3457297) (lf 12013723795)) (node (lf 53328528793625) (lf 13758980235) (lf 3359079) (lf 53328528793625)) (node (lf 102816082665643) (lf 136903762026649) (lf 10469687324) (lf 102816082665643))) (node (node (lf 11476770955) (lf 2007221) (lf 62129454063665) (lf 12885729344)) (node (lf 47830836371463) (lf 864793395117523100) (lf 3326245) (lf 47830836371463)) (node (lf 88521156264080) (lf 12322785372643846045710) (lf 3449251) (lf 88521156264080)) (node (lf 15906250925) (lf 16980353229) (lf 15435874334) (lf 15906250925))) (node (node (lf 918828892453707914) (lf 35737953558581) (lf 139104933028021) (lf 827470)) (node (lf 7969714099905612644488) (lf 1679561) (lf 3522881) (lf 7969714099905612644488)) (node (lf 1026919682631073954) (lf 131955422757008) (lf 105562780467216) (lf 1026919682631073954)) (node (lf 35737416622125) (lf 1908965) (lf 1335392) (lf 35737416622125)))) (node (node (node (lf 1335435) (lf 106114751733905) (lf 136904835915945) (lf 16912859182)) (node (lf 114909770817677) (lf 136901614280857) (lf 3162371) (lf 16108003440)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 3490135) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 1540279456911376406) (lf 15369175064) (lf 11879653543))) (node (node (lf 13356032135) (lf 6863008549520194945170) (lf 1639370194458083372) (lf 1523798)) (node (lf 29139004497941) (lf 12550840477) (lf 3244315) (lf 29139004497941)) (node (lf 35736342732825) (lf 6241787981) (lf 3178857) (lf 35736342732825)) (node (lf 102816082649227) (lf 1810635) (lf 136349911810076) (lf 102816082649227))) (node (node (lf 11476885643) (lf 1396146674501828630) (lf 1657386792259289136) (lf 136352327729216)) (node (lf 83573018345606) (lf 175926222979120) (lf 3522863) (lf 83573018345606)) (node (lf 1368227) (lf 1712209) (lf 3187075) (lf 1368227)) (node (lf 26941189316623) (lf 1135028616360984732) (lf 11677319203) (lf 26941189316623))) (node (node (lf 43433863553039) (lf 66524279136281) (lf 2039929) (lf 16643981390)) (node (lf 7969822190145161560200) (lf 1876173) (lf 3227973) (lf 7969822190145161560200)) (node (lf 100617059377319) (lf 5839151123) (lf 9664462864) (lf 100617059377319)) (node (lf 62125695688721) (lf 1612345848116068390) (lf 16107462768) (lf 62125695688721)))) (node (node (node (lf 4764803079) (lf 7084346957107568115856) (lf 8855486620552901755048) (lf 12214452278)) (node (lf 7674638256168252850316) (lf 136901614182553) (lf 3293443) (lf 131956831289446)) (node (lf 1288047087694561294) (lf 14027399305) (lf 3318163) (lf 1288047087694561294)) (node (lf 12416589993) (lf 53332287348809) (lf 16912678936) (lf 12416589993))) (node (node (lf 92919001391241) (lf 1482805) (lf 16980484301) (lf 15436562534)) (node (lf 954862087519248530) (lf 16980074653) (lf 3408159) (lf 954862087519248530)) (node (lf 53330676293661) (lf 15906480331) (lf 3375473) (lf 53330676293661)) (node (lf 6862972516324592599178) (lf 1663131) (lf 12214255646) (lf 6862972516324592599178))) (node (node (lf 42334217805837) (lf 101717107957911) (lf 132506722107568) (lf 786499)) (node (lf 84628054252200188107210760) (lf 12953526449) (lf 3424567) (lf 84628054252200188107210760)) (node (lf 10773348927599370633250) (lf 53331750412305) (lf 83572547584016) (lf 10773348927599370633250)) (node (lf 1360112928808026126) (lf 1585320401323098144) (lf 1523747) (lf 1360112928808026126))) (node (node (lf 43432789794823) (lf 66524816023577) (lf 1693419987324829752) (lf 1876054)) (node (lf 1270030489893355530) (lf 47834058006599) (lf 3457353) (lf 1270030489893355530)) (node (lf 127005875314855) (lf 7852499029) (lf 16912613392) (lf 127005875314855)) (node (lf 106114751783085) (lf 127558852821158) (lf 100067235512366) (lf 106114751783085)))) (node (node (node (lf 2617434119) (lf 8855301943827497287824) (lf 15906660523) (lf 15369420854)) (node (lf 1812127763) (lf 12550824091) (lf 3482023) (lf 16913399920)) (node (lf 35736342749213) (lf 1663051) (lf 3473761) (lf 35736342749213)) (node (lf 15637881001) (lf 66526963769429) (lf 12483526684) (lf 15637881001))) (node (node (lf 1812062219) (lf 12148170901) (lf 139104396091565) (lf 12885450816)) (node (lf 47830836387863) (lf 16980123821) (lf 3522847) (lf 47830836387863)) (node (lf 88521223381137) (lf 44535523139655) (lf 3359091) (lf 88521223381137)) (node (lf 1417387) (lf 53332555702301) (lf 639006) (lf 1417387))) (node (node (lf 112710479093899) (lf 101167352135830) (lf 679987) (lf 16643981379)) (node (lf 119307817394327) (lf 614467) (lf 3375425) (lf 119307817394327)) (node (lf 1876137) (lf 132505178579089) (lf 10939924496) (lf 1876137)) (node (lf 96768768688270) (lf 126459139874978) (lf 639011) (lf 96768768688270))) (node (node (lf 79174434898054) (lf 106115288719529) (lf 136905574121656) (lf 2064470)) (node (lf 10537361547) (lf 13423403142) (lf 3359055) (lf 10537361547)) (node (lf 127005338427527) (lf 14832836821) (lf 95667712540696) (lf 127005338427527)) (node (lf 97318524493969) (lf 1908841) (lf 11677581358) (lf 97318524493969))))) (node (node (node (node (lf 1204359) (lf 106114751766673) (lf 132506789404873) (lf 126455514972206)) (node (lf 82209907429036952849072136) (lf 136901614297241) (lf 16980549853) (lf 2064480)) (node (lf 51129237069837) (lf 99135754527527676485877768) (lf 3359063) (lf 51129237069837)) (node (lf 1384489) (lf 48934106488855) (lf 10201186328) (lf 1384489))) (node (node (lf 13355835527) (lf 100617462112403) (lf 15168258218) (lf 12886425664)) (node (lf 14161207443) (lf 12953542829) (lf 3490065) (lf 14161207443)) (node (lf 35736342749201) (lf 1663115) (lf 3424615) (lf 35736342749201)) (node (lf 11745468587) (lf 136903761928345) (lf 10469769244) (lf 11745468587))) (node (node (lf 10403045515) (lf 1499191) (lf 1657386792527921232) (lf 15369502784)) (node (lf 47832447049751) (lf 1135009372759752860) (lf 3359023) (lf 47832447049751)) (node (lf 105563922071704) (lf 1504246261309063182) (lf 3473785) (lf 105563922071704)) (node (lf 1941677) (lf 14832738461) (lf 16107044894) (lf 1941677))) (node (node (lf 1171471) (lf 35737953558569) (lf 139104664330421) (lf 1876046)) (node (lf 7969822190145161576596) (lf 1745097) (lf 3547567) (lf 7969822190145161576596)) (node (lf 1368103) (lf 131955422724240) (lf 9664225296) (lf 1368103)) (node (lf 35737416622121) (lf 1941733) (lf 1876003) (lf 35737416622121)))) (node (node (node (lf 1335443) (lf 132504104607913) (lf 136905372803273) (lf 12483739702)) (node (lf 6493974569610265067656) (lf 106115288604825) (lf 3187075) (lf 16644874360)) (node (lf 17044242358287) (lf 13490512009) (lf 3539287) (lf 17044242358287)) (node (lf 12416524455) (lf 1540278906820018198) (lf 126454038577176) (lf 12416524455))) (node (node (lf 1122313) (lf 837769598330101922) (lf 16980517101) (lf 1523808)) (node (lf 86321931657363) (lf 16980074677) (lf 3277083) (lf 86321931657363)) (node (lf 53328528777241) (lf 7315628109) (lf 3211625) (lf 53328528777241)) (node (lf 12550791339) (lf 1810587) (lf 16912711708) (lf 12550791339))) (node (node (lf 13624369291) (lf 1396146674501730326) (lf 132506990739664) (lf 16913006656)) (node (lf 100065692762246) (lf 175926222979104) (lf 3211569) (lf 100065692762246)) (node (lf 1400995) (lf 53331750412365) (lf 3219847) (lf 1400995)) (node (lf 1360113478899417126) (lf 53332555800609) (lf 11678277678) (lf 1360113478899417126))) (node (node (lf 25840603750411) (lf 35737953542169) (lf 1693419988130267224) (lf 2064462)) (node (lf 1269787) (lf 1876181) (lf 3293509) (lf 1269787)) (node (lf 96218610196615) (lf 14228807826) (lf 15369109520) (lf 96218610196615)) (node (lf 62125695639569) (lf 1612345298024710182) (lf 16644333688) (lf 62125695639569)))) (node (node (node (lf 1543626759) (lf 8855301943827497320616) (lf 9150634525732254580904) (lf 12214517814)) (node (lf 7674638256168252850312) (lf 9150449853405433594024) (lf 3326211) (lf 136354877866086)) (node (lf 1318945) (lf 15638143177) (lf 3375457) (lf 1318945)) (node (lf 11879653513) (lf 66526963769431) (lf 10469228572) (lf 11879653513))) (node (node (lf 110511187435657) (lf 11363716797751741530132) (lf 16980484269) (lf 16107651184)) (node (lf 1237015) (lf 12953493661) (lf 3440927) (lf 1237015)) (node (lf 53328528744465) (lf 14832771277) (lf 3457393) (lf 53328528744465)) (node (lf 1417261) (lf 120960373571738) (lf 1523742) (lf 1417261))) (node (node (lf 86321394720907) (lf 101717107859607) (lf 958547) (lf 1876035)) (node (lf 119307280507029) (lf 12953460897) (lf 3506487) (lf 119307280507029)) (node (lf 1384611) (lf 62127843434513) (lf 85771570872336) (lf 1384611)) (node (lf 97318524477583) (lf 1585320401323032608) (lf 1523875) (lf 97318524477583))) (node (node (lf 43433863667727) (lf 106115288719541) (lf 136905641238713) (lf 15435874390)) (node (lf 102814874558611) (lf 56630687948871) (lf 3162443) (lf 102814874558611)) (node (lf 127004935774343) (lf 6241820693) (lf 85772107743256) (lf 127004935774343)) (node (lf 97318524526737) (lf 1044962122311188646) (lf 12483674158) (lf 97318524526737)))) (node (node (node (lf 10134560903) (lf 8855301943827363070096) (lf 15839543498) (lf 126456051843126)) (node (lf 10134659219) (lf 12550758555) (lf 3514795) (lf 16913465464)) (node (lf 53328528793629) (lf 1486229663507824650) (lf 3490145) (lf 53328528793629)) (node (lf 15637749897) (lf 66526963769417) (lf 105563585773596) (lf 15637749897))) (node (node (lf 5033287691) (lf 16443154611) (lf 132507057627309) (lf 12885540928)) (node (lf 47832447000599) (lf 16980123805) (lf 3178789) (lf 47832447000599)) (node (lf 106113677893785) (lf 44535523106831) (lf 3252619) (lf 106113677893785)) (node (lf 15906218155) (lf 1567303803253391388) (lf 704542) (lf 15906218155))) (node (node (lf 112711552835723) (lf 101167352037526) (lf 1666395640378834994) (lf 2064451)) (node (lf 119307280507017) (lf 680003) (lf 3440961) (lf 119307280507017)) (node (lf 1482925) (lf 132505178546321) (lf 95667175669776) (lf 1482925)) (node (lf 96768768655502) (lf 1876069) (lf 1335374) (lf 96768768655502))) (node (node (lf 95667176464522) (lf 106115288719513) (lf 136905573990584) (lf 1876064)) (node (lf 12550643867) (lf 5973286983) (lf 3440975) (lf 12550643867)) (node (lf 127005875298439) (lf 16443449557) (lf 100065759117336) (lf 127005875298439)) (node (lf 132503030849705) (lf 66528037642343) (lf 11677646894) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a860f681f10bf1 0x1a842af81eb0ac9 0x1a8e1a983428d43 0x1492352c31105e1) (w 0x154c25945258aa6 0x444353c4dd0967 0x1a041ff86848d53 0x1ab62a984dc8d57)) (q (w 0x1392357c6a705a1 0x127c27144e58942 0x150a358c4bb05a6 0x1ad626f86b38a8a) (w 0x146a35bc553098d 0xf642a1c5430a8a 0xf6235dc4730d73 0xffc23746bd8256))) (q (q (w 0x1b0625985168d7f 0x154c2a046c3822a 0x1b1e2a985168d8b 0x1b262e3835b0ab1) (w 0x131a294c49d0a51 0x1b1426944c78d5a 0x1b1619986a48d5b 0x12f229ac5530a69)) (q (w 0x14fc29844bd8942 0x10b6171842d09da 0x782253c521094d 0x5e412f4531835e) (w 0x7ac16946cb8196 0x132429c84b88d9b 0x16cc0d785b68d9f 0x4ac093856c8da3)))) (q (q (q (w 0x1b56135824a8da7 0x10cc0ee804b0845 0xb3a36bc1a703f2 0x2ec08a46d989ba) (w 0x10bc22746db824a 0x1b7e217841e8dbb 0x1a9e16886a70229 0x1b8632782a90c75)) (q (w 0x189a371c28902c9 0x1b9637082bf056a 0x147a373c5e30021 0x1bae27186e98a42) (w 0x140a376c5390a01 0x1bbe26585038a42 0xf5a26ac49b09a9 0xad434346f18d82))) (q (q (w 0x17cc00846f38c5e 0x176e2ed80108deb 0x422f2c5e50021 0x126427845d78bae) (w 0x1b8a37bc4c505c6 0x5ec0ec46e3851e 0x132624e84c88df3 0x11ca37dc55309a5)) (q (w 0x1bec26e46b58d6a 0xf9c1f4848a8dfb 0x1c062a285088dff 0x1c161c68703896e) (w 0x1504283c5530a0d 0x1c2626a84b68e0f 0x13322e9c5d30021 0x1c0427f44a18942))))) (q (q (q (q (w 0x19ea266c349071a 0x13fe320861704d6 0xbc2385c17b04c1 0xe5c311470d878a) (w 0x145a387c6190c2e 0x127c25d47118a0e 0x190c1358684893f 0x7ec0b244bb8c32)) (q (w 0x19d42f185ff054a 0x1b8a389c1c10c5a 0xa9c15586930be6 0x19d42f181648e2b) (w 0x1c5e27482e28bc7 0x17ce34985f302c9 0x12660aa84990989 0x762262c6eb05a1))) (q (q (w 0x6bc2114719835e 0x1c762a984fc8e37 0x1c861a4871f8a2e 0x1c8e34c84050d39) (w 0x452392c6ed0971 0x170c33a87278e0a 0x16fc26685bc8e53 0x1cae0bd83f8899b)) (q (w 0x452396c17b03c1 0xd2433046b18d62 0x12742848501071a 0x45425b84b90936) (w 0x173c008449b899a 0x14062ef8010899b 0x772284c23d0169 0x1b3c08a45df835a)))) (q (q (q (w 0x5340c1472f83a6 0x114418984168307 0x7ec0ef473188a6 0xfa423e473382da) (w 0x8ac12e473587ca 0xc5c22a47378192 0x127429b47398622 0x17fc1cb860a8e77)) (q (w 0x6f40e384228e7b 0x1d060f482d28e7f 0xb1a29ec5530a79 0x153424645538482) (w 0x1d161d084728e87 0xb423a3c1e308a5 0xa3a4c1d1098e 0x11d2246c48f091a))) (q (q (w 0x164a247c24f0d5a 0x17e2356c26904d6 0x1d123a5c5f504d6 0xf8c1ee474584da) (w 0x13c21343dd82a6 0x12c213404d809a 0x9ac169404f8092 0x1d3e21784208e9b)) (q (w 0x138227ec53509f9 0x122a24ec537093a 0x9ac2dc4535885e 0x1c361e0870c8a6f) (w 0xb3c37ec6fd0499 0x1d4e122848a8ea3 0x1d560de81c103b9 0x113a1bdc37b06dd)))))) (q (q (q (q (q (w 0x153427b4757880e 0x1d6622a864a89ef 0x1d6e30481e90ae1 0x1d6a3aec1cb03d6) (w 0x9b4326475b8d42 0x149e2a285268ebf 0x113c2298199082d 0xdfc18c82f0882f)) (q (w 0x1204121846a8a8b 0xe6c239424388f6 0x8740ac821a8ec3 0x87611082a28437) (w 0x11ec23f819d0829 0x1d960cc84808ec7 0xb622bdc57b0021 0x1d0c27447678482))) (q (q (w 0x42274c2e30006 0x1bdc0aa415782ae 0x1d0e1bf848a8def 0xf523b4c30b05f9) (w 0xd6c1ec476b898a 0x14ee290853a8edb 0x11fa3b7c39907a9 0x4423b8c47b033a)) (q (w 0x89c12e4773817a 0xc4c18483f8844f 0x1dde0e3848a8eeb 0x1de612687090229) (w 0x114235ac6b5059d 0x101422a477b841e 0xe3438883d88efb 0x1e061fe84548eff)))) (q (q (q (w 0x9d4169847503c6 0x1e1636083d88f07 0x1e1e03583550226 0xffc1d086b908e9) (w 0x2f41cc87048d73 0x10d420f47898ee6 0x147e29d851e8f17 0x14ee1ec871f0685)) (q (w 0x1e361c587030229 0x111a3c7c7850221 0x1c14088479186a6 0x1e561a883d88f27) (w 0x97a3cbc2b50b31 0xb8a3ccc1730506 0x1e6e1a784f189e2 0x134a3cec3db084d))) (q (q (w 0x4e43bf44d38d8e 0x148428646c7817e 0x1b8e37182d88a1b 0x111a26cc4e709b1) (w 0x1e7e1a986a309fa 0x60a3d0c4d904a1 0x1e8e12d825d0052 0x97a3d2c0c70221)) (q (w 0x84c37147a7832a 0x4942fc855f0afa 0x173c08b812b0252 0x5d41fa45cf8c0a) (w 0x13b417146e3881a 0xfd401682fc89db 0x101423d47a987e6 0x1eb60c984148f57))))) (q (q (q (q (w 0x1ebe1c6871107a5 0x10b2277c4ef05c5 0x150c237442d8372 0x1ece39083d88f63) (w 0x157a3dac2d10bf1 0x4ac09485f90426 0x1ee615e85f88f6f 0x18323ddc0c70499)) (q (w 0x56439847bd8916 0x173e30285cf0f6e 0x1efe14d81bd0369 0xd223e0c405089d) (w 0x9a416947c385e6 0x974014825a8f8b 0x1f26140847e8f8f 0x8ca284c0a10a11))) (q (q (w 0x5340c0423382a2 0x11a61f484688303 0x8c2235c3e908d5 0x53c0da423182a2) (w 0x6160a68184836b 0x8b2117c151045d 0xf9420a422d82a2 0x10661f28418882b)) (q (w 0x1d6a220c3e70881 0xfa42a2475b8596 0x1efe0a887be8a8b 0xbea1f0c3e10805) (w 0xb7418f42fb85b6 0x100e0658798863f 0xa363c3990d8d 0x125c0014495892a)))) (q (q (q (w 0x12462488002892f 0x552001c4930005 0x13040aa4493897e 0x5562618154897f) (w 0xb8a11bc4d1046d 0x13d418342e389d6 0xcc627d8330860f 0xcc2258c5510961)) (q (w 0x14e425243318aa2 0xc1e29c8306894b 0x12aa254c5210951 0x153427944ab89ce) (w 0x12fe2a784be8983 0x1242171c54f05c5 0x14fc27644918a7e 0xe29980028987))) (q (q (w 0x13ba24ac5150929 0x136c25144d18a2a 0x125e26d84968947 0x420a6c14d0021) (w 0x53c008415382a6 0x5460a88010829f 0x4226dc5b10021 0x17b400844e78bd2)) (q (w 0x13b62f7801089d7 0x592008c55d0021 0x340b240098012 0x3e0078164801b) (w 0x1e220b2c1290f0d 0x240a844ef824a 0x139416844f3801a 0x127624e844a89eb))))))) (q (q (q (q (q (q (w 0x13ee23987070715 0x14561a587250225 0x45406280c1092d 0x14ce39d844a8a43) (w 0x133224ec49d05a1 0x14e6006800f0012 0x133229fc16707f1 0x31c35844cd82fe)) (q (w 0x153e1b4838a8a9b 0x14e227dc0bf09f5 0x1546302828b0522 0x5322aec429083d) (w 0x9b427d45b1804a 0x17a627282ce89f7 0x116c23945ed8a1e 0x13743c145ef849a))) (q (q (w 0x1c1e25b84b30d66 0x86616c81c10431 0x122c21b82410a71 0x1814231877108fe) (w 0x1e26231848a8f0f 0x1ef23ccc43308a1 0x91423447bd88c2 0x181429c44698916)) (q (w 0x6e00d82fa8a73 0xf823e5c07509d1 0x1dec29c418b8316 0x166415f85f88f9b) (w 0x1f4608f812b0f9f 0xae416c828f0a71 0x1d0e1be87428fa7 0x1f56108820b0a71)))) (q (q (q (w 0x11c23ebc74308d1 0x626200844d0312 0x100609c812f0f9d 0x1f3e14782890a71) (w 0x1f66229831308a1 0x6e1a3801b0685 0xd2a3edc21308a9 0x1f7617c838d002e)) (q (w 0xca619683290685 0x113c22887d506c5 0xff423482e705d6 0x122c230824508de) (w 0x5c24b47d58c16 0x5e1a48343007e 0x1f7e0f182130f69 0x17e42af82130fa5))) (q (q (w 0x15f408b81350266 0x1f7c2af47d38802 0xd341aa83d108a6 0x4d43dc87d287a3) (w 0x144c1df83d107b2 0x18342fd86030986 0xff40e0845087a3 0xbc0cd83070a72)) (q (w 0xe3405b80e501ce 0x45c200857d05ea 0x16ca017c35107b2 0xf4419683d90fa2) (w 0x139428386e9005e 0x152c2a085470a92 0x1f54122837f070a 0x1834217848b08d2))))) (q (q (q (q (w 0xbe39e85ff0772 0x396237818b08e5 0xb6415c820d0a71 0x4cc2fc855f057a) (w 0xefa073c117026a 0x107a0c5c4c30a26 0xb620cdc4310642 0xefe0a083078426)) (q (w 0xd241a1803f063d 0x17e43e7857c807f 0x39e09a812f01ce 0x111c226832f0859) (w 0xae43e6432f87fe 0x78c0e0876b0bf2 0x1b74203870c87a3 0x1bac1ea44018a6a))) (q (q (w 0x130e39b84cc885b 0x11bc13183fd07f2 0x14fc36a44cd88e6 0x11cc23a845907fa) (w 0x144e2fc85f50e96 0x1acc1c484570d7d 0x14fe28b851b0a0e 0x1c3429c846708d1)) (q (w 0x157c20384090416 0xd5420086dd08a6 0x10062178605069a 0xee4017837108d1) (w 0xf42017c60d085e 0x1c3420387d90f6e 0xf4c28d86b30faa 0x18142178401005e)))) (q (q (q (w 0xbe2d9860d0e7a 0xdc635e82ab0bf1 0xa0c0ba80350341 0x14e41fe81e30d42) (w 0xabc15584470896 0x18343de8429086e 0xc9c1db43d18bee 0xf4426644018206)) (q (w 0xaac28945478bee 0x100430685470a27 0x5c27c45478bee 0xe34194836d007e) (w 0x1acc2a382f30712 0x136438e85070e76 0x148c28b851d0a36 0x17342fd83b906e2))) (q (q (w 0x5e1a985f70c1a 0x11cc13184c304bd 0x2dc06384570bea 0x151c17987af0712) (w 0x148c26c85f70802 0x147439d85170a0e 0x130e1e9851b0d66 0x2dc29c828304b9)) (q (w 0x115c1c582af0f7e 0x6ac0d9860d099a 0x122421185130bee 0x144e2fb860d0c16) (w 0x98c12e850901d1 0x31c22b85f508e6 0xc3c3d78389016e 0xeb428982f30616)))))) (q (q (q (q (q (w 0x130c1e0870d0792 0x146c26c85070d66 0x5c1e985230a2e 0x1cf42ff860b0c0a) (w 0x18241a985b30c1a 0x10ac1984017805e 0x3d424983bd00aa 0x11cc38b84af04e6)) (q (w 0xdac24680030312 0xd0401e845706da 0x1cec35981150716 0x146428d84bd0a0e) (w 0xbe429185170a3a 0x1dfc3c783d905ea 0xe1a980bd024a 0xa8c1ed822108bd))) (q (q (w 0xf4426681b3084e 0xe2406382f30bea 0x14f439d86b30716 0x145c28e851b0a0e) (w 0xeac1d883b306e2 0xc2be801706d2 0x180c017860906a6 0x17fc30585cd0bf6)) (q (w 0x16cc2fb860d0e7a 0xb9c1d684688007 0x18242178417083e 0xf74302834d06a6) (w 0x107c18e853a802f 0xdc2017c42f0b9e 0x5c01786090a7e 0xc30383dd05ee)))) (q (q (q (w 0x1cf42ff860b0b66 0xe2a001c5f70c1a 0xc341fa401788ae 0x1c4274402f87f6) (w 0x62611d823080ab 0x1bc408842738546 0xc4418b86dc85f3 0xc3e1b48388861b)) (q (w 0x2d2001c0030c01 0x27e07580ed013e 0x2d61e383c305e1 0x1f643bd81e30f69) (w 0x6f41788539081e 0x108423184650642 0x18142178535083e 0xfc27b87168663))) (q (q (w 0x39c3cb81b48683 0x107c2108327037a 0x103c36e40e7885e 0xdc61a683530c12) (w 0xfd41f9802d0301 0x97c11c8232805b 0x3041c7418184c2 0x103c178436d86da)) (q (w 0xd441a780548757 0xe241a1834b06d6 0x15617b87dd06da 0xdae1f9830b0f51) (w 0xe9c1d8c3a505e1 0x49405e878e8767 0xe941db857d01de 0xb621bcc39106f2))))) (q (q (q (q (w 0x1c43e543c38526 0xdb402a834b0726 0x1561a7835105ee 0xcde1be83370d49) (w 0x12040e081950a71 0x14d4202845108ca 0x13d42fc43c7885e 0x14e41ec877b0a46)) (q (w 0x1f440f181c1069a 0x1014228844f08ca 0xf461c8842f0a6a 0x1202073c0e70661) (w 0x1541a143318526 0x15617b850d0a06 0xf6e232827b08f9 0x17fa20bc3210f15))) (q (q (w 0xfe42fc82f30d8e 0x63c2a8857d0bea 0x10342408295050a 0xd4c15982af0a72) (w 0x11ea1e3c3c70c12 0xf1c386840b090e 0x1521e3c0030c0a 0x39c20f84e3063a)) (q (w 0x17342fd8603085e 0x1b1c2fa40558006 0xa5414285f90afa 0x105c17840e78aa2) (w 0x18143c384810826 0x17fc17b835301ce 0x181c1ee80550c12 0xabc29c85ff078e)))) (q (q (q (w 0x17dc00186010566 0x111c304442b8c1a 0x14e222fc3fd081e 0x120c21281ab01ce) (w 0x117c23d848108ca 0x125c27c803f0656 0xdb418e807100ea 0x17ec17b83430692)) (q (w 0x1c741e386070b9a 0x147439d85170a0e 0xf242cc811f07ae 0xc302870d06e2) (w 0xf7421585ff0772 0x17dc2d98601078e 0x121423e403f8c1a 0xbc418583f9031e))) (q (q (w 0x181421a841b06f2 0xabc1598539081a 0x194033809281cf 0xc9c36283470a8a) (w 0x17d2195c31d0642 0xe2c05380c704ba 0xa6c1db836906de 0x1a841958423053e)) (q (w 0x1c7428382d103c6 0x1af4291851709ca 0xaac15a85f90256 0x39c245874308f2) (w 0x1034304836b06a6 0x14e41c8860507a2 0x17fc00182af0566 0x49405e877e814f)))))))) (q (q (q (q (q (q (q (w 0xe9c20b83b081cf 0x18241a980e70afa 0x181c1ee82f700aa 0xc30285ff014e) (w 0x6ac21140558722 0x5d42448539075a 0x59c12885f507b6 0xbdc22e860707f2)) (q (w 0x39c26c85070716 0x17fc2918517017a 0xe9c18b83d30afa 0xee438683710616) (w 0x17dc01f839100aa 0x181430085b30c1a 0xc4c12140038006 0x914235403f85ce))) (q (q (w 0x29e142848080ab 0x6542404243881a 0x10bc20884510617 0xdae1fe86dc8657) (w 0xf621b6c02b0ed1 0x1ba41ec43718dd6 0xec621882f086f3 0xf1e17384630ec5)) (q (w 0xf4620884050305 0xbc21e9c46305e1 0x148220dc70d0f12 0xf52212c11301e6) (w 0x116c126442b8a86 0x117e063811488b7 0xbc223cc34d0db9 0xc36217830d0e86)))) (q (q (q (w 0xe32241c4090ef5 0x147c1ec448d85e6 0xe5c1ec4493888e 0x130e3d883d8895f) (w 0x11a6175843b08d1 0x133620682950901 0x11fa001c0030bf9 0xcdc23d44f988ca)) (q (w 0xa4424043378916 0x14661bf846a8a27 0x9d4311452188fa 0x14fe29183d68a7b) (w 0x1db22a1c1af0545 0x79c0aa45458dd2 0x8ec151454783ca 0x3c00685d28a93))) (q (q (w 0x5922a8c0090c3a 0x77a2afc3b701de 0x8140ee457d80f6 0x16ce1ee84268b33) (w 0x143a2e6c1f903b9 0x2f439345cf89ea 0x17d610281de8ba7 0x15422fbc71f068d)) (q (w 0xa3c16c45518c3a 0x5c40ec4601841a 0xa9c15285508c07 0x181e0e084528c0b) (w 0xf52304c0a50461 0x4cc2cb460b8a2e 0x1a960b381d28267 0x10a422546c58942))))) (q (q (q (q (w 0xff40b3848e8dab 0x1cc21f9c3f307f6 0xd8a375c15903f2 0x8ec164471f8666) (w 0x1cf605281508e4f 0x97a3a1c1ad04e5 0x5340f0474b82f6 0x8cc12e4763829e)) (q (w 0x1e260f685628f0f 0x87612881a30439 0x1e2e35b86fb039e 0x1f123cbc7350d1d) (w 0x131c0e747af83d6 0x24e0498568898f 0x110202ac48700a9 0x9c1fd4487838e))) (q (q (w 0x10141fa47b1804a 0x1e061a687808f6b 0x113a1d8c7390761 0xcd42134739881e) (w 0x1dc2ac43358842 0x1a42b447b780da 0x11323dbc7b70b7a 0xd4c24947b986ae)) (q (w 0x43416c82c88927 0xd4c2fb83d88f7b 0x1f16063838a8bef 0x190c2dc81290ac9) (w 0x1f3621984208f97 0x16f42e082f70f3d 0x1e7e2df85c70b8a 0xd1a3e7c0c70ef1)))) (q (q (q (w 0xbdc1a547d186a6 0x18fa3e9c66b0d2a 0x111c224835303d6 0x112609a8596888f) (w 0x121e19a84870841 0x1f5631f80770b71 0x1f760fd81f50011 0x1f7e0fd81f509e5)) (q (w 0x18cc00680090bad 0x53c0a681d88baf 0x16c23f0c00d0012 0x16c60ee81d9008e) (w 0x1f822ebc00f0bad 0x3426d47e1801e 0x170c00785c30012 0x3400785da8fc7))) (q (q (w 0x11ca3f2c6470012 0x6f4151442b8856 0x8e412982968fcf 0xbc17e47e9831e) (w 0x192417b86408fd7 0x6540c781d88fdb 0x1fc60d381e08fdf 0x69c3f9c4370841)) (q (w 0xd541ad866a8feb 0x1fde38e834686b7 0x109a3fcc42f08a1 0xf943d447fb835e) (w 0x1fba3fec3e305d2 0xa4416c47ff835e 0x5be0b7857c9003 0x1cf4011802903bd)))))) (q (q (q (q (q (w 0x201612f825b1007 0x201e0ff81f90fc5 0x1eb2404c1a70f99 0x202e23e847f062e) (w 0xdfc17387ad0901 0xd9a406c80b08d6 0xf5a1b2c36505ca 0x8443f1436786a6)) (q (w 0x13141ec480f8416 0xc1400a80309023 0xd5404383d90692 0x21e12285348063) (w 0x16da182c40508a1 0x11e41ec48138566 0x114223cc4e30dd2 0x165c09a82d103c6))) (q (q (w 0x112423c4815856a 0xe442178815056a 0xaac2dc44498822 0x1f8c19585c10892) (w 0xbc2224c5b7055e 0x1bbc0e9447986be 0x13ee1cd84fa8ddf 0xe441cb84810b91)) (q (w 0x19fc1cb8796902b 0xe5c1cd858a902f 0x164c1cc86849033 0xe842c448199032) (w 0x206640c867b0ce2 0x206e2c383990cc1 0x8ca40ec04903b1 0x8ce12f825b014a)))) (q (q (q (w 0x207e15d82b70fc5 0xec240ec81d03bd 0xdfe240847d06fe 0xec60cc819303bd) (w 0xbbc1f283a908f5 0x1702410c2e907d2 0x1b4e36985590276 0x28428482a90459)) (q (w 0x8b61a983d88143 0x208e17282eb0751 0x1eb202ac38300a9 0x1b4c3e547ad87ca) (w 0x1f2e0a186008da7 0x1732279c00f09e5 0x8f405045cd834e 0x8f617783c68143))) (q (q (w 0x202a073c39901cd 0x1404042ef8e6a 0x584375407f80fe 0xf1e00587428103) (w 0x1bae343811f0b5d 0x15d22ebc6330bad 0xfb2319c66f06aa 0x9dc29c474385ee)) (q (w 0xf9c228453984fa 0xbdc34c480b87ca 0x56c11948258cde 0x20a6097859e904f) (w 0xbe1fa802f0831 0x6d220cc1750465 0x146210841f00a2 0x11f2415c18d0465))))) (q (q (q (q (w 0xd5c331482d848a 0xcd4220482f8ada 0x3c3b148318842 0x7ec3ee800d1067) (w 0x3c27641f583ea 0x20d63478009001a 0x7623f5c7eb07f5 0xce40324837834e)) (q (w 0xa9c15287e09073 0x20f620e84509077 0x24006800f02a5 0x894279483f87c6) (w 0x210e007814c9083 0x211607980f1092d 0xa8c423c2b11081 0x212e03d81e09093))) (q (q (w 0x81e103820d1081 0xa40b9884104b9 0x213e06580e8909b 0x2146012802304bd) (w 0xc4e18983110901 0x782235c22508d5 0x13c298485382f2 0x215e0f6855890ab)) (q (w 0x210242cc17b04b5 0x216e12e825f02ea 0x16c242ec1fb0c05 0xbdc2de485f8202) (w 0x218e15585ca90c3 0x123a42ec1af10b9 0x123e136839b017e 0x219612087ef107d)))) (q (q (q (w 0x219e13d8285107d 0x1634006800f0af5 0x97a2bdc58d0012 0x53a2c6c28302da) (w 0x63c0a7c00f0012 0x21a6130825d0482 0x3c00680090a01 0x10ec1b1486b8cce)) (q (w 0x1852436c45108aa 0x512437c66902d6 0xb20a2c25f0196 0xaac2eb402d880a) (w 0xae4439c2bd10e3 0x21de15e85d690eb 0x21d410784110ff1 0x31c05d858890eb))) (q (q (w 0x3c00485e490f3 0x2f4316487b801a 0x185a43ec5810b6e 0x21e643c857f017a) (w 0x48609081250ad9 0x21ea43fc00d0021 0x24273487b8cfe 0x2206344800d001e)) (q (w 0x220e311816b0d2d 0x22161b380770d85 0xbdc443c0770695 0x222e063824e9113) (w 0xb423f9c1ab0fe5 0x213412f488d83d6 0xce619c8440911f 0x1cba220c40d0a25))))))) (q (q (q (q (q (q (w 0x1a4358451380ee 0xf9423d489183d2 0x1a84325489387d2 0xa5443546a18eba) (w 0x1bf43d7475d851a 0xbdc1a446fd84d2 0x7dc0fe85e2912b 0x22661938426912f)) (q (w 0x97a1cfc39f0f29 0xdba3cac17f0196 0x1e42ef489b8166 0x1ec63d887ea8bbf) (w 0x178a44ec40508f9 0x108a44fc1ff03f2 0x10c621888a18642 0x942451c1f10f71))) (q (q (w 0x19c0ef48a582ce 0x22a620487f8914f 0x178a455c39d09e1 0xecc24048ad88ca) (w 0x22be14a843b0822 0x120235cc3530d71 0x92408a48b18816 0x1d5e3ba87568493)) (q (w 0x16fa3bac42f08a5 0xa142f148b390f2 0x14441d148b584f6 0x71421143a385c6) (w 0x10fc1d545118376 0x11e21d5c45308aa 0xeae1d5843f86ba 0x2dc35b86a504bd)))) (q (q (q (w 0x200a23cc6a709ba 0x5ec3a5825b103a 0xbbc11f880c8d4b 0x201640e88049007) (w 0x178a406c19b0835 0x1b9a45bc2790506 0xc5c23f48b98192 0x22ee1ed8465082a)) (q (w 0x22f61c883fd0901 0x115245fc16707d9 0x1202203c40706be 0x2306143840b074e) (w 0x96a461c16d0465 0x1442462c23b0482 0xdfc22845118096 0x231e13582ce86ff))) (q (q (w 0x1daa464c64f0c4a 0xe5c34f48cb83d2 0x233e035845e919b 0x1b62468c1af03b9) (w 0x235622f88d38966 0x193c31285cb04d6 0x45c468869f00ce 0x1d360f4874c91af)) (q (w 0x117c1ec83550b79 0x137427184b30dd2 0x9ac034854c91b3 0x193c31285cb03d2) (w 0x235c001854d8d3e 0x1b0c1ec48d7822e 0x1ac4035866e8d87 0x18942e5826b018e))))) (q (q (q (q (w 0x235c34f81e30c9e 0x5e440248d7822e 0x20740b6884891b7 0x236c37a81ad01f6) (w 0x18cc1ec48db8d26 0x237e27a852311bb 0x193c46d800303d2 0x6ec42448db8e6e)) (q (w 0x78c46f48e1842a 0x2336466864f11b6 0x15d408b814911ae 0x235e46b857491b7) (w 0x98246fc2b10fc1 0x3c004800d029a 0x151427142619082 0x78c0fc82d30d3a))) (q (q (w 0x1516349826311be 0x1a741a688e108a9 0x1db41ec80ef07fa 0x1acc374811308ea) (w 0x137426f84e30966 0xc0f4806905a6 0x1a4c2e582610a8a 0x5241318117072e)) (q (w 0x151415888348a8b 0x19b22a2c64f0292 0xf541eb839706aa 0xa0c06d85448edb) (w 0x15d446d88d704f2 0x235e37d86d88a8b 0x236e15181bd0591 0x11140f184550d39)))) (q (q (q (w 0x137423a82d307fa 0x12dc259834d0d66 0xf62222c1110f1e 0x1ba422f838d067e) (w 0x137427184b30a0e 0x172c06388c90cde 0x232634f83970c4a 0x3cc24a48df822e)) (q (w 0x45408980c50182 0x124425680f491c3 0x151c03b86b081eb 0x125446d82350cde) (w 0x3cc07881690442 0x1114445824d01de 0x172c13580c711ae 0x1a4431285f10b5e))) (q (q (w 0x19b20b4c3970cbe 0x1a7a248c45f00ee 0x40c15144ad82d2 0x7740b681f71082) (w 0x1bd40d6807903c2 0x222e36587370d26 0x68c08a86cf03a9 0x9741518167016e)) (q (w 0x12542a346cf84b6 0x1dac037807301e2 0x2dc11a81150222 0x1cc2078c25d11b6) (w 0x97c420817f038e 0x1cfa398c0cb0806 0x121a471c2c9064e 0x5fc0d583dd0f9a)))))) (q (q (q (q (q (w 0x32c201825f1082 0x3c411288e30dea 0x1cdc1ea8523097a 0x1a4c348865f0006) (w 0x3c62e585af0be2 0xbd41cf83510e41 0x1cc410588408e43 0x1a7447186f50806)) (q (w 0x12cc28b83d906a6 0x89439084f1084a 0xef433780770d9e 0xc39b80f10776) (w 0x1a4432f83971116 0x172c2d785f10d26 0xa840bf85b281e3 0x1bd4065825d04be))) (q (q (w 0x1cdc0788103076a 0x4f408b869f01e3 0x151446f85b38c9e 0x222e12088da8e63) (w 0x111412680ef0442 0xe5c13180c711ae 0x17a429144458c9e 0x82c0e384528bd3)) (q (w 0xd3433783530d3a 0x98432785e907b2 0x1114312828304f2 0x98c1cb86930b96) (w 0x36c2f4c69f088b 0x151409e873111bf 0x18822a2c687022e 0x1852472c5510822)))) (q (q (q (w 0xe3a473c56106aa 0xa474c2db05be 0x19c0b381cd03be 0x104422a48eb83c6) (w 0x12cc1c8860a91db 0x141c18783b68c17 0xf6429d8517063a 0xff44518722861f)) (q (w 0x22541ec83910902 0x12cc39d86ed0a2e 0x18cc035845f0972 0x15d42a281170cde) (w 0x23be31285cb027a 0xa54478c2b10be5 0x151447788f3851a 0x97c0c9884691df))) (q (q (w 0x1cd423f847d01ba 0xac400448f5850e 0x23e60c9848091ef 0xc47dc0690d4d) (w 0x97c0ec875b016e 0x21040c981990822 0x146424082b10536 0x1cd408b822511ea)) (q (w 0x172c09e8575050e 0x37447c85f291eb 0x97412d82ad0562 0x1514477828711ea) (w 0x10e621c842291df 0xd9c1c887230901 0xbdc39148f587aa 0x23e63c7838d06a6))))) (q (q (q (q (w 0x23f61da873f0591 0x11fc23e839111f1 0x19bc47cc8fd048a 0x31c3d284b70e02) (w 0x3bc2a281170c4a 0x234c3d248fd91de 0x45c47e82630c4a 0x1e8247ec5cb01de)) (q (w 0xf543b5852311d6 0x88411f847f0722 0x1dc3aa80028ed7 0x6bc42547a180ce) (w 0x23fe1d9847e9097 0xbc4480c4130901 0x24160b385309207 0x241e0e381c10609))) (q (q (w 0x24263e787a10cdd 0x23d41b3816b03e5 0x12cc26a851704a2 0x117c35384cf096e) (w 0x1a440db87a1097e 0x99416480c70be2 0x236c110875104ce 0x117a041c083018e)) (q (w 0x1dac23f81f38c16 0x7ca25fc0c7047e 0x914001847f00ee 0x20c25f82a3035e) (w 0xd443bf40838cde 0x1a9a0f9c2f5072a 0x6bc00180770a8e 0x5540db82c885eb)))) (q (q (q (w 0x8843a8826704ca 0x31c2f8869111b6 0xedc19083b2836f 0x8a423f83a506de) (w 0xa8a11fc693047e 0x6dc11a823f05ea 0xef433781f309a2 0x1a4432f80830776)) (q (w 0x6de06385af0be2 0x236c2f982211211 0x6dc131828d052a 0x23f431281170292) (w 0x8fe2e5854511de 0xe140a88033109d 0xa1c39b847f08d6 0x91406e847e84cf))) (q (q (w 0xbd614388db04ba 0x12fe0b3804103a9 0x97406581030de9 0xf72267c2870e6e) (w 0xed421386f50f2a 0x1cdc26782a10206 0x6ac21c42a1850e 0xecc42083210873)) (q (w 0x52437a82670806 0xa8417a822511c6 0x8fc14387350e6e 0x117a11fc54511de) (w 0xd5403583d70d82 0x8fe11f864e84cf 0x23ea150c4d51149 0x8fc34344cf83d2))))))))) (q (q (q (q (q (q (q (q (w 0xa8615084b6847f 0x15ca2a2c06708bd 0x18cc257460b872e 0x78c1bf47518d3e) (w 0x15a41a985708ed7 0x99c337435b86b6 0x12623d0c6250aea 0x113411a81b903de)) (q (w 0xff439185f30f22 0x1a641c883310882 0x1bb428b889507b2 0x13c425c84b30e76) (w 0x31c03581f308be 0x19bc31983bb077a 0x17c42d786250aea 0xa9c3d0865f0d22))) (q (q (w 0x172c0a1813f022e 0x15d4467866e8373 0x1d4429184bd0c4a 0x50c0dc85cb022e) (w 0xa9c20888408373 0x8d6122800c83df 0x1a62220c3870691 0x225415380b710b6)) (q (w 0x145c25e871d022a 0x1ac39a884f8a46 0x5140bf8802914b 0x7bc1bd84010dea) (w 0xf641c883310f92 0x15d43378633114a 0x1cdc0a1813f022e 0x8fc0dc827f0e6a)))) (q (q (q (w 0x64c11a86f482ff 0x37406583310f92 0x5fc12e825b054e 0x6e413f87370e6a) (w 0x7d43f0417f847e 0x1a400182a70e66 0x18cc42741f580ce 0x15d40fa87510cde)) (q (w 0x5320fac2250d26 0x3bc00182a3035a 0x12f408a81110f6e 0x2dc12d87510a46) (w 0x974065823584ba 0x50c08b817f03ea 0x8fc0dc827f0e6e 0x68c3ce417f8b96))) (q (q (w 0x22240ea83ef063a 0x1a1a11fc16b05ee 0x10341fc417f82fe 0xee408b87a08e67) (w 0x23ac22f479d82fe 0x134e269824c8f43 0x45c32780830c49 0x1e7409e83af0772)) (q (w 0x172c08b88c902fe 0x189448485f28f3b 0xa3413181170442 0x236a427c79d052a) (w 0xa34427810b075e 0x182a427c79d02fe 0x1ba400183d500d2 0x93403384d703be))))) (q (q (q (q (w 0xa305c0c70f9e 0x182c2b0854d0e32 0x5fc1dc8117027a 0x6543f4822104c6) (w 0x1e744278239052e 0xa5c2f48148852f 0x213c3ce80db022e 0x42c1d7888a852f)) (q (w 0x182c14b85ca8c17 0x11aa14bc17f0f3a 0x42c0bf43838706 0x213e46685748f3b) (w 0x97c0c984391081 0x11b43cb847d01ba 0xa1c23f837d079a 0x1e741d682970706))) (q (q (w 0x237c398837d82fe 0xdf43ce8149022e 0xebc17a85b286fb 0xdf4085860b0292) (w 0x1eb2085c29702fe 0xe9c0f7825f10b6 0x11fc23e873501ba 0x7d42e541ef84fe)) (q (w 0x50c08b838303de 0x6e413f817f054e 0x15423f41ef8216 0x3740658863046a) (w 0x9fc39b81ef04ba 0x45c08581430372 0x15fa085c68702fe 0x160a0bfc6ad0a7a)))) (q (q (q (w 0x15e20dcc6ad0ebe 0x4520f7c879017e 0x8d605e81f580ee 0x11fa0a7c00d029d) (w 0x3a214bc465051a 0x118c1188509014a 0xa5c01a82950ee2 0x3a6449829709e6)) (q (w 0x21ea17ac4350765 0x13d21bec2b3055e 0x10bc34d438383d2 0x12f43d082d2879b) (w 0x9e4130443989ca 0x1a0a29ec25d0506 0xad40a445b383d6 0x1ab619083b68c17))) (q (q (w 0x38439a83b30e1a 0x2ac15980e9074e 0x4f415782310202 0x11f2070c10b0c16) (w 0x111c1a983fd0eba 0xb44270873b0896 0x98c47f444783d6 0x117c25984dd059e)) (q (w 0x111c335862100ee 0xacc2178435090a 0xc08b83e70852 0x84422844478216) (w 0xe4424647318822 0x19a4266840d07f2 0x68c0e7816702d6 0x31c3d280ef0546)))))) (q (q (q (q (q (w 0xf62246c61510d6 0xd4c08a8349070e 0x141c374848d00ee 0x138c25986b70e3a) (w 0x12360f582d109ba 0x1d7e43587310cd5 0x1e7641f814f0841 0x1f140b3845d04a1)) (q (w 0x133420683910342 0x1a54131879d006a 0x1bb426e823f059e 0x135438085270992) (w 0x12dc25c84b303c6 0x1884063845f0d4e 0x1bfa3d0c0770d1a 0x20fc3ce841f075a))) (q (q (w 0x12343af87a10e62 0x38422382af0566 0x42c001860b022e 0x192426687e481c3) (w 0x10d411f83b3055e 0x18fc323810b0566 0x1bb426484b70a4e 0x45c308845f0972)) (q (w 0xe4426644478faa 0x8fc1a9864907b2 0xacc3f287310c96 0x1bb428b8447055e) (w 0x12e425985270992 0x1f54308845f096e 0x182c08b80e10c7e 0x1a02070c10b0006)))) (q (q (q (w 0x8fc1d9837d099a 0x12dc293867f086a 0x117c25c86ed0992 0x42c33180770c32) (w 0x1cc42d94447822e 0x1374223837d05a2 0x186403b845f0966 0x45c07086430cc6)) (q (w 0x38608580030c16 0x111e0f583531021 0xff440a45278b8e 0x1ba42d9c44d07b2) (w 0xb4427084e30e76 0x171c14a81eb06a6 0xabc15984490fc6 0x3842e085b90b7a))) (q (q (w 0x386001810b022e 0x1d7e0f4806d0e91 0x1f123d0c8af0e61 0x93421c850f08ba) (w 0x9ac1cb88d7049e 0x16f430a866d018e 0x188c24885c88873 0xd4c29984b88923)) (q (w 0x14ce34d849103d6 0x137425987a50a4d 0x1eb61cb826b059e 0x1eb4408c4470c41) (w 0x117a3d6c39701de 0x111c2e3888980ee 0x9ac16784dd0966 0xe5c408888b872e))))) (q (q (q (q (w 0x14ce21485331023 0xd3422a8889101d 0x1ba423a83d907fa 0x137c27184b30d66) (w 0xe5c13582cf09ba 0x10e42178532901f 0x7ac35345338006 0x172434d8077018e)) (q (w 0xee421648898c46 0x2044444442d859e 0x225434b48118872 0x114c228834d0812) (w 0xabc353883503c6 0x31c25c86ed0566 0x188c2e4849100ee 0x2226157880e8923))) (q (q (w 0x187c28b871d1129 0x11441a684090d7a 0x1544108861f88a6 0x16d403b82b3055e) (w 0x10e424883971112 0xc08b85331022 0x14bc22b80e49127 0xbdc1a9834f05c6)) (q (w 0xe341ec83d506e6 0x1acc38085170f8a 0x1c841cb84b70966 0x193430880c708be) (w 0x18f42dc863f0faa 0xc08b88930c8a 0x12ec03b88d481cb 0x170432186630c32)))) (q (q (q (w 0x38415a814901ca 0x386001810b022e 0x982072c37b076d 0x11f406e825f0326) (w 0xacc157848508fe 0x108a171c2870e6a 0x14040d9852f864e 0xa1c39b886b0806)) (q (w 0x22f41ec4893855e 0x138c39d86e9089a 0x7ac1a982d109c2 0xa743e384ea914b) (w 0x14bc27548bd8206 0x1b3c14d84f30806 0x1cd42e38077117a 0x96a45ec2870e6e))) (q (q (w 0x2400688c9829a 0x22f43988841119b 0xabc1598893114a 0x1cdc39a811705c6) (w 0x223a171c003050e 0x1cc614387350196 0xe441fe84930c95 0x1f9423f847d0f42)) (q (w 0x10a415982af090a 0x14ba447c2870e6a 0x176c08186cf0536 0x1f5444782b30e62) (w 0x45c17185b90c7e 0xb8e00182870e6e 0x7ac23cc47905a1 0x1dc1be87a10d06))))))) (q (q (q (q (q (q (w 0xb8c2e086430cc6 0xad40a48735022e 0x42c00180e1050e 0x1cc6457845085c7) (w 0x109a447c1b30a01 0xa7c14e87c702a6 0x1b3a449c103076a 0xf7444c48af80ee)) (q (w 0x235633388cf90b6 0xda40f585cf0715 0x122421784010cd6 0x140446a80b70a5e) (w 0x19b443583970806 0x173e15782b30e6e 0x98441f83e70841 0x109c193815091ab))) (q (q (w 0x2354201817507ba 0xabc159873704be 0xbdc34448d58536 0x1dc40b87290fd6) (w 0x1a263f18841107e 0x1ca61cb801708dd 0xf74394874f0d35 0x1024394869a902f)) (q (w 0x1c040d083fd102e 0x12dc0f181eb0d66 0x205e03b81150d4e 0xe5c297842f0a4d) (w 0x1a2440b85c909b6 0x2dc06c80cb04b2 0xacc14d85cf11aa 0x45c39b810b055e)))) (q (q (q (w 0x22bc0d984da81b3 0x3643e382a3111e 0x1cdc00181171126 0xff417e83f881b3) (w 0xdbc249817505ce 0x109c1db864b07ba 0xc9c2148489085e 0x100c14d85db0a5e)) (q (w 0xabc44987e5115e 0x18fc32683970566 0xc08b80d90b72 0x38439b810b05c6) (w 0x124e33f88ce81b3 0x7ac341842f0a5d 0xa6c24980b70d4e 0x100c45785e50927))) (q (q (w 0x1dc159837d1126 0x3642e086430cc6 0x38400181170e6e 0xe5c21640d98216) (w 0x98441a87e50dfe 0xa0c13c82b306fa 0xb8c06c826301b6 0x366085811701c2)) (q (w 0x36e1b3851f0f21 0x1422070c0d90cf9 0x53c15142e3870a 0x9240e9438589e6) (w 0x139425084bd0e82 0xbfc1d1424983d2 0xe8e30580e085ff 0x10b61aa82490a7d))))) (q (q (q (q (w 0xabc3d082b30bc5 0xfe433b44db8cea 0x59c0b582f307fa 0x1cec0e98349089a) (w 0x137427086b70e3a 0x19e41a981eb05a2 0x185c2df807709b6 0x45c226c6410cc2)) (q (w 0xd3c455451f8ce2 0xf5c1ea88450a7f 0x12cc3748113073e 0x13c2305c4dd09c6) (w 0xf523a0c3bd0776 0x21143a083d70a7e 0x454089839f0186 0x137427184b30dd2))) (q (q (w 0x16fc2d28077059e 0x198430b867b09fe 0x19cc2f086710c82 0x147c061c0030ca6) (w 0xc07083a3027a 0x19e2070c0d9022e 0x19f426d851f914a 0x45c33886410cc2)) (q (w 0x38414380d90006 0x1b1412f44db8746 0x740e9453f8a46 0x1a9c26e860b0d6e) (w 0x14a305c07705a2 0x1dd40468089064e 0x1b9c08186cf0536 0x178c14184030e6e)))) (q (q (q (w 0x7ac33c82b3055e 0x45c305808983c6 0x16942f086730ca6 0xc2df8077027a) (w 0x7424b8740811b 0x74c1cf809d01e6 0x12cc35b86e90226 0xb4435384dd09c6)) (q (w 0x234044801d80ee 0x16942df80770cfa 0x198433d83a3027a 0x19cc2f086710c82) (w 0xc07081170ca6 0x14f2044c4db01b2 0x31c267408d9082 0x3660f486ae813b))) (q (q (w 0x1edc307856308be 0x16dc316811701c3 0x1e6a079c0890006 0x1d041ea83d70726) (w 0x7940f382650932 0x137428b86a7059e 0x31c22f81f30966 0x18a4318859d00ee)) (q (w 0x183c31585b70baa 0x171c40984488747 0x45c1d144db83d6 0x3cc317813d0006) (w 0x1d32079c0890c5a 0x15642e0839711b2 0x11ca29ec7b70b92 0x1f3c25b86b308b2)))))) (q (q (q (q (q (w 0x1dc1cb826b08be 0x189a362c62b0c72 0x1af2079c08901e6 0x14fe1c880dd0a7e) (w 0x8cc0c982c30bad 0x14fc240863b052e 0xd540f482870292 0x158c079862b00da)) (q (w 0x2242db80890006 0xd24212879a8293 0x132c1c3849f0a06 0xe5403b81d30a26) (w 0xeac31b43878726 0x175c1c381e303d6 0x118c11981670326 0xe44240847f052e))) (q (q (w 0x175414387350006 0x1d021c3c6310c52 0x109435e83d506a2 0xb421c9c49f0dd2) (w 0x59c3a1439589c6 0xff420282330c6a 0xeae1438481052e 0x1fe43a7840507b9)) (q (w 0x97c0b381d50346 0x7ac31b83ab01ba 0x132c295839503c6 0x45c31d83870726) (w 0x18c431485d5050e 0x16dc03b813d0b3a 0x18b40a4862b0006 0x22431780f30112)))) (q (q (q (w 0x52625e88e081e7 0xd5435e83830a45 0x148a1d5c1170ac6 0x12643a083d50292) (w 0x79c16782710a8e 0xe4c27182d103ca 0x1c841d5813d0b3a 0x18c4315839700ee)) (q (w 0x45c31c85d50c52 0x3cc04480030c5a 0x16da079c0890c5e 0x1202079c0f30112) (w 0x96c3e380dd07a2 0x192a0a4c28704ba 0x1f6438f41e786d6 0xdae21784230eea))) (q (q (w 0x22604480f30c4d 0x20fa079c4050901 0x4ac23c43ab886e 0x1a603481e907a3) (w 0x19ba23cc09d0c29 0x11e42b4453f856a 0x11e6001812b0cc2 0xd643a086af0849)) (q (w 0xd663b683970d7a 0x1b3e001828700d1 0x148c36783590cd9 0x15a42d181e90706) (w 0x19442ee86650f6e 0xc29f84790cc2 0x82c3ce43598256 0x137223cc42f0eea))))) (q (q (q (q (w 0x1e9407782d10f16 0x7ac063812b0d5e 0x1f1422b84728d9f 0x3bc35787a48e87) (w 0xdea3a6c6150256 0xc843b483b7000e 0xecc23e83f90e1a 0x19a4266840d074e)) (q (w 0x19ac367816702d6 0x1854159886b0f42 0xdee33382af0cc2 0x7ac43587a10cd5) (w 0xabc1bd874d0566 0x19841ac86670cde 0xacc3ae437b8006 0x21aa1bdc66f06f6))) (q (q (w 0x199c15782b30f42 0x19841bd8438874f 0xe04284437b8256 0x1f1c21cc0eb01c6) (w 0x32367c0330196 0x6ec047474d855e 0x2144004884900c2 0xce15680330806)) (q (w 0xa1c33682b30889 0x32c20186cf011a 0x40428040618cce 0x85c04741bb8206) (w 0x2343d1889d01be 0x114024815b08fe 0x57c11282450546 0x11f419180e4808b)))) (q (q (q (w 0xc4c0cc870d06c2 0x216a024c091011e 0x13c08a83dd016e 0x4ac0338395093e) (w 0x8f404f404f8cce 0x12402d83b30486 0x21ac0f58035009e 0x19bc1d382b30cd6)) (q (w 0x14040dd8667008a 0x198429f80610e6e 0xc095835906f6 0x223c2e740458112) (w 0x1cdc022866d01e2 0xdec330853f00c2 0x224001812b06b2 0x21ac159866e808b))) (q (q (w 0xdec022828304f2 0x1cd415688f6808b 0x1a9c06386248093 0x1dc09586a1009f) (w 0x78c027405b8006 0x1dc02d841106fe 0x13e09587350006 0xbfc35e40498092)) (q (w 0x13c007405b8692 0x1cd437a82ad0562 0x13c00640618cfa 0x12403082ad0562) (w 0x12602287350cfa 0x4ac311809d0ae5 0x4ac2a68574809f 0xc02480618cfa)))))))) (q (q (q (q (q (q (q (w 0x31c448856e8093 0xac42a88009013b 0x15ba04fc12b0006 0x154400780c7099e) (w 0xc09586f50562 0x27400640df856a 0x27c06f82b10aa2 0xc09582950cfa)) (q (w 0x1841208263056a 0x12600182b50092 0x1cd407f82b10709 0x1034208869480c3) (w 0x2760b3816b0342 0x7ac04e821d03a9 0x132426e82d103c6 0x12dc25c84b309aa))) (q (q (w 0x27e09580c708be 0x12cc089804101e9 0xb4406280c109ba 0x10609587490d4e) (w 0x18401a809f0c49 0x19f407f8077055a 0x18615a88f30006 0x1374167826b0d3d)) (q (w 0x1dc095845f0966 0x18415a80030c4a 0x11402482b50cfa 0x104208876a8093) (w 0x21042b3855b0ae2 0x1dc1588069114a 0x22bc2368797020a 0x4ac00180ff050e)))) (q (q (q (w 0x211a030c2b50cfa 0x37e143846d0f2e 0xeda072c07707a1 0xc4c05a87bd1136) (w 0x15c04780990096 0xab407281e302ae 0x3fc0198737056a 0x564143846d0f2e)) (q (w 0x22bc03080df006a 0x3fc001812b050e 0xad415688f08067 0x184141884e80c3) (w 0xad433e82b50256 0x11404480490066 0xbc405987bc8067 0x2641ae835f016a))) (q (q (w 0x7ac37a869d00ae 0x100c39b80e503c6 0x5640ae80350506 0x3fc156800300c2) (w 0x2240248033056a 0x3642ba4033808a 0x7a400840498256 0xabc15982d10012)) (q (w 0x44c25984dd0092 0x1dc07781030202 0x154202bc7350256 0xa8c312823b0566) (w 0x1d2435381a3018e 0x3c43f40618256 0xabc15980b38012 0x15c03081e90aea))))) (q (q (q (q (w 0x15e001873500ee 0x2d60f1836b0eb5 0x12426e829f05a2 0x4ac07781130966) (w 0x21b2024c00300ee 0x104404f84810632 0x7a43ad85610aea 0x11041c940d983c6)) (q (w 0x186c309859b11ce 0x138c0a580c70e3a 0xb443a486a709ba 0x1dc02b804901b2) (w 0x44a024c12b0006 0x15e09580ef11a6 0x12cc22f40d980ee 0xb3c0f484dd0ac2))) (q (q (w 0x98c14a80d900c2 0xc03b812b0092 0xef41dd805a8093 0x92421685050a46) (w 0x15ac30b85a506aa 0x34402486530ce6 0x11400180770256 0x23e2024c46d0066)) (q (w 0x3bc0958625018e 0xacc41f842680b7 0xed414f805b055e 0x3bc08984b70e02) (w 0x16e095800300ee 0x1862d5842f0845 0x12543a0803b0211 0x1a2c0aa84990446)))) (q (q (q (w 0x52c0c380130f42 0x1e8432d81f304a2 0x31c132809d03aa 0x1840ab87a10c42) (w 0xb3c0f181eb03ca 0xd414f82c905a2 0x137402d815b02b2 0x12cc25884d50992)) (q (w 0x44c25a84b70972 0x3bc08183b50202 0x11400180770256 0x4e39a80490066) (w 0xee0db83b90105 0x16e15782b30709 0xee095803b0c49 0xe94284860901c5))) (q (q (w 0x8443fc406181d2 0x184246862111ca 0xacc02d8035013e 0x1cd4009803b055e) (w 0xc03b812b0112 0x4e0248033008a 0x117c30e805b0c49 0x4ac16784dd0966)) (q (w 0x4c131829500ae 0x4e022800300ee 0x124009844d0cf9 0x13a009c0030256) (w 0x12cc26e812b118e 0x1dc07781130077 0x592024c12b0006 0x3bc02485610e1e)))))) (q (q (q (q (q (w 0x13e09584ac8093 0x14cc40888890921 0x13e0958003009e 0x741a685330e8d) (w 0xf5435e81690f5a 0x184c2cd870f0c46 0x124027861b0ba2 0x3bc08984b30a2e)) (q (w 0x11400180770256 0x117a024c0130066 0xc03b812b0076 0x7a400e88ca8077) (w 0x166c2b0870f0c46 0xec30d85d10c26 0x16a01dc12b0006 0xb4440881e30c3e))) (q (q (w 0xe4c0b484e30a66 0x184c2cd870f0c46 0x13c30e861b0ba2 0x1dc09580490076) (w 0x4c01980450006 0xcc09580130186 0x440f483948027 0x97c01084388023)) (q (w 0x4201dc0cb0f8e 0x3bc0818113093e 0x89447140118256 0x1dc008812b115e) (w 0x1c7c22940498006 0x12437a404f8fb2 0x1d6c20887308093 0xacc42080e503c6)))) (q (q (q (w 0x4ac00888af0092 0x1cdc022800300ee 0x4c143803b0e6a 0x1bd2008c0890066) (w 0xe540f584eb0dbe 0xed40898153093e 0x1cdc09580ef0206 0x15e47181508093)) (q (w 0x12445782250e6e 0x4ac14380770076 0x121417a847e80c3 0x16c45287a1117a) (w 0x22bc11280610566 0x1cd401d80110092 0x1dc0958089050e 0x4c01980450006))) (q (q (w 0x12608088928023 0x13740248263059d 0x4ac07781130966 0x15d2024c00300ee) (w 0x4ac3a885230706 0x22bc112805680c3 0x4ac04487370076 0xcc00980490006)) (q (w 0x17a40304057808a 0x15c13c88db04aa 0x4402480030256 0x15e02280330026) (w 0x22bc14d80b501c9 0x205a030c12b0006 0x2dc12c8689006a 0xacc030829b11aa))))) (q (q (q (q (w 0x4ac01d88af044a 0xe4c27140618006 0x195c2d483970107 0x20d416783df0bce) (w 0xa0c13c82b300b6 0x12402b806104c6 0x1dc09580890022 0x4c01980450006)) (q (w 0x21408381128023 0x148c253849f07ae 0x7a41aa8383072a 0x147a024c0770256) (w 0x178c024856b0f42 0x22bc112867d0566 0x1cdc01d86e70206 0x169433a812b050e))) (q (q (w 0x100c159808c8093 0x40c08086e70196 0x7430540578cea 0xb8c076401d8256) (w 0x1c34217848b0fae 0x178c3ba803506be 0x4ac45782250566 0x19e40f180570cea)) (q (w 0x740f4856b03d6 0x17842d280490cf6 0x22da00ec6530ce6 0x4433e801d0566) (w 0x22402280330026 0xb427340118006 0x24007883f001a 0x3ac00480ce8027)))) (q (q (q (w 0x118c17880370826 0x761d9848108fe 0x18ea016c2950bad 0x104424040338022) (w 0x11609580e0806f 0x108c21a802d0039 0x3e41da82c3036a 0xf2437f82c101fa)) (q (w 0xbac1b786ac8093 0xb0c37f82c1003a 0xecc076401d8792 0x3c086803500c6) (w 0x1bfc160801d015e 0xb0c01683c90586 0xcc02282c10092 0x4431680030112))) (q (q (w 0x104c27987a2803b 0xb614387351182 0x3aa019c0b101c5 0x230418d87a304b2) (w 0x120423f846305e2 0x11614387350766 0x120423f802d07a5 0xa1c39a83b3052e)) (q (w 0x12040c98232805b 0x34004814c8093 0x15e39a80490466 0x1e1a030c4f31199) (w 0x55c02e810d01ae 0x1cd402b80610806 0x38a02bc3cb050e 0x324007825f0322))))))) (q (q (q (q (q (w 0xca02bc057015e 0x100c12f80090042 0x54446440218196 0x17607e80f90067) (w 0xb04143873500ad 0xb0c016802100ba 0x7431d82870e6a 0xa00ec0110112)) (q (w 0x44316812b0746 0x1a42b14021803a 0xc140c1823280af 0x1760af8159087a) (w 0x10ec24582450589 0xa1c02e802d078a 0xa1c02b8002805b 0x7ac016863680af))) (q (q (w 0xe1c1c9839503c6 0x18c4315859d00ee 0x15c09585d50c52 0xa1c01d863b0006) (w 0x18b4044801d0042 0x1b14307401d8022 0x8631680030256 0xe5c020808305a1)) (q (w 0x18a4318812b00ee 0x12fc24a402d8baa 0x2dc06280c104be 0x128425e8113022a) (w 0xff41ba846e8077 0xd341a7845509a2 0x148c2a583d50d7a 0x98c13885470076)))) (q (q (q (w 0x4ac03b8721072e 0x1e0435e403b83c6 0x138c35986e908ea 0x18dc01d82cf09be) (w 0xe5c01681e303d6 0x18a4318862b0c72 0x74010812b0baa 0x4600180110c5a)) (q (w 0x56c11282790f45 0x1a1c3d0837c803b 0x137434182cf0976 0x1a9c259856d03d6) (w 0x1864063845f099e 0x22ba010c0770cfe 0x1cdc2f288930926 0xacc1be82830806))) (q (q (w 0x198c03b80210d0e 0x8600886710006 0x8408e86f30b4d 0x46008862f0022) (w 0xfd2010c46b08fd 0x172a016c19d031e 0xa5401b403b8022 0x9ac1cb8474806f)) (q (w 0x1854135866c8083 0x1ba414a85b280af 0x138427185c90e76 0x4d41a982d11116) (w 0x1f8c2cb85c70b7a 0xad415785bf0b6a 0xacc224405d8566 0x4d4407853c80c7))))) (w 0x16d42cb85bd0b92 0x17403180698b7e 0xad415780110006 0xbb)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,864786796234940447),(9,5050916747323688632475662165540966),(11,1540295399897227286),(13,827042477460455760500823244872),(14,8486344547654174097561),(16,623997043402050974995499638963),(22,127008761127081),(23,9150666051479267508390),(24,3925385817382702699704222881551757502893400078),(25,828762946549137542),(27,1121528812863299737),(29,1135012670891827265),(31,9298280534815652061385),(32,113643491624268673533354039),(34,5132066185525405829031325292822681),(36,75263602102221206694822057),(38,15167873163),(39,1085497266192908432),(40,1062973769357050028),(42,2007261),(43,1116992768381034553),(45,1139536062601035930),(46,5131925055222955668821414345449520),(48,68915560944110687472648338),(52,5030634323817316141378455130726430),(63,11678122127),(64,9150670557827942441133),(67,139104395952309),(68,105564794527897),(70,68915671624570731414888598),(73,62870636513462784874889232),(80,954869236089905301),(83,1121523865061089449),(89,8412526040113757683728),(109,34156139369260889183739936),(115,3579060207452397232153),(121,1121528813870317752),(122,19948530528354027813552134),(133,1135009921240342615),(144,79167052046361),(153,702614870398582801),(162,55617339958289979032076423),(164,75264524425910794151272601),(166,91819019944070),(167,1026919682631098536),(168,98416089710726),(171,92918531571846),(183,792729753027223687),(191,1116992773347090489),(192,837770147146154130),(193,1035923583082487942),(194,1035927981128999046),(196,12215279762),(197,30226576963107594317611036),(205,16175087821),(218,837765199746654346),(220,1116998270905163831),(221,102814740168782),(243,9334989355580159500352),(247,819738700904062999),(249,3579060206902842753046),(250,10551893420373096783894),(259,68915893003520062491336849),(268,72542670448848202592682128),(269,1080969475564880016),(275,828762948898046099),(278,12987016787981637378080),(279,102266796671155),(280,100067639189650),(281,837770698043064486),(282,86441406191725022686732313),(283,15200639565083328266260),(286,9335174029561080512725),(287,59489727883929521748681010505543049230),(289,1121523315305275561),(304,68915671624575129729958038),(307,240188176125304193236190093329),(313,842273197286178962),(331,1139547609419391129),(336,1292624905967648790),(375,9187577558973266985127),(380,29319845686869884500394006),(381,12027736550504451858438),(387,1085473625417711761),(389,1121523865061040297),(390,1139543212178481356),(391,4462511427655165534861947929411616),(393,136903225057464),(399,181424519471114),(404,1504253408134668358),(405,1139547611097399465),(407,61146942257473754413815136910865662018),(408,1121523865061171353),(410,15168282794),(411,76473745668182069678473425),(412,1135039063398908045),(416,6774572421017909044438524787998786),(429,131951059804241),(434,16107839632),(435,12987016787981905813536),(438,14564253847),(440,1445708812606111776),(444,1932097572362125344),(446,139100771647584),(447,9187564043776204144816),(463,12987052816778052313120),(469,1139541013087813800),(472,128104850071694),(473,1121521666105114777),(479,1085473625417687185),(481,1121502421899804825),(483,842273197621723275),(486,1139547061072363632),(493,1139547610493149365),(494,1884387),(496,13282160193960348811304),(505,571996609764109550677930729494),(512,120960373448843),(513,100616656593031),(515,1085494517279621265),(522,1080992019110232232),(523,16980394189),(524,8523233532751855911081),(525,9335174027361922941128),(530,8296213655892576140887563882962958),(533,36574286124867380446691360),(536,16174915754),(543,1085492868750647441),(547,34155733468823776118824992),(548,1139547611097038878),(557,11437508292489815449622),(559,10551929453568162258958),(564,1139547061341618381),(565,9298262511619103187123),(572,76473450448203899634778257),(577,1085497268072095913),(579,138554573078698),(583,4464580488031405129753),(587,15089733908562725388294),(589,3246987283428125360142),(590,4169450593402942259232),(591,3514655),(592,3547439),(593,3350793),(594,3481873),(596,3514649),(597,3547417),(599,12987052816778589241376),(601,3383583),(605,1116998272918749241),(606,3547423),(608,3187015),(609,36574286156395326617550880),(610,194068164771872),(611,1445681871819456550),(612,3481903),(614,1121523315305160857),(615,2398288416358994722833),(617,1589801458478759958),(618,3449143),(620,3547447),(621,9335173933341664993310),(626,3547457),(628,2028448957264014187361744988487686),(629,1080944184179867760),(630,1116972981198831736),(631,3579060201952221806617),(632,15052993570294320398402),(633,1026919683100868776),(634,238048629882912),(635,3187019),(636,1139547609419415733),(637,4464634531228745654297),(638,3023183),(639,1116998272918667321),(641,3514703),(643,3383639),(646,3514711),(648,97318390063243),(649,23878056036510077672480790),(650,23879015370781403396653070),(652,138554908549300),(656,9298280537014742220980),(658,3383655),(659,594240538555090963789791887390),(660,3481959),(663,15839084683),(664,102816082608270),(666,139104597450972),(667,864757652734271518),(668,7121276478999942758446),(669,29319698112943136233275424),(673,102816284008602),(674,10552181672741024563231),(676,102816485294234),(679,1540347076943732758),(680,819754099772031030),(681,1135009373095297180),(686,15168258157),(687,544757093344018592313614000145),(701,810742502202212376),(702,792729752825897095),(710,824254950418882710),(716,1085463728873414798),(728,792729753094414482),(742,132502896615566),(745,26599578080260235488075790),(747,102266662387880),(749,864771402066083904),(751,842269899086766219),(753,98967590600790),(758,188570606698528),(759,931024605758134528723592339478),(761,138550546104488),(762,1085463728604979342),(763,34155733468823776722681870),(768,869287647553724561),(769,1040428282691272873),(770,869297544634892342),(771,132506990543021),(793,138548129570897),(849,12322934001327489499206),(850,1040432681274704047),(851,2398292919958622093326),(852,1445673074652561430),(853,1117019159009239136),(855,157784281055264),(856,19647110820264355939139598),(857,3449209),(858,4464634531777360625696),(859,3383599),(860,299615645461932311582263738393),(861,36574286124865180886564896),(862,12986944725439260139551),(863,13872496542763753201752),(864,2892063),(865,29319698112917294823948302),(867,29319661219450040407744537),(868,1080943081916342302),(869,828762948495417479),(870,11806425149669892284448),(872,11475992606),(873,12886081569),(874,1657454962584191024),(875,132502896615563),(876,226503757856800),(877,10551974489564368805902),(878,139104396050640),(879,139104396001482),(880,16912719936),(881,1121523315976364201),(882,1286208),(884,3514721),(885,138548934352927),(886,3481935),(887,1508732266602610702),(888,1292586425543950368),(890,138548264124550),(891,2028448957264014187371642338213922),(892,1040432131049119914),(893,3383607),(894,279794095952431733781381193750),(895,16980418780),(896,3449175),(897,2810143),(898,1292581477405999126),(899,710650428004830577800832614425),(900,2547999),(901,1040432131183337622),(902,139103523545288),(903,136351656386614),(904,2892119),(905,106114751053870),(906,106115422953625),(907,14315123807345938333762),(908,102816149790886),(909,129755929600175),(910,3383631),(911,114912589840528),(913,1135044010932306022),(914,2744607),(915,1135012671227527324),(916,113651645161714295782432790),(917,1044962120432017583),(918,1040432130981970062),(919,14508844000472858901004302),(921,1121523314097201318),(922,16711983288),(923,842274297670213779),(924,1121528814205796553),(925,3481969),(926,98416425255046),(927,1654957),(928,123314123386407213708361757),(929,931034277164691447956013244447),(930,13872496542762679066649),(932,2398292928205697581070),(933,1040432681274695830),(934,9335079424827954888843),(935,139104396001450),(936,106394770402072395923513376),(937,139104060407989),(938,11745468558),(939,1085497268072161446),(940,8560226104488653357120),(943,2914878323463230324753),(944,13872496542762007986201),(945,788210208669253766),(946,1121515066820534441),(947,106115020226720),(951,12986944727638752886809),(952,136905573990569),(953,10551929440923711389721),(954,139104395854000),(955,139104597278893),(956,16926990841650492131688462),(957,1085497268139204777),(958,1121528813870252208),(959,29319698144468883111936022),(961,7626978365443625745080110658355225),(962,1292586425275514912),(964,837748703111815215),(966,26599578134303431016497166),(967,29319698112917294823981078),(969,26599578080260235488083990),(970,1040432681274515591),(972,132506721845421),(974,1062974868466008232),(975,8855473042675487817758),(976,76473745654666868521377937),(977,8486331036855090659496),(978,10551929453568162258970),(979,824256049930616982),(980,127558852821192),(981,1121530463808970968),(983,96718234826095207838384153),(984,127008760971407),(985,29319698112943135964528654),(986,1121528813870399654),(987,9664061455),(988,13577312602188029493265),(989,11437373169657520209951),(991,98417969029258),(992,1121528814205984976),(993,1504311682318065678),(995,101167352135815),(996,1121530462130938039),(997,106114214731921),(998,132506319167658),(999,26296202859679909463449614),(1000,12322934001327489499150),(1001,100954161410866409458188302),(1002,105557411618831),(1004,132506990485680),(1005,1085495067505336465),(1006,8412584591307564245127),(1007,68915892971992665942253714),(1008,8412526042313250930856),(1009,98967590600734),(1010,864790096045736000),(1011,102816283992218),(1012,1116998273120755879),(1013,127008760971398),(1014,1035933472713662528),(1015,101716571013289),(1016,96218878623886),(1017,139103389049005),(1018,139103388950701),(1019,1860030631871332366),(1020,139104396050608),(1021,124258371461295),(1022,1892581),(1023,102816753770665),(1024,1121502421899878560),(1025,623997044287575777866839122087),(1026,828762948562706598),(1027,1085466478122491934),(1028,132506319184045),(1029,16175112368),(1030,76473745654671270527910088),(1034,8560117965864955469854),(1036,16644243545),(1037,83569393999950),(1038,96768768655499),(1039,106114147655710),(1040,16711983256),(1041,14564303000),(1042,138553900851271),(1043,837770698042974374),(1044,7084252339176946802713),(1045,6863017558368784359593),(1046,136904768422069),(1047,79172421288017),(1048,1135039062660710570),(1049,564555066033151200969620537478),(1050,1116991675178483832),(1051,96768768712870),(1052,1067447680156934282),(1053,8412584595155787833512),(1054,1085495068780265643),(1055,124806650757288),(1056,8412557571359201657000),(1057,68915413320611904489603206),(1058,123615100178952994481725446),(1061,842269348726972551),(1062,68915671629080378624761991),(1064,101167351849095),(1065,824254950485901447),(1066,1017916331868340363),(1067,648580472037040158),(1068,1040432681274720431),(1069,69823878640316744065187990),(1070,1040437629345456297),(1071,842269899086971035),(1072,56630687883294),(1073,12953542686),(1074,1022418831984132266),(1075,1121521114201645228),(1076,68915524028100143802925194),(1077,98967590600782),(1079,1035927975088218151),(1080,1139516820677820584),(1081,139101174399144),(1082,139104932995265),(1083,1139516821080539304),(1084,100065758928919),(1085,98967590600800),(1086,12483493911),(1088,1035926881885814886),(1089,9150620988537844391975),(1090,279803768724178316658479456278),(1091,12322780866295170981919),(1094,1441214007527989280),(1097,842274297670230162),(1098,12322888959833724805134),(1099,810745251450986582),(1100,15167996043),(1102,1121530463808970936),(1103,1085466478122491990),(1104,15839371434),(1105,13577312602188029632529),(1106,616549754321222703099085709344),(1107,96768768655375),(1108,1139543212379472041),(1110,9335174032305966874710),(1112,1121523315305423032),(1113,100065759379479),(1114,1121498024323154006),(1116,6752197464743073595478),(1117,626472924366146514227314466984),(1119,1612380482799722566),(1120,1121523314298642585),(1121,6863017558368784343209),(1122,12282405030),(1123,1441218405574565920),(1128,102816149790862),(1129,157784281120800),(1134,12987642814168969183264),(1140,188022327369750),(1142,1121528812326486185),(1152,1121515067961442473),(1153,75264044959202359117283497),(1154,102816082411559),(1155,136905372786861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2067173,get4 s2067173 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2067173 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e2031c1eb0b8d 0x114c04c80970086 0x18c26d80688107 0xc15782b500ba) (w 0xec00885b70022 0x171c45285bc80bb 0x4d43f182830892 0xd404140638b2e)) (q (w 0xd4c2ac85c70422 0x16f41ec834d06aa 0x4d416884e30dd2 0x22a42e240698b2e) (w 0x224c386830f05ee 0x20c1a6835f0b7a 0x7a42e38559006a 0xe5c03481e303d6))) (q (q (w 0x4d439b80630b92 0x170c3f185970506 0xacc15a82af0b7e 0x22400880030076) (w 0xee00885b700ba 0x17616182c10bad 0x34004800f09d5 0x1a2c32d86f680c7)) (q (w 0x6f402840698bd6 0x2161ee80518842 0x46008803b0b81 0x101421783370db9) (w 0xfac15980128077 0x18fc3ea823e8027 0x8f448140998b72 0x1fcc3f28037052a)))) (q (q (q (w 0x191c1d982970c4e 0x1bb42948098813b 0x266287850b0942 0x19341ee84170139) (w 0x1fb404c838d072e 0x31c32486430c7e 0x193c32086110b72 0x159204cc0110bf2)) (q (w 0xd341aa84530416 0xfe4179849a813b 0x6341a683910da6 0x1fe436e84cd0f42) (w 0x4e15784050026 0x117a04fc2b30fc9 0x1b942cf811f0f0a 0xd4c04f84cd0722))) (q (q (w 0x190406380130c96 0x191c313864f055e 0x2642dc86110c86 0x442fc87d50c7e) (w 0xd4c0f3846e8027 0xe2c1ec8457069a 0x12cc35987010a2e 0xe5c08f845f096e)) (q (w 0xad4320859f018e 0x1844321864d0c4e 0x17e43ea863f0b72 0x4e00880130c9e) (w 0x1cdc2ed81b31131 0xacc3f282830806 0xf74313864f003a 0x167a00ec0110026))))) (q (q (q (q (w 0x1143f54099823e 0xa1c3ca84170dc6 0x1cfc11d87e4813f 0x96c206873d064e) (w 0xa1c3ca83f904be 0xf6c39f87e48163 0x5d402283f10642 0x230417e809f0162)) (q (w 0x4432782870f2a 0x116009801d0112 0xd4c325843d0139 0x1004380854e8113) (w 0x108c08a8489096e 0xc9c0d980b7023e 0xad42ed885b0b3e 0x189c32787370566))) (q (q (w 0x7400986470f2a 0x1143268641072e 0x17e43ea85b90c86 0xacc313401d8022) (w 0xa0c13c87e50c9e 0x460088013003a 0x4e15182a7029d 0x7615e82b9107d)) (q (w 0x72022c2d9041e 0x175a022c045051e 0x155a04ec2bd0572 0x171a04fc11f0252) (w 0x1bac2e540b190ae 0x30e0078060816b 0xc1a067c31d076d 0x4cc2ac40d78286)))) (q (q (q (w 0x1dc2db40d9813e 0x1e2431b40df8c56 0x3961bc84ca81c3 0x19f2074c2a70be5) (w 0x3c616c80ed8216 0x14207cc3e700a1 0x4431d842f008a 0x70430085d6808b)) (q (w 0x3f600882b905b2 0xe5c1fc83311105 0xd241ec82f30722 0x1324376851703a6) (w 0x117c07fc4b90966 0x78c30785b70c5a 0x1edc15f80d906b6 0x18ac16c818d0332))) (q (q (w 0xc02280fd0432 0x53a022c62f0022 0x20fc028883107ce 0x116022863a81fb) (w 0x1f64386846906c5 0x1441f188750eea 0x41e16b8105885e 0x13e219804f0e7d)) (q (w 0x1140a181070c75 0x128c01841078022 0x129437685170e82 0x61c25c84b303e6) (w 0x117c06381ed04ce 0x158c2eb859d0c6e 0x34430786290c62 0x18ac15c82bd0006)))))) (q (q (q (q (q (w 0x4fc08b862d0b6e 0x50c08380030f6e 0x18bc31d8011008a 0xa2414788768063) (w 0xc631d80110062 0x13cc21383b50025 0xa9c405883f029e 0x50c1098601054a)) (q (w 0x1c5415580f08027 0x21d415285f2808b 0x41e022820f0412 0x42600882ab0061) (w 0x117c085c6c10ea1 0x181443d809f0bc6 0x41c08482a510c6 0x83c10487b70552))) (q (q (w 0xc0188013008a 0x4a42b740138022 0x27e15280e8808b 0x3a601880110556) (w 0x56c0cc85210661 0x41e14780f1051e 0x38c07583810141 0x45407780b70546)) (q (w 0x3fc33e40a18226 0x7441c880e481ff 0x28405b81a301d6 0x28616c81e3022a) (w 0x3fc28b87510cc1 0x6640c680a10966 0xa3c16c81e3032e 0x3b43e5835b0556)))) (q (q (q (w 0x1edc15480d9020e 0x1a1c43182ab0f96 0xc400980030556 0x142009c01101d2) (w 0x30a018c42f003a 0x13ca027c80b009e 0x13c0e0883f01f2 0x1d44316404f8476)) (q (w 0x172c08a84b30a2e 0x42c08a40a18f6e 0x524050862e81cb 0xc400182d9022e) (w 0x35c027825d016e 0x286008801304fe 0xadc40f804500c1 0x172a022c27f01b2))) (q (q (w 0x1edc02280618e5e 0x11639f827f01ae 0xadc074c11b0b4d 0x170443d856d0a26) (w 0x2840f180450cc6 0x59c0a683270e7e 0x96c3e380b70192 0x35c018804f04ba)) (q (w 0x44009800304fe 0x1441f380c28063 0x18200ec2b9003a 0x78c00180b501be) (w 0x8ec0b3825d016e 0x7407e82b7118a 0xc4008801304fe 0xaf400e40458382))))) (q (q (q (q (w 0x1f2407280b0803b 0x2dc06e867d00c2 0x91411d816704ba 0x1edc08b827f118a) (w 0x532027c0030286 0x97412d87c70192 0x97c0a2873c80a3 0x384377834680c3)) (q (w 0x14403081670c56 0x6f439f852f063a 0xd6c02780fd038e 0x50c3db813f0062) (w 0x74001804505b2 0x18bc008801304fe 0x108414d87a2803b 0xba41f283e70f52))) (q (q (w 0xa9415380c3107e 0x44009827f003a 0x4fc41582d8803b 0x55a018c15b04fe) (w 0x225431a4045864e 0x140c315862d009f 0x5d407081d30996 0x1edc1ad882702ce)) (q (w 0x1f2c13f81050c5e 0x4c0018031058e 0x740ad81590022 0x740ad827f1056) (w 0x3c2018c0110026 0x146155827f041e 0x6cc297833900a5 0xaac02881570206)))) (q (q (q (w 0x9fc39b804502b2 0x1f2c03f80310806 0x460088013003a 0x4e21788a90109) (w 0x7615e82b90185 0xc609581250b05 0x14609581390af1 0x186092811f0aed)) (q (w 0x1842bc812f0b2d 0x18e346806280c3 0x21611a83530f09 0x20642c086370c56) (w 0x28631681cb0022 0x72c050820f0025 0xaf415c85d70556 0xbdc34a40138556))) (q (q (w 0x1dc04285d30143 0x72c00885810c56 0x12420c83910c5a 0x21d415582b9003a) (w 0x72c00880131042 0x9dc13e88728027 0x218c2db40138026 0x72c00880610026)) (q (w 0x8d43204013857e 0x148c042c4bd003b 0x37616187e48163 0x37e1a683530eb1) (w 0xe8406f80b107b1 0xa140ca819d0c9a 0x72c00880310b06 0x38412080dc81c3))))))) (q (q (q (q (q (q (w 0x37600985b90c7e 0xd4c1dc80870c95 0x1932070c3d907aa 0x3841c883a109f2) (w 0x18fc00e84b30a2e 0x4c2dc80310b06 0x37606e81cb0022 0x192c2b282110ee9)) (q (w 0xf641a6835306aa 0x442dc80310c7e 0x3ae1cc864081cb 0x1f94042852301ca) (w 0x160c31f82c301ba 0x4400985b90062 0x3ac1ec40858396 0x160c04480b101bb))) (q (q (w 0x2260e580110062 0x74259851701c1 0x72c00885830062 0x2c600985b90c7e) (w 0x1934070c27b09f1 0x160c05883910742 0x2c60e580110026 0x84406f819f0105)) (q (w 0xd4c1aa864b0aca 0x2c43f280dd069a 0x22400e84b30a2e 0x160c0188085028e) (w 0x4400985b90c7e 0x15bc05940138396 0x165411a85ca803b 0x2160e580110107)))) (q (q (q (w 0x2262ca83990cf9 0x23b204fc09f0c75 0x50440040b1841e 0x50416c40b3841a) (w 0x2c434e40dd841a 0x19bc1ec8353069a 0x19f4042866e8163 0x19f4041866e810b)) (q (w 0x2c4041c523097a 0x22404f81cb0022 0x200a058c1cb0022 0x2dc39440df90b6) (w 0x1f6c1fe819304be 0x1acc380869d04fa 0x2141a68751096e 0xf641a9867d0d3e))) (q (q (w 0x2c440c809f0cde 0x4404181cb0022 0x4dc2bc40838396 0x4942aa40858252) (w 0x374042c0850ab2 0x27c13e808300c2 0x4c32781cb0022 0x20e17b85d28027)) (q (w 0xd542b1409f80ee 0xf641a9869c8163 0x1dc1a986c281bb 0x3ae153884081cb) (w 0x3b628b83550fed 0x210a078c1b3084d 0x89a07cc00d0012 0xe6433c40fd8192))))) (q (q (q (q (w 0xc5401c40ff8b22 0x20e201cc08f012a 0x91c0f7408f8392 0x17615a805c812b) (w 0x21a201fc2e9007d 0xa140244105837a 0x41e09384ce8093 0xfa084c80b06fd)) (q (w 0x56c024403f8622 0x42e0a882a28093 0x4a086c1bf029d 0x4de34381338596) (w 0x17120a0c2ab0c5d 0x1bb444a414590c2 0x172c08c85ae8293 0x54e47486528297))) (q (q (w 0x34007814d0fd5 0x5b438c400f8012 0x596115815082ab 0x5a631683970c5d) (w 0x17020cbc6a50005 0x36606c856d01d2 0x3a634383970cf9 0x183208cc1190b4d)) (q (w 0x69c0ee4137826e 0x67e0ad88c2833b 0x1a0a0dbc1c70aa5 0x6fe34d8679072e) (w 0xb620e4c1690c71 0x6940a741d183f6 0xc402885b883a7 0x79e159874c83ab)))) (q (q (q (w 0x7a615181a30e91 0x7b625984dd1119 0x38a0f7c4c705a1 0x16e2057c0af027a) (w 0x6c444c40998132 0x6bc11582a281c7 0x4d40958596827b 0x4ac2db40998132)) (q (w 0xd405742098c4e 0x2be03c8598806b 0x42e09e81af0215 0x7fc09ec16d03b1) (w 0x2062198080841f 0x74a109c7ed0c7d 0x74e0ef81e1032a 0x113a10bc1ad0545))) (q (q (w 0x22ca10cc3e507ce 0x70c0324095812a 0x6e60dc86108387 0x876093811d0aad) (w 0x1702111c06b0ae9 0x216042858b0242 0x198c31f813b0ad1 0x4ee03586da8243)) (q (w 0xd5403680ed07ad 0x3b620880a680db 0x89e14887651001 0x8fe3e582b70be5) (w 0x17020e8c28f03a1 0x26432185a7023a 0x92610284068133 0x171a128c42f0fb1)))))) (q (q (q (q (q (w 0x15f2132c5bd06a6 0x8442eb426782fa 0x1c9436d420b8416 0x9fe0b8873284e3) (w 0x1562144c2b10019 0x113a098c5970262 0x874098428f8822 0x19c0b381da8263)) (q (w 0xb4c08a824f03c6 0x76e27284bd09b2 0x984420824104b9 0x5b43f7825e843b) (w 0x8c0f0421d843a 0x546115825902a2 0xa14bc02310a5 0x77400141d383a6))) (q (q (w 0x21e404a85b4853f 0xab603b85d2812b 0x16f2158c703071d 0xb0633086150f9e) (w 0x452012c0250309 0x78c0cb418580d6 0xb4444682cf04c6 0x1dc05e86a6832f)) (q (w 0x7dc41b42c383d6 0xb1e39287d0858b 0x332164c195033d 0x13a2165c0050016) (w 0x181a16bc3770136 0x7143be42e3887a 0x26c08841c58f82 0xdc204dc0b901a6)))) (q (q (q (w 0x1abc08940b986a6 0xbfe233848a85eb 0x14c2182c3530f65 0x28c151430782f2) (w 0x14440f0430f8456 0x6b412c884103b2 0x5e4115814c862b 0x150a18cc25f04ba)) (q (w 0x13f41a3431b8312 0xc9e00986428647 0x4424083130751 0x104422881ff032a) (w 0xd7c1ae841a8663 0x19c03b81d2866f 0xce6120847e83a7 0xabc2f1435988ca))) (q (q (w 0x24419435d8c5a 0xd7e2e6800d801a 0x53e14a828d029d 0x6e2146c8b107b9) (w 0x48c11a417f82fe 0xa5607785148373 0x21aa1b5c42f1019 0x1eac232832b120e)) (q (w 0x18ac0d5874e86e3 0x3b4070886b07ba 0x3b6333836a81c3 0x7ba070c37101c1) (w 0x4840d785fd10de 0x1ce40f1843f0c56 0x3b40d182e704a2 0x10bc31f86670e9e))))) (q (q (q (q (w 0x3861b880e107ba 0x73c35b84dd0599 0x6bc2fe886f03d6 0x98c210862b0346) (w 0x21ac20980a70902 0xabc070866b0c7e 0x18ac20b86670836 0x21aa076c62b0566)) (q (w 0x18ac24282af0ee2 0x3b61ee80ed086e 0x48642f860300b5 0xd64435840d0615) (w 0x18ac0d782b30242 0xacc31541218cce 0x1bf422e838e839f 0x168c26e812d0a0e))) (q (q (w 0x198405f82b5059a 0x18ac31f866b03d6 0xfe417985870c2a 0x13342408263031e) (w 0x73c435840d0486 0x4842fe862b055e 0x2012076c0e101da 0x18fa090c28502da)) (q (w 0xec41fa405780ae 0x150a017c02f0f62 0x225c0ec41cf81de 0x8ec003800b00fa) (w 0x44c077862d0546 0xb4426e84b30b7e 0x12020f7c0670c82 0x178a128c25f06da)))) (q (q (q (w 0x76430183f10f32 0x19f2166c1af113e 0x19c2185c62d0556 0xdc61858641026a) (w 0x169431682b50cf9 0x102422a437186e2 0xdde120882c86eb 0x178a1bcc02705f9)) (q (w 0xea21bdc2a5054e 0x1f0c1fc437f8022 0x7840cc80670703 0x7621c1c1710c06) (w 0x1982012c1dd004a 0x9a4358438580ee 0x185c1b88589012a 0x2ac11843878b7e))) (q (q (w 0x441c283868157 0x19040f585bf0bfe 0x1c6a185c5ff0616 0x106a1c2c4350642) (w 0x11fa146c421051a 0xecc1c3c28d090a 0xc2c33a81af070a 0x9a42c484ff04c6)) (q (w 0x19f431686410c2e 0xe4e1fe88a2871f 0x19041c783710db1 0x44c0338530872b) (w 0x3bc42f85bf031a 0xabc11085e30a86 0x1bec12581af0566 0x185c1b883950966)))))))) (q (q (q (q (q (q (q (w 0x19f41c7862d0616 0x20c442e83dc8497 0xa9c0d782ab06f6 0x18b418584430496) (w 0x6bc38981d88497 0x59c316830b0396 0x6240e7437b8496 0x12cc2df81ef0226)) (q (w 0x19041b882d109ba 0x78c298806706f6 0x59c31681af03b2 0x1d3a0e7c30b0496) (w 0xc241bc41ef835e 0x5c41ba81df07ee 0x7bc316424b8812 0xc2633e81cf0cf2))) (q (q (w 0xf7416682af0cf9 0x73c33c862d0612 0x130400d8660859b 0x11c418183e10a5a) (w 0x19c2181c31d08e6 0x118429a83b907ae 0x1ba433d84ff0606 0x138c195871d0d66)) (q (w 0xb4418684dd09be 0x78c320834d0666 0x102445484830dba 0xabc15985e3030e) (w 0xf741f5867506e2 0x19e4217862d0846 0x1d7c3304303839e 0x19041b882110ad6)))) (q (q (q (w 0xb342ff835d1152 0x68c1ee81cf0cf2 0xaac31683030356 0x146407942118c5a) (w 0x84433e4303913a 0x4440c86b48423 0x15ac19b867b09fe 0xaac23086410ebe)) (q (w 0x19d41b8862d0a6a 0x73c33c842f0bfe 0x1b42b541a38346 0xee41e0843f0ce2) (w 0x107c18e86610346 0xdc433e874f085e 0x17fc0e786790cea 0xd72036c211059a))) (q (q (w 0x1dd436e81ab0332 0x73c33c867d0e9e 0x1b6036862d0422 0x68e26e85410f05) (w 0xf620d5c4570711 0x1cf42a141cf8732 0x16ac154864a8423 0xaa6341811f0256)) (q (w 0xb3615782b300c5 0x3ec275430982da 0xc2434e40f781ee 0xc261ee885481f7) (w 0x18a185c0fb0e96 0x9040ec87ef0382 0x6b407dc0fb0667 0x6bc07d83190616))))) (q (q (q (q (w 0x18c0ca815481f7 0x78403c821e82ab 0x552185c1ad103a 0x69419941558482) (w 0x96c07d825702aa 0x47435482d082ab 0x340f182a50c96 0x171c34687550b62)) (q (w 0x3dc02385ab01de 0x5540b6817909d6 0x3ec18780b70546 0x171c09386a681ef) (w 0x78c3ef85710c96 0x7640a8806700f2 0x3dc112825903c2 0x3ec18780b70d1a))) (q (q (w 0x148424040f7835e 0x90c1b6827e81f7 0x5460188642823b 0x3820aac1ff0c05) (w 0x104c2eb40e1861a 0x90e191844a834b 0x1b72105c20b0ee9 0xd9a12bc7750332)) (q (w 0x634298430f898a 0x22e20eec1af03ba 0x78c45443198196 0x3bc0f681128647) (w 0x1d82089c1eb03d2 0x117427d4017802e 0x1dc18241ed88b2 0x31c158845e8667)))) (q (q (q (w 0x23c45080648563 0x3ec0cc81d880cb 0x23e39a84f302da 0x3ae12a873501d5) (w 0x23a19bc2ab026d 0x56419b82ab0536 0x23e12a822501d6 0x3ae08e82590611)) (q (w 0x1a9418181c10615 0xb9c18b8020823b 0x95411280fb082a 0x7e439a84f28043) (w 0x3ac08e802103b2 0x6b412c8255044a 0x7e42794021811e 0x89410781d9011f))) (q (q (w 0x214412c853081d7 0x70a08ec25502ca 0x51a048c091056a 0x8340488159856a) (w 0x19c4041858a8123 0x86a041c6810b82 0xc04186dd0266 0x38410d41c3810a)) (q (w 0x1edc0e186630266 0x21440d080030122 0xe4418982e50e6a 0x1fcc0044091862e) (w 0xfe407d83dd0122 0xac00f8259062e 0x32c12a811d0e6a 0x1fca048c22502ca)))))) (q (q (q (q (q (w 0x104c205800907ba 0x24423f848108d6 0x59417382550e6a 0x81c16c4091844a) (w 0x48e09181508343 0x5460ea858b0b82 0x68608b80850342 0x20c17883910479)) (q (w 0x17043438077082e 0x1a5404f86788107 0xe4422385c70b22 0x70e20b82f1047a) (w 0x22433e88250665 0x4c0e185cb0d3a 0x209415640838106 0x172c044867d0b2a))) (q (q (w 0xdac04141c38d0e 0x24408e80030386 0x95406587350342 0x24a041c16507ba) (w 0xad40cc810700ca 0x118c23e80130536 0xdac27982f106c2 0x198c33787f3082e)) (q (w 0x214405b82250b7a 0x95439a8091003e 0xc0b2808307ba 0xb0c2ca401f823a) (w 0x1a742e5867d0cde 0xc15986870026 0xfe4206883f080a 0x4740d0801f07f6)))) (q (q (q (w 0x96412a82250e6a 0x4e0b2802b0196 0x3ca00fc1ad01d5 0x108c1ee8325061a) (w 0x4c0d9874f085e 0x332015c2550e6a 0x6a43e640658766 0xc0c20883dd09e6)) (q (w 0x1cd4112802b01f6 0x1a0a015c01304aa 0x84009408381fe 0x4c0d681e08043) (w 0x10c19d409184b2 0x15424280910096 0x120423e836500ca 0x14115819903fa))) (q (q (w 0x95439a81e70056 0x48400180210026 0x4c12a873503ce 0x332010c0030042) (w 0x840e580050022 0x221a009c22b0026 0x1a0a010c1f50e4a 0xe2015c35b105e)) (q (w 0x60a01cc00500b2 0x3ea021c25f0606 0x13ca02cc2850822 0x12c11280590e7e) (w 0x202c04582188097 0x17ca025c07f0096 0xa74029406582c2 0xe41b1871f00be))))) (q (q (q (q (w 0x12c01f81c1028e 0x19414484f30352 0x16402182870502 0xe61128013000a) (w 0xe40e283dd0f99 0x16403284f30352 0xd8c10c4039844a 0x87201fc2e905da)) (q (w 0x6b4057803f0dae 0x17ca01cc0130072 0x4c112825f050a 0x94c39a80de807f) (w 0x14ba01fc013007e 0xe401f81a9038e 0x17cc0fd813c8073 0xa9c14d8137044a))) (q (q (w 0x6bc210403f8556 0xa940b680c28087 0xfc12d82a7066e 0x12e1558692807f) (w 0xb5441d403f807e 0x4cc29c405384fa 0xa9c13e827710f6 0xfe01f804b00a6)) (q (w 0x7ec0b6827d1009 0x206a025c03f013a 0x18ea029c08306a6 0xfc3174059857a) (w 0xfc025863a80bf 0xc099805e807f 0xd5c1a4403f807e 0x17e10082d88097)))) (q (q (q (w 0x1961cc80bf0719 0x1afa009c01304bd 0x1dc089407f872e 0x2461cb83d48117) (w 0x96a049c20508a9 0x5cc14280138026 0x2be1f3810c813b 0x167c2dc811b0ac9)) (q (w 0x34409140bf8262 0x3461e6869e819b 0x11a206fc27901f9 0x71c02140f3878a) (w 0x3f612b847881f7 0x92a070c87501c1 0x9ec45d40ff83fe 0x3d401e845e820f))) (q (q (w 0x3d62028108807b 0x85a084c3970855 0xb1c08a410d8206 0x46e29b85b48227) (w 0xa08ec1e3114d 0x4860338077033a 0x162a091c2230b95 0x13ca08cc0610232)) (q (w 0x9d431c41318476 0x6343d341338b02 0x1c005807c826f 0x51e15485c6827b) (w 0x1a6a08dc11b0b91 0x5ce310864b04d6 0x6761a387d1105d 0x61409081f70ac5))))))) (q (q (q (q (q (q (w 0x7f40b741a1822a 0x171c03b866a82df 0xc03381dc8353 0x7fc04741ad822a) (w 0x71e17b8388811f 0x2be20f80af084d 0x9e406f86cb0065 0x286050866a81bf)) (q (w 0x58c0ae81610bad 0x1cfc13f85d683ab 0x10d41e2837f0ea6 0x18ec17282eb0642) (w 0x183c11d885883c3 0x189c167826304d2 0x684033800d0572 0x9fc27284bd022a))) (q (q (w 0x39431a85230006 0x49417982f7045a 0x160443e835301ce 0x18ec18683b30c6e) (w 0x18b42db839103aa 0x157c2b141e78c5e 0xbf4003816f06de 0x1d4c1ee85d703c2)) (q (w 0xf1420b837f0e7e 0xb941758321086a 0x18ec2db862f03ce 0x6d20b7c62b0722) (w 0xbf4002802703be 0x12040c7819507f2 0x175c20b83dd081a 0xf142118753037a)))) (q (q (q (w 0x18ec1728321086a 0x9fc31a400582de 0x19c2e982f305ee 0x16040a881df0732) (w 0x53c0c78291032a 0x118c17884130902 0x18ec0d385d70ee2 0x18ac002816f03aa)) (q (w 0x9e317862d0b6e 0xd542b180fd0c6d 0x12cc28b83d9069a 0x2f4092823501ca) (w 0xc00885810732 0x16dc31581d50c76 0x175a0a7c62f0c5a 0x12f438e83830342))) (q (q (w 0xbdc29185170c6a 0x16dc315877f07b2 0x63e0a7862f0c5a 0xd5431b820b0ac5) (w 0x63c1a681a186a6 0x16dc315863b017a 0x18ea0d3c62f0c5a 0x686317862b0342)) (q (w 0x12406184370519 0xd340d041b5850e 0x6d430780c7031e 0x75431d81a70b02) (w 0x18b42db800502de 0x189c15f859c831f 0x16dc31d812b023e 0xa4c1c341a18c5e))))) (q (q (q (q (w 0x140b781d50c76 0x10dc0d282f0834f 0x120423f828d08c6 0x140b781d50c76) (w 0x14143e88636834b 0x48418e862703b6 0x70439f84770ff2 0x98c3f785d70eee)) (q (w 0x183c06381a7034a 0x63c1cc8581036a 0x16dc315800503aa 0x53c0d0862f0c5a) (w 0x9c31d816f06b2 0x5bc31d8359029e 0x109c3f783aa800b 0x53c01381a50846))) (q (q (w 0xd6400283ad0c76 0xe2a002c16f0c76 0x18fa013c24d08ba 0x22fa090c64b06a6) (w 0x1c440e3414f87fa 0x8d40d6416f845a 0x19c03b829e831f 0x68e1cd81a28343)) (q (w 0xe2a046c58d0119 0x69628386fb08b6 0x12e2096c12d0b4d 0x6141aa806b0292) (w 0x19c48286268293 0xd3436e864e834f 0x6b606683a107b2 0x136436d81a7049d)))) (q (q (q (w 0x4820d3c0bb097a 0xf6423a83fd035a 0xe840d385230a96 0x3340bf86110c9a) (w 0x1b7409041a78b06 0x152c23a83fd0c9e 0xb5a0d6c34d0742 0x6403781b58602)) (q (w 0x44406a80d3049e 0x12f425584d90db6 0xf641ea832d035a 0xe842ec863d0c8a) (w 0x1d1200cc0bb019a 0x1364359824d08b2 0xc00c85230a36 0x19342c180bb034e))) (q (q (w 0x85200cc17f0c22 0x16e2066c77504ae 0x1bfc09840198032 0x69e39385428263) (w 0x1ed205cc0b90d99 0xe020d6c0f9107e 0x1ee20dec06703ae 0x6bc24341d789fa)) (q (w 0x77e05d81f483b7 0x78617b83970719 0x14c2066c2e30199 0x452011c0290046) (w 0x19c0ec82210542 0xa646881af0a86 0x3fc0aa84091079 0x8e438540ff83fe)))))) (q (q (q (q (q (w 0x7ee09f81d083cf 0xbec00d8001063d 0x1c5c1a084c109ee 0xe7c1ce83bd065e) (w 0x1cec37483d907ae 0x137427084e30e3a 0xa9410f400186a6 0x219200dc1c102b6)) (q (w 0x9043f242078382 0x3ac0aa81f910b2 0x5ec0ec803f0c8e 0x764103885882ab) (w 0x704420420782f6 0x5ec0ec8647032a 0xe0a0cac03f035e 0x2fc1ab81850e4a))) (q (q (w 0xc5432782b50aca 0x214405b803300f2 0x18fc2dc81950e96 0x5ec29886470456) (w 0xfc0d781550c96 0xa5c02685da817f 0x1c2c2a182070146 0x13601f81af017e)) (q (w 0x28e3dc83fd0379 0xfc2fc804d0c4d 0x2fe0eb804a809b 0x162a01ec03d0221) (w 0xadc2bd405180a2 0x18520aac0b30576 0x1dfa0cac56100d6 0x145a0dec2f706aa)))) (q (q (q (w 0x69635d83d9034a 0x20d20abc17702ad 0x28a0bbc1370382 0x45425c873b0dda) (w 0x1a6c1ab8177016e 0x5ec347801f044a 0x15cc09381e300ce 0x72c02685c900f2)) (q (w 0x1e60f181d8803f 0xd5c24e84290841 0xc1c03d8573024e 0x3ac03c869b0b92) (w 0x62401f81790c9a 0x1c1ee866d0d1e 0xa60fe802880f3 0x172403e867b018e))) (q (q (w 0x1934342813503ba 0xacc15585ad106a 0x188c114869f056a 0x38c03c84ed0456) (w 0x20d203cc2a307ba 0x20d2051c5490566 0x6bc2a481dd0eaa 0x6bc051869e81d7)) (q (w 0x8c3a581888147 0x3ac151807d027a 0x1e430181fd0fde 0xf1a0bbc1af0146) (w 0x28c3018177003e 0x19b403c82a301d6 0x49c17a401f835e 0x6c3ee80798c9a))))) (q (q (q (q (w 0x1f409e85b103c6 0x3bc34780670b92 0x15cc0d7801f008e 0x1ec08084ec8037) (w 0x6e00f80470036 0x7c0d7820510bd 0x80c03c40478036 0x15cc09e85b103c6)) (q (w 0x3bc033801b008e 0x6e00f85c9035e 0x43c42281f30e81 0x1442c1404780ea) (w 0x554092881e80eb 0x1e603080850166 0x32042c2010785 0x20da051c1fd03ee))) (q (q (w 0x1bc40c240b383f2 0xabc2e540eb86aa 0x17e0a1805e821f 0x14ea083c15b020d) (w 0xaac312412786a6 0x5de157855082ab 0x62611a83990f09 0x21c20e0c2b30009)) (q (w 0x4e409641d782c2 0x4b44148642825b 0x1702096c3c900ea 0xaac2ce406180c2) (w 0x4be09683c9025e 0x4be09781410259 0x4bc0a0c2ab0b01 0x8ec117412d825a)))) (q (q (q (w 0x5ec41b87e0825f 0x1a720fcc28303e7 0xd3431987230126 0x6c60d887628127) (w 0x7ca0fec3270099 0x219c00741f38ffa 0x3e3fe828504f6 0xe44103c24508fd)) (q (w 0x5740b185f28417 0x4d4187420d82c2 0x1bfc02e83b90b52 0x5840b1815d0fca) (w 0xc0f586670cfe 0x1f941f383e30086 0x1a340b0816302ba 0x14d202ec1d5041a))) (q (q (w 0x58c2f980af075a 0x5841f4815d07c6 0x5740b181d700ba 0x58c0b0815d0be6) (w 0x2be074869e80bb 0x3a62db81250b01 0x4d602e82bb0fc1 0x1c320aec05d05e1)) (q (w 0x174004416180ba 0x58e02e841a8013 0xeca0eac05d0619 0x17427941d780ba) (w 0x83e02e87e0841b 0x213210ac05d1081 0x17441d421780ba 0x41602e81048433))))))))) (q (q (q (q (q (q (q (q (w 0x98210dc05d10b5 0x1743ce421f80ba 0x16e02e805a8447 0x30a07ec05d01f9) (w 0x17401d40c380ba 0x89602e835e8077 0x8720e9c05d03a5 0x174006421d80ba)) (q (w 0x38602e80e0801b 0x23207cc05d01f1 0x174047408d80ba 0x6b602e81ac811f) (w 0x7e2051c05d0145 0x6d406a405d80ba 0x93a069c32d01a6 0x12a427182d3039a))) (q (q (w 0x1bc039826901a6 0x18fc32886650bba 0x2ec0ef86db0222 0xf541ec86fb0966) (w 0x21c403877480df 0x172c1a686c90772 0x1ce1cb83d907aa 0x57c13d82170025)) (q (w 0x194c063815281a7 0x80c0e8813482bf 0x49431e8585056e 0x4d20dac1170256) (w 0x4d610181fb056e 0xd5409d87250689 0x4ee16e82db00d6 0x1dec301841d0059)))) (q (q (q (w 0xefc15b820f0812 0x161415d813b0ace 0xb63288203026a 0x81446380f50cb9) (w 0x8942b384e50482 0x23a4033806b0a1e 0x194c07f80c70562 0xb6c0da802d0c7a)) (q (w 0xb632a865105be 0x159c10288d10c51 0xb6c158806700d6 0x168408f865305be) (w 0xb632a8651005a 0x1dc44382710b09 0x194401685fb0022 0x16ec16e82db0caa))) (q (q (w 0x19c2988628805b 0x14a41a583ef02ce 0xb7416d850b0dda 0x7bc32f40f585c2) (w 0x47e01683dd0c52 0xb6c32888870b75 0xfbc295850305ba 0x17ec0b582db05c2)) (q (w 0xb60168659023e 0x142c37686a30ca9 0xb7416d85bb02be 0xb6328802d0cb6) (w 0x442c280bd0041 0x194416e82db0bf6 0x194407a81528043 0x3ec10e40f58cb2))))) (q (q (q (q (w 0xb43098629035e 0x3d61ee80f5016e 0x16ec09580210ca5 0xb4309803f0c7a) (w 0x3d607a80218caa 0x12f4169811d0229 0x17d42b3411d89ca 0x1a8c1aa80670cb6)) (q (w 0xb7416d83430696 0x14140f184f4823f 0x5ec0d7811f03b2 0xfc31e85bb0256) (w 0x18a407a86510caa 0x86010802d0c26 0x38c08581010299 0x6ac03f402d82f2))) (q (q (w 0x14342a0862f0392 0xbdc1f6852b0a4a 0x18ac31c862d07fe 0xf740b3802d000a) (w 0x115c261407f87d6 0x16dc09580f582de 0x189c31781c906a6 0x1431c83ff007e)) (q (w 0x3d208fc62b0c5a 0x42a07ac35307fe 0x87209dc0e30376 0x76c3f9813b0046) (w 0x170209dc1af0886 0xbdc0858099052a 0xd4c015867100f6 0x19c0f1813b0486)))) (q (q (q (w 0xad40ec8429063a 0x76c02187fb0a62 0x38c03f811f035e 0xfc1f583dd0886) (w 0x1a1c155864280f7 0x6842a480a280ff 0x27400440a380ce 0x27607b86368013)) (q (w 0x88a07bc63500f6 0x3fc0ae816105fe 0x2cc21780f30eae 0xabc11140b382f6) (w 0x10bc45482b301e7 0x114c0d180d08217 0x1a1c0c4834d0efa 0x44085867d0b2a))) (q (q (w 0x2b411b411f8396 0xdcc034818b04de 0xd443c6845708ba 0x1af41ea80bd069e) (w 0x20c33c85910d06 0x4428b811f0d16 0x134a034c0210396 0x49421583d508b2)) (q (w 0x2b61d0826d0176 0x3209dc4351141 0x6bc0ee87550a92 0x2dc12f809482a7) (w 0x5d412883f882bf 0xfe20b5c40d050a 0xe3403382f30762 0x145c25e850708be)))))) (q (q (q (q (q (w 0x5be06381710a46 0x1a1a0b8c2bb047d 0x4e60a586e10272 0x1d3a05fc1f1017d) (w 0x34c004414b8366 0x145c25786388013 0xb2402e40d38e3a 0x1760ad8011033e)) (q (w 0x13c0adc06b0ac5 0x1320bac5b70c56 0xbcc307872b0726 0x158c035804b08be) (w 0x147425e873b0c6e 0x7240e583d90a46 0x36401581750b6e 0x18b4069862b0c5a))) (q (q (w 0xac317801101b2 0x18ec059860e8057 0x148c25e845f009e 0xe5c1ec85170e3a) (w 0x4406c85b702b6 0x18b431c862f0056 0x14315862f0162 0x12e0a180848057)) (q (w 0xa1405381930025 0x19c0778152809b 0x21622f87a5009f 0x29e18d813d02a5) (w 0x2c612687090221 0x1a72069c1010c6d 0x5cc09780d98556 0x15043a1412f848e)))) (q (q (q (w 0x1eec26b86fb0a1a 0x88434d81bf025e 0x73a097c6790b8e 0x1e436d8065067e) (w 0x143424f85c70b22 0x234431b40658dd2 0x7d40f180670006 0x19ac09582d30f9e)) (q (w 0x135c24f80c70d06 0x171c3dd86fb09ba 0x4a40c240798cf2 0x194008804b0ae2) (w 0x135c24f80790c96 0x31c341866b0f76 0x18da032c6790b8e 0xe1434e407981b2))) (q (q (w 0x192c13485910022 0x884097806500f2 0x9a42c881d70c6e 0x98c23f80790c96) (w 0x1e6110812f00ca 0x5ec0fb813d0fe1 0x59431b40d983e6 0x1c00580790c42)) (q (w 0x56e26f88c680f3 0x79425980690141 0x61c0dc85d303c6 0x1644041864b03d2) (w 0x19e40a385c700c6 0xaac157866b0352 0x150c00187e70022 0x1642034c0d30d3a))))) (q (q (q (q (w 0x104c134848103ae 0xb3424281630c96 0x98c34e813b0556 0xa6c310812f00ca) (w 0x1a4110807902ca 0x18dc003c00b000e 0x19601084968017 0x13c2034c0210315)) (q (w 0x8421240798042 0x6010800081a7 0x11a01ec0210079 0xfc19340218042) (w 0x4be01f81fc808f 0x3aa030c11900c1 0x4940c440eb8252 0x4ee05e818e8233))) (q (q (w 0x454283833f0719 0x2f434f87070346 0x3240d84147869a 0xe408641638e96) (w 0x1b2c0098737029a 0x18ec01cc011050e 0x1654025864e821b 0x4a4092812b0aea)) (q (w 0x78c0b3851282eb 0x1a74391877d07f2 0x70c1a682f305ee 0x49408c85d301ca) (w 0x4403b85950112 0x189406386870006 0x17ca0bcc67d0b96 0x73c0b7818786ee)))) (q (q (q (w 0x1a743918093120e 0x212049c3eb02ea 0x8b42918189897a 0x24e0ba866f0126) (w 0x2094277804f0ba5 0x165404480930317 0x24e2e581750cfa 0x31c1c681890a1d)) (q (w 0x81401b80248313 0xf7401bc1db035e 0x5242ba81890722 0x19bc0ba8699104a) (w 0x17ca0c4c625018e 0x11fc1f88245058a 0x193c16782630902 0x1b52025c4cd0096))) (q (q (w 0x4042d8871b03c6 0x48c0ce80a7063a 0x1cec37684dd0096 0x2140d784b90966) (w 0x5e40ba809303b6 0xd4c33e85cb0c4a 0x12e33786870d3a 0x12c2028907030d)) (q (w 0x19bc0bc8093099a 0x372025c6870c4a 0x6bc25984310a2e 0x19bc2e5867d010a) (w 0x12c1c881d70d0e 0x5e40ba80930312 0x172c33e8625000a 0x372025c6870cde))))))) (q (q (q (q (q (q (w 0x3c08e89070a46 0x19bc0bd801304c6 0x2f40c5803f0c9e 0x91444e40938cfa) (w 0x5ac0e2800f0be6 0x3941a6869d0386 0x18ec04980030232 0xc42ca8089017a)) (q (w 0x19f4025803f021a 0xc6343866f0b96 0x46407281470d39 0xc0088595017a) (w 0x1a1c09580af0cfa 0x148c0bd811c8097 0x4ac07381cf104a 0x24e05e803f0c9e))) (q (q (w 0x24c1a981470139 0x19bc33e859504ea 0xfc327812b0d3e 0x148c27281968127) (w 0xfc327812b045a 0x1a1c01880af0cde 0x3d434c40a78b96 0x1a7c337867d014e)) (q (w 0x193c0958031015e 0x29e34385cb007e 0x97431d80810429 0x1634053869d04c6) (w 0x12c34380af0126 0x19bc018803f0c9e 0x1c403240dd8b96 0xd4403c806901a6)))) (q (q (q (w 0x42435d832906e6 0x314060845701ba 0x141c0f081c7016e 0x17c434884b30e3a) (w 0xfc327812b0d3e 0x1a1c01880af0cde 0x19f441286990b96 0x3242ef803280cb)) (q (w 0x98c06e86cb0c76 0x81422a83fd08ea 0x15041ec834d0c66 0x24c095869f0a2e) (w 0x19bc01f864f0096 0x172c3438031015e 0xce03280a70d3a 0x1bd42ba82051039))) (q (q (w 0x2dc06480cb030a 0x8e404781f280cb 0x1a6385874b0b1a 0x207428b820511b9) (w 0x32c03286f50966 0x193c095866f0192 0xcc0bd8069007e 0x12c04980a70d3a)) (q (w 0x19bc2e5803f0c9e 0xce01880af0d0e 0x1041f8811d0a95 0x115417e83fd07e6) (w 0x18cc102824904ce 0x19f406380af069a 0x9ac34385cb0256 0xc434f80330c4a))))) (q (q (q (q (w 0x1a1c095826b034a 0x31c01880af0d3e 0x19f42e580330c4a 0x189406381a48097) (w 0x1c540db40658cfa 0xd34319845301ae 0x5bc10c863a80d3 0x4d4375806907b2)) (q (w 0x80c33e86250d0e 0x12f42a285f480d3 0x11d4247854b02ce 0xd34319845507fa) (w 0x1654092826d00ca 0x12c327820300d2 0x1a7c34385cb0cfa 0xcc3128031015e))) (q (q (w 0x1e3422e87ce8097 0x1dc2ca812504da 0x31c34380030022 0x16540b8864e80d3) (w 0x49409580b50aea 0x1c634385cb0252 0x165422f805f0245 0x9ac13684bd0c9e)) (q (w 0x8b4032852304c6 0x1a4025869d06a6 0x1a1c33785cb0cfa 0x189401880af0d3e) (w 0x1152025c0710066 0x19c10285f5029e 0x1a740fa845f0006 0xd341a984bd0a52)))) (q (q (q (w 0x1dfc287850b0aea 0x1a6441281e10292 0x189406380710096 0xc434f80af0066) (w 0x19f42e5866f0d0e 0xce1a6853a8063 0x17ba025c0c70291 0x8c3a5405f84d6)) (q (w 0xe3400a803c8047 0x127c28680d50136 0x2ec3dd84d70952 0xf610287f8802b) (w 0x19617b83990ba5 0x1a613680bb0161 0x15ca038c1e70e95 0x1a9404e8405040a))) (q (q (w 0x13402440798e56 0x23e1ba820e8093 0x23c10281ff0039 0x23e0e885d6803b) (w 0xfe2049c2090c5d 0x81a04dc18d0332 0x222053c06d04f6 0x2c640c858b0382)) (q (w 0xbe400180ef0051 0xcac0418053110a 0x15542c082ab00ea 0x1242bf858b01d6) (w 0xa62c383911032 0xe143ff890102b9 0x8c405480ce80a7 0x1dc04581130156)))))) (q (q (q (q (q (w 0xcac04180530006 0xf3c00282ab0b06 0x161c2bc80950052 0x2c42bd804900aa) (w 0x20641c8846308ca 0x15ea014c58b0112 0x1563b883590eee 0x20c1ee855d01b5)) (q (w 0x5842c3840f0816 0x11ec1fe812d075a 0x22401480550772 0xa61c888190b16) (w 0x29c2f182b30111 0xe64036862d009a 0x1561c888190052 0x1541be80051031))) (q (q (w 0x1ebc00140838062 0xcac26e80530d06 0x1fc30c84b308c6 0x14026813b0d0e) (w 0x20c3b886630b82 0x20641c880550ce2 0xa2c10540558052 0x18415d822710f6)) (q (w 0x45c1b8839902a2 0xa440c839100aa 0x15613f80028053 0xa030c2450671) (w 0x6bc051408383ea 0x454001856b01de 0x234c0fa81850222 0x9d42df86610c5a)))) (q (q (q (w 0x169400086cc8113 0x22a400182b50cf2 0x90410f81370ffe 0x1984339862d0436) (w 0x19f413a8089016e 0x22e33d803f0c82 0x1d3c0f787bf0209 0x1ae433c80a78296)) (q (w 0x2dc045867707ba 0x9d433e82b30112 0x18b433886610c82 0x8d2044c03f0cf6) (w 0x7c2918003097a 0x19b41dc83af0ede 0x1d4c07e408b8b92 0x34434d8079019a))) (q (q (w 0x8b4179834d06aa 0x1c0428b838d039e 0x1e601f84b70966 0x1dcc00180ef003d) (w 0xc8c34d40a9846a 0x90411682d30532 0x1e426e851704c6 0x18e404580a90966)) (q (w 0xa4342866d0b92 0x1e60978031007e 0x5e3598701002d 0x9d400b84df059d) (w 0xa409780790117 0x2a417b870480f3 0x19b42e486390d2e 0x4cc2f681e08157))))) (q (q (q (q (w 0x18bc31586270c6a 0xa404580aa8163 0x39c0f781208117 0x16e402382130006) (w 0x2ac058808b0c86 0xfc014807907ba 0x149c00140478062 0xa6409b87ff0216)) (q (w 0x16f4014821b0482 0xfe159803f0b72 0x171407a80a70b8d 0x16f42e4803f07ba) (w 0x2dc05e887d0b82 0xa40448031008e 0x13543808026807f 0xaac25b817f004f))) (q (q (w 0x172431c86230152 0x11e04a806d0cda 0x5403480210ef1 0x18c40f680ad04da) (w 0x18ac30785b70baa 0x6432140158c5e 0x5fc00b84df059e 0xc402380150556)) (q (w 0xa401f806d012a 0xaac074862e802b 0x5600a81510272 0x184200bc2f30135) (w 0x3bc02d401982aa 0xfe11680a08043 0x1cf2023c0850105 0xb42011c8590046)))) (q (q (q (w 0x164426e811f03c6 0xc0fa80e50966 0xa410d82cb0046 0x1442c585870af2) (w 0xabc07e40238b02 0x16443bf8555069a 0x163c07a82f7037a 0x16042c485930052)) (q (w 0x2194017405b802a 0xacc059817b035e 0xc46981f4805f 0x16c0118263005e) (w 0x161c2bc85810566 0x8e00a80510b16 0x1354380805f0715 0x17e25b805b8d66))) (q (q (w 0x1652034c581008e 0xa4034857f0046 0x161c2bc85930b12 0x542c1801500a2) (w 0x59402280f08047 0x85c10a822b07ba 0x2dc0af825d0436 0x4dc14c4045812a)) (q (w 0x2e42c8810b0482 0x161c014802f0006 0x2dc2c180510b16 0xacc0228263012a) (w 0x1a600a80230b02 0xf7407a80a70b21 0xa42c080690b1e 0x162c2c385930b12)))))))) (q (q (q (q (q (q (w 0x2dc00a858300a2 0x5040188023012a 0x5600a8595002a 0x18b415988ad0075) (w 0x1e3a011c06d02d6 0x8c33c83530042 0x540b5862d0052 0x86338866100da)) (q (w 0x18b403688b50435 0x75402681828047 0x24009841703de 0x1b400a82b3116a) (w 0xa004c3dd0c5a 0x2433c80e500f6 0xa433080210cee 0x8a004c67100da))) (q (q (w 0x8631680150566 0xf743f988b50089 0x5400480b70042 0x2633e862d00da) (w 0x30a010c0050029 0x3e0b5800f055e 0x3e444081d300c9 0x3cc21781070186)) (q (w 0x145c01f838c8047 0x75425b84b30e02 0x105c01180490276 0x54014800f07ba) (w 0x8e00a81c1017a 0x5741888159012d 0x1cbc23180670f6e 0x59c177818d0322)))) (q (q (q (w 0xa14001801303d6 0x19ac334886b00f6 0x208c0ea800f020e 0x8c31f80ed0382) (w 0x8400480bd002a 0x8e02780028027 0xbdc04f85d30f26 0x198c0e0800f0d02)) (q (w 0x5401480210026 0x4e0188009017a 0xfe11682af00c5 0x1dcc08a82350045) (w 0x6b401f4023817a 0x2c0ab403f855e 0xfc206825707f2 0xd34014822d0382))) (q (q (w 0x8c2598517039e 0x10bc147400b802a 0x2c17b87d31102 0xcfc19e82af0802) (w 0xda417983b9069a 0xe343b781cf045a 0x1c0437685170716 0x8c25b84b90966)) (q (w 0x540e080bd0052 0xb0422e878c8017 0x138c374806e8047 0x77400187af09ba) (w 0x19ac435802300ce 0x3b4134882301c2 0xa4005863f0c2a 0xabc00a81c1017a))))) (q (q (q (q (w 0x9a401384b68017 0x1fc33186190276 0x704157800b10f6 0x2f40098021002a) (w 0x2601880290012 0xc2005c10f0041 0x8600a80138382 0x1b1c05c82f300a9)) (q (w 0xc422482650b8e 0x1f8c0b585b504d2 0x5401485c10042 0x16e400585bd0b7e) (w 0xabc018400b8012 0x112010c015000a 0x9943bf8095050a 0x4c01887e30892))) (q (q (w 0x17042df8145000a 0x2400a80290042 0x12004c1510016 0xc4005c0150556) (w 0x118c19840098012 0xec36e842f0af6 0x101400485950026 0x2540234023802a)) (q (w 0x4c00784bd0afe 0x8b400285950a46 0x161c01080230b22 0x1d42c580150052) (w 0x3e00485790b12 0x10bc0ea832b01e5 0x165400a80050336 0x1fec00140218012)))) (q (q (q (w 0x49c182831d00ee 0x1400980210b22 0x163c1ee858705ee 0x540148579001e) (w 0x2403a858b0b12 0xc00585948007 0x1e540b140038012 0x47403382630e5a)) (q (w 0x260bd8003022a 0x2cc0df8001032d 0x190433886610b4a 0xad4036867b0ce6) (w 0xc00881c9015e 0x2dc0f186a68003 0x1cb410e86f900ce 0xc00881af025e))) (q (q (w 0x5f40a6400b8566 0x7c29881010206 0x12ec167400f8036 0x5604284b309ba) (w 0xc008800b0e1e 0x170432180af0392 0x724000800f072e 0x16fa000c0030022)) (q (w 0xc4036862d0016 0x60406c85d68037 0x12f400480b700e2 0x18bc315822d0a46) (w 0x2cc005809d00ba 0xc008812f02f6 0x16c0ad40098062 0x2e30786390c4e)))))) (q (q (q (q (w 0xd541dc80870039 0x2440b9801d869a 0x145c167822d07b2 0x28c0ca402189ba) (w 0x44408a804701de 0x740904023835e 0x145c01083d90122 0x3c15980230966)) (q (w 0x212005c0310016 0x18fc30a862b00be 0x5da005c00b0cda 0x3e307803101fe) (w 0x18841a9838302ed 0xacc010871d001e 0x643118615035e 0xc400580c70c1e))) (q (q (w 0x31c02d84de8017 0x190c25d8619059e 0x44004800b0d0a 0x2600d80010006) (w 0x2dc10a80170efd 0x23437c825b04ca 0xc0bd80b3005e 0x16dc15981cb0da2)) (q (w 0xf42e3400b8062 0x104116807307fa 0x137c27186b30dd2 0x2c08d85b5059e) (w 0x17242dc85c10b7a 0x4018801b0012 0x1ec2000c0030022 0x184006883f01f2)))) (q (q (q (w 0xc41c281d7099a 0x4400080050026 0xad404940018006 0x4004c0990062) (w 0x18b418c808c8003 0xa0c2eb400b8006 0x1b2006c0030466 0x5b4006400b8016)) (q (w 0x1f4298400d8bae 0x6bc016808d052e 0x38c00180df001a 0x183c0258562801b) (w 0x4f4139400f8c6a 0x6bc3fd83b502a6 0x4c007862a8027 0x38c005800d07ba))) (q (q (w 0x1fd431d400f87ba 0xc008800f01f6 0x4a007c00107ba 0x44317800d801a) (w 0xc00880810006 0x5e000800f07ba 0x5c34186ab017d 0x1a042b682f700d6)) (q (w 0x3c33886430cc6 0xc74019400f8002 0xbdc31d86df0eea 0x18d431c862b02d2) (w 0xf7407180810016 0x5c0030022 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1892544),(1,152),(2,2039994),(3,131953945895024),(4,1572897),(5,74962293182680717524213792),(6,1017916331868389520),(7,1116998270368088095),(8,1425561),(9,1017916332338176144),(10,337592013250731052687826324491044093427743),(15,1116995523670392952),(18,8486322025807343861928),(21,102265051619472),(22,1017916332405285031),(24,252),(26,55616823408919120069157009),(27,41875732756736889612324351306517127313),(28,1135044007845879961),(33,129757540212911),(41,76473745542068082952233129),(43,1116998272918601785),(44,12953534637),(54,1491030),(64,1117025214175502509),(70,6899906538517992513686),(71,58337533795945429370929305),(113,15168037003),(122,299615645461932316532146823200),(123,1080990366889861295),(125,124257364730029),(147,34155733468823776722993184),(152,1139531664017686696),(162,126449676247070),(169,102816082509966),(180,12483240025),(205,16175087821),(211,76169411027715291604025498),(235,136903761952921),(237,1135039062660833455),(247,1139543212044017839),(262,98968060395688),(263,810744701695393960),(264,6899870498174692049030),(286,9335174029561080512725),(313,842273197286178962),(352,6714966154390892969998),(397,842273197621723282),(410,15168282794),(494,1884387),(673,102816284008602),(763,34155733468823776722681870),(908,102816149790886),(947,106115020226720),(975,8855473042675487817758),(997,106114214731921),(1012,1116998273120755879),(1021,124258371461295),(1023,102816753770665),(1028,132506319184045),(1034,8560117965864955469854),(1061,842269348726972551),(1071,842269899086971035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2067173 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x9405287e90069 0xb42a181a70636 0x6bc0f7871910be 0x5e04082050006) (w 0x81400b800b0c5d 0xc008800107ba 0x212c108400b801e 0x1fec016808d076a)) (q (w 0x3dc071800301f6 0x661ee80030022 0x18ac0b480f50c6d 0xb0200dc6350c72) (w 0x88400385f700ae 0x150c139839700ce 0xc741da801f02a6 0x4400d81af0ff6))) (q (q (w 0x6403683dd0006 0x1e000800f0016 0x190c31780150c31 0x4400c806d000e) (w 0x2c00780010006 0xe401b8012800f 0x66c00181ef03ae 0x1c002800b87ba)) (q (w 0x3e00080030022 0x832002c005000d 0x75c2a1823d00a6 0x76c19a83b5055e) (w 0x140d780fb0ff6 0xc0088007001e 0x16dc002c00107ba 0x340058016800f)))) (q (q (w 0xc0088809000e 0x2052005c00107ba 0x4c41fe81270ffe 0x17042df85c7028a) (w 0x10a42a1879f0b7a 0x76c18e83b5075a 0x1c07d87fb0086 0xc00880050016)) (q (w 0x6004800107ba 0x50c3b38059041d 0xc01582010f96 0x4fc04740058002) (w 0x400282b70576 0xc2001c0030022 0x80030556 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h57 h59 h61 h94 h95 h97 h109 h111 h117 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
  have u53 := (R u117 Z2700 117)
  have u121 := (R u57 Z2912 57)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have good : Claims4 f s2067173 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1216,Z2665,(R Z4025 u112 112)⟩,⟨(R (R Z351 u79 79) u103 103),Z1427,(R (R Z3122 u123 123) u128 128),(R Z4135 u112 112)⟩,⟨(R u109 Z663 109),(R u34 Z1812 34),Z3684,(R u109 Z663 109)⟩,⟨Z964,(R u98 Z2158 98),(R Z3924 u29 29),Z964⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4046⟩,⟨(R u65 Z440 65),Z1490,Z3339,(R u65 Z440 65)⟩,⟨Z782,(R u117 (R u109 Z1886 109) 117),Z3763,Z782⟩,⟨Z1021,Z2242,Z3947,Z1021⟩⟩,⟨⟨(R u1 Z211 1),(R u94 (R u82 Z1325 82) 94),Z2805,(R Z4068 u107 107)⟩,⟨Z525,(R u94 Z1545 94),Z3489,Z525⟩,⟨Z817,Z1971,Z3858,Z817⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u109 Z2361 109),(R (R Z3972 u79 79) u112 112),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z287,(R (R Z1393 u95 95) u123 123),Z2965,(R (R Z4103 u103 103) u107 107)⟩,⟨Z610,(R u34 (R u1 Z1669 1) 34),Z3617,Z610⟩,⟨(R u82 Z912 82),(R (R Z2058 u103 103) u112 112),Z3901,(R u82 Z912 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),(R Z3995 u107 107),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1223,Z2680,Z4030⟩,⟨Z388,Z1432,(R u94 Z3223 94),Z4142⟩,⟨(R Z695 u30 30),(R u98 Z1826 98),Z3719,(R Z695 u30 30)⟩,⟨(R u18 Z981 18),(R (R Z2191 u47 47) u59 59),(R Z3929 u107 107),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1267,Z2753,(R Z4051 u29 29)⟩,⟨(R u65 Z449 65),(R u94 Z1529 94),Z3437,(R u65 Z449 65)⟩,⟨Z786,(R u34 Z1910 34),Z3789,Z786⟩,⟨Z1057,(R (R Z2271 u107 107) u112 112),Z3954,Z1057⟩⟩,⟨⟨(R u65 Z232 65),Z1349,(R (R Z2881 u55 55) u64 64),Z4073⟩,⟨Z541,(R u94 Z1552 94),Z3540,Z541⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1983 u47 47) u55 55),Z3863,(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1121 82),(R u109 Z2365 109),(R Z3979 u79 79),(R u82 Z1121 82)⟩⟩,⟨⟨Z308,Z1400,(R Z3015 u121 121),(R Z4108 u103 103)⟩,⟨Z615,(R u98 Z1737 98),Z3632,Z615⟩,⟨Z934,Z2064,(R Z3906 u103 103),Z934⟩,⟨Z1190,(R u98 (R u82 Z2587 82) 98),Z4006,Z1190⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1227,Z2691,Z4035⟩,⟨Z401,Z1438,Z3321,(R Z4151 u62 62)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1836 98),Z3726,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z999 82),Z2223,Z3936,(R u82 Z999 82)⟩⟩,⟨⟨(R Z165 u2 2),(R Z1285 u121 121),(R u117 Z2782 117),(R Z4057 u29 29)⟩,⟨Z497,(R u94 Z1534 94),Z3452,Z497⟩,⟨Z791,Z1929,Z3813,Z791⟩,⟨(R u117 Z1065 117),(R u111 (R u109 Z2313 109) 111),(R Z3962 u79 79),(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1367 u31 31) u59 59),(R (R Z2907 u119 119) u128 128),(R Z4079 u103 103)⟩,⟨Z565,(R (R (R Z1630 u30 30) u31 31) u64 64),Z3563,Z565⟩,⟨(R u82 (R u65 Z864 65) 82),Z2016,Z3875,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2450,Z3983,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z315,Z1407,(R (R Z3093 u59 59) u64 64),(R (R Z4115 u107 107) u112 112)⟩,⟨Z619,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3641,Z619⟩,⟨Z950,Z2117,Z3914,Z950⟩,⟨Z1202,Z2624,(R Z4015 u62 62),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1231,Z2699,(R Z4041 u112 112)⟩,⟨Z405,Z1446,Z3328,(R Z4157 u62 62)⟩,⟨Z778,(R u98 Z1840 98),Z3759,Z778⟩,⟨(R u82 Z1009 82),Z2230,Z3943,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1316 82),(R u117 Z2789 117),(R Z4063 u29 29)⟩,⟨Z513,(R u94 Z1539 94),Z3464,Z513⟩,⟨Z796,(R u98 Z1950 98),Z3830,Z796⟩,⟨(R u18 Z1089 18),Z2329,(R Z3966 u79 79),(R u18 Z1089 18)⟩⟩,⟨⟨Z276,Z1381,(R u61 (R u57 Z2919 57) 61),Z4091⟩,⟨Z596,(R (R Z1657 u95 95) u128 128),Z3579,Z596⟩,⟨(R u82 Z906 82),Z2029,(R Z3897 u79 79),(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2460 u47 47) u64 64),Z3987,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1423,Z3113,(R Z4120 u107 107)⟩,⟨(R u109 Z651 109),Z1764,Z3670,(R u109 Z651 109)⟩,⟨Z960,(R u98 Z2145 98),(R Z3919 u79 79),Z960⟩,⟨Z1212,(R (R Z2645 u119 119) u123 123),Z4019,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1217,Z2670,Z4026⟩,⟨Z353,Z1428,Z3220,(R Z4137 u112 112)⟩,⟨(R u109 Z664 109),(R u34 Z1813 34),Z3686,(R u109 Z664 109)⟩,⟨Z966,(R u98 Z2160 98),Z3925,Z966⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1251 57),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4048⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z3359,(R u65 Z443 65)⟩,⟨Z783,(R u109 Z1887 109),Z3764,Z783⟩,⟨Z1023,Z2247,(R Z3949 u103 103),Z1023⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1329 82),Z2859,(R Z4070 u112 112)⟩,⟨Z529,(R u94 Z1546 94),Z3495,Z529⟩,⟨Z820,(R (R Z1979 u47 47) u55 55),Z3860,Z820⟩,⟨(R u82 Z1114 82),(R u109 Z2362 109),(R Z3974 u79 79),(R u82 Z1114 82)⟩⟩,⟨⟨Z288,Z1394,Z3003,(R (R Z4105 u103 103) u112 112)⟩,⟨Z612,(R u34 (R Z1729 u2 2) 34),Z3618,Z612⟩,⟨(R u82 Z914 82),(R (R Z2059 u103 103) u112 112),(R Z3902 u29 29),(R u82 Z914 82)⟩,⟨Z1182,(R u98 (R u82 Z2577 82) 98),(R Z3996 u107 107),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1224,Z2681,Z4032⟩,⟨Z389,Z1433,(R (R Z3224 u125 125) u128 128),Z4145⟩,⟨(R u94 Z713 94),(R u98 Z1827 98),Z3721,(R u94 Z713 94)⟩,⟨(R u18 Z985 18),(R (R Z2193 u47 47) u59 59),(R Z3931 u112 112),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1273,Z2769,(R (R Z4053 u29 29) u103 103)⟩,⟨(R u65 Z452 65),(R u94 Z1530 94),Z3439,(R u65 Z452 65)⟩,⟨Z787,(R u34 Z1911 34),Z3791,Z787⟩,⟨(R u117 Z1058 117),(R u111 (R u109 Z2303 109) 111),Z3957,(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1363 u31 31) u59 59),(R (R Z2883 u55 55) u64 64),Z4075⟩,⟨Z546,Z1606,Z3542,Z546⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1984 u47 47) u55 55),Z3864,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1129,Z2375,(R (R Z3980 u62 62) u79 79),Z1129⟩⟩,⟨⟨Z309,Z1401,(R Z3016 u121 121),(R Z4110 u103 103)⟩,⟨Z616,(R u98 Z1739 98),Z3633,Z616⟩,⟨Z935,(R u57 Z2067 57),(R Z3907 u107 107),Z935⟩,⟨Z1191,Z2594,Z4009,Z1191⟩⟩⟩,⟨⟨⟨Z88,Z1228,Z2693,Z4036⟩,⟨Z402,Z1439,Z3323,(R Z4152 u62 62)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1837 98),Z3745,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),Z2224,Z3938,(R u82 Z1000 82)⟩⟩,⟨⟨Z172,(R Z1286 u121 121),(R u117 Z2783 117),(R Z4058 u29 29)⟩,⟨Z498,(R u94 Z1535 94),Z3460,Z498⟩,⟨Z792,(R u98 Z1932 98),Z3823,Z792⟩,⟨(R u117 Z1069 117),(R u111 (R u109 Z2315 109) 111),(R Z3963 u79 79),(R u117 Z1069 117)⟩⟩,⟨⟨Z244,Z1369,(R (R Z2909 u119 119) u128 128),(R Z4081 u107 107)⟩,⟨Z588,(R (R Z1631 u31 31) u64 64),Z3572,Z588⟩,⟨(R u82 (R u65 Z866 65) 82),Z2019,Z3881,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2456 u47 47) u64 64),Z3984,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z317,Z1410,(R (R Z3094 u59 59) u64 64),(R Z4116 u107 107)⟩,⟨Z620,Z1746,Z3642,Z620⟩,⟨Z951,(R u34 Z2122 34),Z3916,Z951⟩,⟨Z1205,(R (R Z2641 u119 119) u123 123),(R Z4016 u62 62),Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1232,(R u117 Z2732 117),Z4042⟩,⟨(R u1 Z411 1),(R u94 Z1478 94),Z3333,Z4163⟩,⟨Z779,(R u98 Z1841 98),Z3760,Z779⟩,⟨(R u82 Z1010 82),Z2233,Z3944,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u94 (R u82 Z1319 82) 94),Z2793,(R (R Z4064 u29 29) u62 62)⟩,⟨Z518,(R u94 Z1540 94),Z3465,Z518⟩,⟨Z797,Z1955,Z3831,Z797⟩,⟨(R u82 Z1103 82),Z2342,(R Z3967 u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨Z277,(R (R Z1389 u95 95) u123 123),(R u57 Z2922 57),Z4095⟩,⟨Z597,(R u34 (R u1 Z1663 1) 34),Z3613,Z597⟩,⟨(R u82 Z907 82),Z2031,Z3898,(R u82 Z907 82)⟩,⟨(R Z1178 u119 119),Z2488,Z3988,(R Z1178 u119 119)⟩⟩,⟨⟨Z332,Z1424,(R (R Z3118 u123 123) u128 128),(R Z4122 u107 107)⟩,⟨Z652,Z1770,Z3672,Z652⟩,⟨Z961,(R u98 Z2151 98),Z3921,Z961⟩,⟨Z1213,(R (R Z2646 u119 119) u123 123),Z4020,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1218,Z2678,Z4027⟩,⟨Z377,Z1429,(R u94 Z3221 94),(R Z4139 u112 112)⟩,⟨Z671,(R u34 Z1814 34),Z3688,Z671⟩,⟨Z967,(R u98 Z2163 98),Z3926,Z967⟩⟩,⟨⟨(R u65 Z126 65),Z1262,(R (R u117 Z2751 117) u125 125),(R Z4049 u62 62)⟩,⟨(R u65 Z446 65),(R u94 Z1527 94),Z3395,(R u65 Z446 65)⟩,⟨Z784,(R u117 Z1888 117),Z3784,Z784⟩,⟨Z1051,Z2265,(R Z3950 u107 107),Z1051⟩⟩,⟨⟨(R u65 Z226 65),(R u94 (R u82 Z1332 82) 94),Z2878,Z4071⟩,⟨Z530,(R u94 Z1547 94),Z3496,Z530⟩,⟨(R (R Z825 u79 79) u112 112),(R Z1980 u47 47),Z3861,(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1115 82),(R u109 Z2363 109),(R Z3975 u79 79),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1395,Z3004,(R Z4106 u103 103)⟩,⟨Z613,(R u98 Z1735 98),Z3619,Z613⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2061 u103 103) u112 112),Z3903,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1184,(R u98 (R u82 Z2583 82) 98),(R Z4000 u112 112),Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1225,Z2682,(R Z4033 u62 62)⟩,⟨Z394,Z1436,Z3317,Z4146⟩,⟨Z719,(R u98 Z1828 98),Z3722,Z719⟩,⟨(R u82 Z997 82),(R (R Z2195 u47 47) u59 59),Z3933,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1282,(R (R Z2778 u53 53) u62 62),(R (R Z4054 u29 29) u107 107)⟩,⟨Z471,(R u94 Z1532 94),Z3445,Z471⟩,⟨Z789,(R u34 Z1916 34),Z3793,Z789⟩,⟨Z1063,(R u111 (R u109 Z2304 109) 111),Z3959,Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1364 u31 31) u59 59),(R (R Z2884 u55 55) u64 64),Z4077⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1628 u30 30) u31 31) u64 64),Z3543,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,Z3866,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1135,(R Z2381 u112 112),Z3981,Z1135⟩⟩,⟨⟨Z310,Z1404,Z3071,(R Z4112 u103 103)⟩,⟨Z617,(R u98 Z1740 98),Z3635,Z617⟩,⟨Z948,(R u57 Z2080 57),(R Z3909 u112 112),Z948⟩,⟨Z1192,(R (R Z2619 u55 55) u59 59),Z4010,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1229,Z2696,(R Z4038 u103 103)⟩,⟨Z403,Z1440,Z3325,Z4154⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1838 98),Z3756,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),Z2228,(R Z3939 u62 62),(R u82 Z1007 82)⟩⟩,⟨⟨Z184,Z1288,(R u117 Z2787 117),(R Z4059 u29 29)⟩,⟨(R Z510 u66 66),(R u94 Z1536 94),Z3462,(R Z510 u66 66)⟩,⟨Z793,(R u98 Z1937 98),Z3826,Z793⟩,⟨Z1070,(R u111 (R u109 Z2317 109) 111),(R Z3964 u79 79),Z1070⟩⟩,⟨⟨Z267,Z1370,(R (R Z2910 u119 119) u128 128),(R Z4085 u112 112)⟩,⟨Z590,(R u94 Z1643 94),Z3575,Z590⟩,⟨(R u18 (R Z900 u2 2) 18),Z2020,Z3895,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2458 u47 47) u64 64),(R Z3985 u29 29),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z318,Z1413,(R (R Z3096 u59 59) u64 64),(R Z4117 u107 107)⟩,⟨(R (R Z643 u29 29) u45 45),Z1751,Z3656,(R (R Z643 u29 29) u45 45)⟩,⟨Z952,(R u34 Z2134 34),(R Z3917 u62 62),Z952⟩,⟨Z1210,(R (R Z2642 u119 119) u123 123),Z4017,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1233,(R u117 Z2733 117),Z4043⟩,⟨(R u1 Z417 1),(R u94 Z1479 94),Z3335,(R Z4164 u62 62)⟩,⟨Z780,Z1852,Z3761,Z780⟩,⟨(R u82 Z1011 82),Z2235,(R Z3945 u29 29),(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1322 82),Z2794,Z4065⟩,⟨Z519,(R u94 Z1541 94),Z3467,Z519⟩,⟨Z814,Z1959,Z3833,Z814⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2344,(R (R Z3969 u79 79) u103 103),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z282,(R (R Z1390 u95 95) u123 123),(R u61 (R u57 Z2931 57) 61),Z4099⟩,⟨Z598,(R u34 (R u1 Z1666 1) 34),Z3614,Z598⟩,⟨(R u82 Z909 82),Z2053,Z3899,(R u82 Z909 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2538 u97 97) u121 121),(R Z3993 u103 103),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1425,(R (R Z3119 u123 123) u128 128),(R (R Z4123 u62 62) u107 107)⟩,⟨(R u109 Z653 109),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3680,(R u109 Z653 109)⟩,⟨Z962,(R u98 Z2154 98),Z3922,Z962⟩,⟨Z1214,Z2647,(R Z4022 u103 103),Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1222,Z2679,Z4028⟩,⟨Z378,Z1430,(R u94 Z3222 94),(R (R Z4140 u62 62) u112 112)⟩,⟨Z680,Z1824,Z3716,Z680⟩,⟨Z970,Z2179,(R Z3928 u103 103),Z970⟩⟩,⟨⟨(R u65 Z127 65),Z1264,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z4050 u29 29)⟩,⟨(R u65 Z447 65),(R u94 Z1528 94),Z3397,(R u65 Z447 65)⟩,⟨Z785,(R u117 (R u109 Z1898 109) 117),Z3787,Z785⟩,⟨(R u117 Z1053 117),Z2269,(R Z3952 u112 112),(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1341,(R (R Z2880 u55 55) u64 64),Z4072⟩,⟨Z531,(R u94 Z1551 94),Z3536,Z531⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1982 u47 47) u55 55),Z3862,(R (R Z826 u79 79) u112 112)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u109 Z2364 109),(R Z3977 u79 79),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z300,Z1399,Z3010,(R Z4107 u103 103)⟩,⟨Z614,(R u98 Z1736 98),Z3620,Z614⟩,⟨Z917,(R (R Z2062 u103 103) u112 112),Z3904,Z917⟩,⟨Z1187,(R u98 (R u82 Z2586 82) 98),Z4002,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1226,Z2690,(R Z4034 u29 29)⟩,⟨Z400,Z1437,Z3318,Z4150⟩,⟨Z735,(R u98 Z1829 98),Z3724,Z735⟩,⟨(R u82 Z998 82),(R (R Z2196 u47 47) u59 59),Z3934,(R u82 Z998 82)⟩⟩,⟨⟨Z141,(R Z1283 u121 121),(R u117 Z2781 117),(R (R Z4056 u29 29) u112 112)⟩,⟨Z486,(R u94 Z1533 94),Z3446,Z486⟩,⟨Z790,(R u34 Z1922 34),Z3794,Z790⟩,⟨(R u117 Z1064 117),(R u111 (R u109 Z2306 109) 111),(R Z3960 u62 62),(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1366 u31 31) u59 59),(R (R Z2906 u119 119) u128 128),(R Z4078 u62 62)⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1629 u30 30) u31 31) u64 64),Z3546,(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2013,Z3868,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2448,Z3982,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z314,Z1406,(R (R Z3092 u59 59) u64 64),(R (R Z4113 u62 62) u103 103)⟩,⟨Z618,(R u98 Z1742 98),Z3639,Z618⟩,⟨Z949,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3911,Z949⟩,⟨Z1201,(R (R Z2620 u55 55) u59 59),Z4014,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1230,Z2697,(R Z4039 u107 107)⟩,⟨Z404,Z1442,Z3327,Z4156⟩,⟨Z777,(R u98 Z1839 98),Z3758,Z777⟩,⟨(R u82 Z1008 82),Z2229,(R Z3940 u79 79),(R u82 Z1008 82)⟩⟩,⟨⟨Z185,(R Z1311 u30 30),(R u117 Z2788 117),(R Z4061 u29 29)⟩,⟨Z512,(R u94 Z1538 94),Z3463,Z512⟩,⟨Z795,(R u98 Z1942 98),Z3829,Z795⟩,⟨Z1076,(R (R u109 Z2327 109) u125 125),(R (R Z3965 u29 29) u79 79),Z1076⟩⟩,⟨⟨Z275,Z1375,(R u61 (R u57 Z2918 57) 61),Z4088⟩,⟨Z595,(R u94 Z1646 94),Z3578,Z595⟩,⟨(R u82 Z901 82),Z2021,Z3896,(R u82 Z901 82)⟩,⟨Z1161,(R (R Z2459 u47 47) u64 64),(R Z3986 u29 29),Z1161⟩⟩,⟨⟨Z320,Z1421,Z3112,(R Z4118 u107 107)⟩,⟨Z650,Z1763,Z3661,Z650⟩,⟨Z953,(R u34 Z2135 34),Z3918,Z953⟩,⟨Z1211,(R Z2643 u119 119),(R Z4018 u29 29),Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1234,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4044⟩,⟨(R u65 Z434 65),(R u94 Z1481 94),Z3337,(R Z4167 u62 62)⟩,⟨Z781,(R (R Z1877 u45 45) u53 53),Z3762,Z781⟩,⟨(R u82 Z1012 82),Z2240,Z3946,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),Z2795,(R Z4067 u103 103)⟩,⟨Z522,(R u94 Z1542 94),Z3488,Z522⟩,⟨Z815,Z1965,Z3854,Z815⟩,⟨(R u82 Z1109 82),(R (R Z2354 u45 45) u62 62),(R (R Z3970 u79 79) u107 107),(R u82 Z1109 82)⟩⟩,⟨⟨Z283,(R (R Z1392 u95 95) u123 123),(R (R u57 Z2936 57) u59 59),(R Z4101 u62 62)⟩,⟨Z600,(R u34 (R u1 Z1668 1) 34),Z3616,Z600⟩,⟨(R u82 Z910 82),Z2056,Z3900,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2541,(R Z3994 u103 103),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1426,(R (R Z3120 u123 123) u128 128),(R Z4134 u112 112)⟩,⟨(R u109 Z654 109),(R u34 Z1801 34),Z3683,(R u109 Z654 109)⟩,⟨Z963,(R u98 Z2157 98),Z3923,Z963⟩,⟨Z1215,Z2652,(R Z4023 u107 107),Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
