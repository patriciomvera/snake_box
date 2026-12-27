import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136355683172466) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747488267) (lf 5973385299) (lf 8658034801)) (node (lf 113809185431691) (lf 279253966913945622) (lf 4501428942933745877066) (lf 113259898847256)) (node (lf 118208171548823) (lf 1663171) (lf 15504007367) (lf 16107462768)) (node (lf 990895282651824268) (lf 14832771277) (lf 549502933931802674) (lf 16241942642))) (node (node (lf 9597689991) (lf 4058562945784431853582) (lf 52232641470535) (lf 3178821)) (node (lf 114908697059465) (lf 12416622745) (lf 121510263619740) (lf 102265050841116)) (node (lf 48932092846089) (lf 47834058006599) (lf 9150666052578913616040) (lf 15435874350)) (node (lf 18144022470673) (lf 113813078204559) (lf 1117027413064843444) (lf 14362034262))) (node (node (lf 1812062219) (lf 32439284424723) (lf 53332287348821) (lf 3252619)) (node (lf 10403111059) (lf 103916399583387) (lf 4722803383716452892704) (lf 102265185058846)) (node (lf 50031738724379) (lf 1646665) (lf 1941613) (lf 128655075131446)) (node (lf 1400995) (lf 123709085573325) (lf 576527279736946744) (lf 16241279066))) (node (node (lf 42333143965709) (lf 4094107701) (lf 136903762043081) (lf 9664503824)) (node (lf 47830433718291) (lf 4228341807) (lf 827491) (lf 12215148598)) (node (lf 837755303000948874) (lf 58829979639883) (lf 7449927727) (lf 133053390143546)) (node (lf 819747502366670982) (lf 8265082710607389065360) (lf 4722929499901061201980) (lf 16643981413)))) (node (node (node (lf 1597575) (lf 129205167022219) (lf 14832804051) (lf 3187075)) (node (lf 113810124955787) (lf 12282290327) (lf 1810525) (lf 15369175064)) (node (lf 118208171532435) (lf 11953940565911115726914) (lf 66527500755017) (lf 1015843)) (node (lf 3468267126628559306774) (lf 14832738445) (lf 16309313715) (lf 1597564))) (node (node (lf 10134610055) (lf 62125695688749) (lf 423386749323591702) (lf 3162439)) (node (lf 936828446616682632) (lf 16711622809) (lf 6510338079) (lf 10469720092)) (node (lf 101715094462601) (lf 47834057990151) (lf 4501501009324950700074) (lf 16643981358)) (node (lf 53328528793617) (lf 114363102445710) (lf 2039991) (lf 126458199326806))) (node (node (lf 9597722763) (lf 102816619602099) (lf 53332287348761) (lf 85771570872336)) (node (lf 14161240211) (lf 103366643826842) (lf 15101296848) (lf 10603937822)) (node (lf 50029859659787) (lf 14027399367) (lf 110016382146554406048989228) (lf 12214829110)) (node (lf 1384611) (lf 132505178595529) (lf 8389615731) (lf 15369764960))) (node (node (lf 112160656171146) (lf 12685058227) (lf 123709622493337) (lf 131951059927056)) (node (lf 47832447000599) (lf 4228243487) (lf 1876195) (lf 1597603)) (node (lf 3394471143134332141580) (lf 129206509461643) (lf 132507057856721) (lf 14362001475)) (node (lf 3825606697) (lf 50033618231379) (lf 1056863) (lf 128658296356966)))) (node (node (node (lf 1335443) (lf 3288703019) (lf 14564368533) (lf 3350935)) (node (lf 1187857) (lf 66524279136309) (lf 53332555816989) (lf 133051108442136)) (node (lf 6715326495144419672198) (lf 1679561) (lf 136905372803303) (lf 548910)) (node (lf 87421577519247) (lf 43435743043599) (lf 66528306159669) (lf 13825253454))) (node (node (lf 13355901063) (lf 11879653521) (lf 119311441748119) (lf 3342667)) (node (lf 936845489248239752) (lf 33539064422427) (lf 6376054863) (lf 128653330300956)) (node (lf 972878684850667668) (lf 118211393167559) (lf 130307900334251) (lf 13087719478)) (node (lf 53328528744465) (lf 53331750412361) (lf 1892567) (lf 136353804124246))) (node (node (lf 11476787339) (lf 133603213631667) (lf 66526963769417) (lf 9664053264)) (node (lf 29139004497941) (lf 68723570860085) (lf 63229100089443) (lf 128653464518686)) (node (lf 102815008792731) (lf 14564335817) (lf 7584211051) (lf 117660227125306)) (node (lf 1876149) (lf 132505178595473) (lf 8255332459) (lf 133055940280416))) (node (node (lf 43432789811215) (lf 16443187381) (lf 136904298930329) (lf 85772107743256)) (node (lf 30238650327047) (lf 1540280) (lf 1892455) (lf 737315)) (node (lf 121508719730843) (lf 5436448843) (lf 132506990739664) (lf 15033983072)) (node (lf 11879653513) (lf 63228026183699) (lf 1007679) (lf 15436054630)))) (node (node (node (lf 1543626759) (lf 34637770743847) (lf 1761367) (lf 3326245)) (node (lf 2951695242168969035784) (lf 12416639157) (lf 123709890863261) (lf 10469269532)) (node (lf 7896026205551422750854) (lf 1876173) (lf 136905372803241) (lf 737326)) (node (lf 10671571086) (lf 4058707078016750108686) (lf 68727329169461) (lf 131955220676686))) (node (node (lf 92919001391241) (lf 131953274978448) (lf 14430134423) (lf 3342691)) (node (lf 5570256915) (lf 4501284810151336165402) (lf 53332555800657) (lf 10469998620)) (node (lf 1269787) (lf 118211393151111) (lf 129758144512170) (lf 123157516910646)) (node (lf 352291) (lf 62127843434513) (lf 2039929) (lf 1876058))) (node (node (lf 13624500363) (lf 8929043885775664726162) (lf 119311441764505) (lf 113259361976336)) (node (lf 117108525703317) (lf 12685107357) (lf 133606435250403) (lf 10604216350)) (node (lf 102815008776331) (lf 14564270217) (lf 7449960551) (lf 15369453626)) (node (lf 30239724199943) (lf 132506252353737) (lf 8255266875) (lf 15705350250))) (node (node (lf 25840603750407) (lf 31339772796967) (lf 9150562459341049888920) (lf 10200924184)) (node (lf 100615582834835) (lf 614467) (lf 495452590436827174) (lf 1876003)) (node (lf 846763051944411276) (lf 14027432139) (lf 1085497268139327664) (lf 15436636262)) (node (lf 15637749897) (lf 963886882651390098) (lf 576527829895462974) (lf 15704490090))))) (node (node (node (node (node (lf 1138823) (lf 16241361010) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 6241820755) (lf 8658034785)) (node (lf 87420906365063) (lf 279253966913847318) (lf 4501428942933745877018) (lf 117657945423896)) (node (lf 100615582834823) (lf 1728707) (lf 1044962122311188646) (lf 16241279011)) (node (lf 1302559) (lf 15906513101) (lf 549502383035138098) (lf 16643981379))) (node (node (lf 10134560903) (lf 4058562945784431820814) (lf 52232641470487) (lf 3227973)) (node (lf 97316510998665) (lf 16711622837) (lf 6510338139) (lf 13087506460)) (node (lf 84122774184073) (lf 56630151028807) (lf 1925227) (lf 15704342574)) (node (lf 53328528793629) (lf 114363102478534) (lf 2040051) (lf 123159664394326))) (node (node (lf 2885804043) (lf 63225878470707) (lf 48934106603545) (lf 3187075)) (node (lf 12013723795) (lf 102816351084699) (lf 123709890961617) (lf 13087522846)) (node (lf 32437673615379) (lf 5436416071) (lf 68727060930667) (lf 131953610063926)) (node (lf 1466531) (lf 132505178595533) (lf 16712016089) (lf 16643981402))) (node (node (lf 86321394720907) (lf 7852204085) (lf 119311441666201) (lf 15369109520)) (node (lf 30238650343447) (lf 4228341791) (lf 860261) (lf 12482723875)) (node (lf 837756402512576650) (lf 50033081278475) (lf 7449731119) (lf 136351925076026)) (node (lf 1035920284480454790) (lf 8855378520966094717072) (lf 4722929499900524331068) (lf 16644874360)))) (node (node (node (lf 1204363) (lf 102266058326154) (lf 14295916693) (lf 3195139)) (node (lf 113810124955783) (lf 828762948696850582) (lf 53332555817045) (lf 126454038577176)) (node (lf 100615985488007) (lf 1646787) (lf 66528037642313) (lf 1335420)) (node (lf 3468267126628559306766) (lf 15906480269) (lf 1099011914909499570) (lf 117661569302606))) (node (node (lf 11208351879) (lf 26941189333009) (lf 423386749323493398) (lf 3211591)) (node (lf 7674638247921714299016) (lf 9150418326558640242840) (lf 6376087639) (lf 123155772080156)) (node (lf 119309428007061) (lf 56630151012359) (lf 4501501009324950503466) (lf 1015854)) (node (lf 18143888220177) (lf 113813011087502) (lf 1990887) (lf 128657222615126))) (node (node (lf 10403029131) (lf 102816485367955) (lf 48934106505241) (lf 86871082516496)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 15101264080) (lf 123155906297886)) (node (lf 50031738740763) (lf 14564270279) (lf 132507057873101) (lf 12482797626)) (node (lf 1482915) (lf 114912858284177) (lf 8389615723) (lf 126458870415456))) (node (node (lf 1171471) (lf 16443154611) (lf 136903762026649) (lf 133050571571216)) (node (lf 30238650327059) (lf 12685090993) (lf 1908965) (lf 13825761358)) (node (lf 103914386186389) (lf 927853687049044106) (lf 132507057856689) (lf 14362894422)) (node (lf 7046897705) (lf 63228026200147) (lf 1056831) (lf 131956831289446)))) (node (node (node (lf 1597587) (lf 4094009387) (lf 16443482325) (lf 3293473)) (node (lf 2951623176328392572936) (lf 31339772715033) (lf 68725718605853) (lf 136349643374616)) (node (lf 7896026205551489900690) (lf 1745097) (lf 132506789404873) (lf 1597486)) (node (lf 87421510402190) (lf 4058707078566841499718) (lf 68727329415253) (lf 15369617486))) (node (node (lf 40133852274697) (lf 16174686377) (lf 14564384967) (lf 3342675)) (node (lf 1204243) (lf 32439015923739) (lf 6376054815) (lf 131951865233436)) (node (lf 7969822186296669536392) (lf 127007486189767) (lf 130307900137643) (lf 113261912113206)) (node (lf 10625756950164884619280) (lf 44535523123217) (lf 1892535) (lf 14362312790))) (node (node (lf 13624270987) (lf 133603213598867) (lf 66526963769369) (lf 100065222246416)) (node (lf 86321931657363) (lf 68723570860077) (lf 106993846205060452603936802) (lf 131951999451166)) (node (lf 102814874558611) (lf 15638077641) (lf 7584211047) (lf 12482986042)) (node (lf 125356406538402) (lf 132506252353741) (lf 8255332443) (lf 136354475212896))) (node (node (lf 43433863553039) (lf 12685058197) (lf 136903761928345) (lf 86871619387416)) (node (lf 47832447049751) (lf 1540272) (lf 495453140528414790) (lf 1335386)) (node (lf 103914386137229) (lf 7315497035) (lf 132506990739632) (lf 1876035)) (node (lf 15637815465) (lf 102157552558725185994768402) (lf 909407) (lf 131957099724906)))) (node (node (node (lf 4764852231) (lf 61026049810471) (lf 48934106587207) (lf 3309867)) (node (lf 97316511015053) (lf 12416639145) (lf 123160135106764) (lf 10940022812)) (node (lf 1253401) (lf 1876181) (lf 9150666052579048063144) (lf 15033172014)) (node (lf 10671538318) (lf 114912858300615) (lf 112434528969722038816768052) (lf 133054732320846))) (node (node (lf 900812294115631238) (lf 1466419) (lf 14430036119) (lf 3342697)) (node (lf 10134659219) (lf 4501284809600976371738) (lf 4722803383716721393744) (lf 10940039198)) (node (lf 32437673631771) (lf 127007486173319) (lf 1062978719843958954) (lf 12214640694)) (node (lf 417827) (lf 62128917192781) (lf 576527280542384216) (lf 15435874394))) (node (node (lf 7453250302387237781643) (lf 8929061900174174208146) (lf 123709622509769) (lf 117657408552976)) (node (lf 954862087250813074) (lf 12685058205) (lf 8634112179769926238370) (lf 376867)) (node (lf 711654513434574986) (lf 15638012041) (lf 7449960527) (lf 126456320278586)) (node (lf 56628540203047) (lf 123709085524113) (lf 8255135803) (lf 16108003440))) (node (node (lf 43433863536647) (lf 31339772698647) (lf 9150593986187843141784) (lf 100065759117336)) (node (lf 118207768879251) (lf 680003) (lf 15638257891) (lf 1876131)) (node (lf 990878240020267148) (lf 14832738507) (lf 1990771) (lf 15705071722)) (node (lf 1400875) (lf 1089987672217763986) (lf 8658067577) (lf 133057014022256))))) (node (node (node (node (node (lf 1204359) (lf 16644014200) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 7852433491) (lf 8657969249)) (node (lf 113809185431687) (lf 279253416822489110) (lf 4501428942933745811482) (lf 10201284632)) (node (lf 118207768879239) (lf 1859779) (lf 1908841) (lf 16241680498)) (node (lf 18144022454287) (lf 14027432077) (lf 16443662563) (lf 16644595832))) (node (node (lf 11208302727) (lf 4058562945234340462606) (lf 47834326425623) (lf 3293509)) (node (lf 114910844559497) (lf 12416524441) (lf 6510338135) (lf 113260167282716)) (node (lf 101715094462613) (lf 56630687899719) (lf 59930565173323) (lf 16107044910)) (node (lf 18144022437905) (lf 936862535504150670) (lf 2040039) (lf 14362124374))) (node (node (lf 2885902347) (lf 63225610002451) (lf 53332287348809) (lf 3219847)) (node (lf 14161207443) (lf 846779546229620890) (lf 123709823844560) (lf 113260301500446)) (node (lf 50029859659795) (lf 5973286983) (lf 68727060930637) (lf 133053121708086)) (node (lf 1859747) (lf 114912858316945) (lf 16711884985) (lf 1015898))) (node (node (lf 112710479126669) (lf 4279914871868140961812) (lf 136903762043033) (lf 126453501706256)) (node (lf 47830836387863) (lf 4228309039) (lf 893029) (lf 12483584058)) (node (lf 1286173) (lf 99740291179273090748661770) (lf 1974385) (lf 12483264570)) (node (lf 1384489) (lf 8855446076609772716176) (lf 1056891) (lf 1015909)))) (node (node (node (lf 1335435) (lf 128654337392778) (lf 14832836821) (lf 3293443)) (node (lf 711647915559436422) (lf 1515577) (lf 53332555817037) (lf 128653061865496)) (node (lf 118208171532423) (lf 1679555) (lf 66528037642281) (lf 12214255662)) (node (lf 3468267126628559273998) (lf 1695823) (lf 2007157) (lf 13825163342))) (node (node (lf 13355835527) (lf 62125695688745) (lf 423386199232135190) (lf 3342663)) (node (lf 936845489248256140) (lf 1531963) (lf 6376087631) (lf 15369207836)) (node (lf 828746454143238280) (lf 56630687883271) (lf 4501501008774590709802) (lf 102266795671606)) (node (lf 53328528777241) (lf 1712209) (lf 1990871) (lf 131955757547606))) (node (node (lf 13624254603) (lf 133603213615283) (lf 66526426882073) (lf 9663963152)) (node (lf 1220629) (lf 102816283967642) (lf 123709823844560) (lf 15369224222)) (node (lf 87421711769747) (lf 15638012103) (lf 130307833233612) (lf 13087752250)) (node (lf 1482921) (lf 132506252353743) (lf 8389615707) (lf 128657893703776))) (node (node (lf 25839664226311) (lf 12685090997) (lf 136904298930377) (lf 136349106503696)) (node (lf 47830836371475) (lf 12617973936) (lf 1941733) (lf 14362001443)) (node (lf 121506572230805) (lf 1053954476615417994) (lf 132507057660081) (lf 737347)) (node (lf 11879653543) (lf 63228026216531) (lf 1007727) (lf 133056342933606)))) (node (node (node (lf 873787397950750854) (lf 4094042157) (lf 14832803989) (lf 3178789)) (node (lf 2951695242168969052172) (lf 66524279136297) (lf 68725987057693) (lf 10201563160)) (node (lf 7896026202252887867526) (lf 1876169) (lf 132506789404841) (lf 13825065006)) (node (lf 87421510402190) (lf 4058707078566841499662) (lf 68727597867093) (lf 126457662455886))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 14564384919) (lf 3318163)) (node (lf 1812127763) (lf 4501284810151336230954) (lf 6375989279) (lf 133051376877596)) (node (lf 972878684850667656) (lf 113812943986823) (lf 129207851638955) (lf 117659958689846)) (node (lf 1335331) (lf 62128917192783) (lf 1761463) (lf 15033172058))) (node (node (lf 11476885643) (lf 6863008549520194945170) (lf 123709622509781) (lf 102264245534736)) (node (lf 99516339626131) (lf 68723570860061) (lf 106994141352965631956762658) (lf 133051511095326)) (node (lf 102814874558603) (lf 14027399305) (lf 7584211023) (lf 123157785346106)) (node (lf 1368103) (lf 123709085556881) (lf 8255332411) (lf 15033401440))) (node (node (lf 25840603750411) (lf 16443220149) (lf 9150593986187843240136) (lf 10200834072)) (node (lf 47832446984199) (lf 1507504) (lf 495453140528414758) (lf 15033172003)) (node (lf 121508719730837) (lf 6241787981) (lf 132506990543024) (lf 1876163)) (node (lf 12416524425) (lf 133604958691475) (lf 909375) (lf 133056611369066)))) (node (node (node (lf 2617434119) (lf 61026049777679) (lf 48934106587159) (lf 3309875)) (node (lf 114908697059469) (lf 12416639129) (lf 123160135106716) (lf 10469359644)) (node (lf 31338296188951) (lf 1026937276964864194) (lf 8855486620552901755048) (lf 827438)) (node (lf 87421510402190) (lf 114912858300559) (lf 134706483601589) (lf 136353267253326))) (node (node (lf 900812294652502150) (lf 32439284441139) (lf 972895731106496662) (lf 3244397)) (node (lf 10403094675) (lf 103916399648939) (lf 4722803383716721393696) (lf 10603577374)) (node (lf 50029859676187) (lf 8486430125394151096454) (lf 129758144315562) (lf 15369420854)) (node (lf 811043) (lf 62128917192777) (lf 576527280542384184) (lf 15704342618))) (node (node (lf 15944059559947) (lf 1482805) (lf 136904298930391) (lf 9664413712)) (node (lf 954862087519248530) (lf 103916332548252) (lf 8929260084949279064226) (lf 1335342)) (node (lf 837756402579759250) (lf 1663051) (lf 7449960495) (lf 128655343566906)) (node (lf 56628540137479) (lf 132505178546321) (lf 4722929499901061333084) (lf 16241279077))) (node (node (lf 43433863667727) (lf 30239992635415) (lf 51133398278171) (lf 102264782405656)) (node (lf 87421443301511) (lf 811075) (lf 128108608643271) (lf 15436374118)) (node (lf 990895282651873428) (lf 15906480331) (lf 549502933931933778) (lf 16107724912)) (node (lf 32438747504683) (lf 1089988771729391762) (lf 8658067569) (lf 136355548954736))))) (node (node (node (node (lf 1335431) (lf 90068884532266470469812234) (lf 14564368595) (lf 3162371)) (node (lf 113810124972175) (lf 101717107957911) (lf 4501428942383386017818) (lf 123155503644696)) (node (lf 100615985488019) (lf 630857) (lf 66528037642343) (lf 16644333688)) (node (lf 17044242358287) (lf 15906611405) (lf 16309313747) (lf 1015875))) (node (node (lf 13355786375) (lf 1450033) (lf 423386749323591750) (lf 3342661)) (node (lf 792713258540826760) (lf 16711622825) (lf 6510338127) (lf 117658213859356)) (node (lf 119307280507029) (lf 56630687948871) (lf 58830516477995) (lf 16241279022)) (node (lf 53328528793625) (lf 114363102478478) (lf 2040023) (lf 15369683030))) (node (node (lf 5033385995) (lf 92487031319405306755432466) (lf 66526963769431) (lf 83572547584016)) (node (lf 12013756563) (lf 103366643826858) (lf 15101296856) (lf 117658348077086)) (node (lf 32437673615371) (lf 7047028807) (lf 68727060930605) (lf 136351656640566)) (node (lf 10773348927599370633250) (lf 123709085573321) (lf 1121530463204868280) (lf 15033213024))) (node (node (lf 112159850864778) (lf 12416622771) (lf 136904298930389) (lf 128652524994576)) (node (lf 47830433718279) (lf 4228309023) (lf 958565) (lf 1597475)) (node (lf 3394471143134332141588) (lf 129206509478091) (lf 62129856946257) (lf 13826023502)) (node (lf 3825541159) (lf 1728595) (lf 1056879) (lf 1876092)))) (node (node (node (lf 1597579) (lf 1053944578863022218) (lf 16443449557) (lf 3326211)) (node (lf 927820697673220230) (lf 31339772813337) (lf 68725987057755) (lf 131951596797976)) (node (lf 118209782210711) (lf 1745091) (lf 108807751488355205353373736) (lf 12482723886)) (node (lf 3468267126078467915790) (lf 44535523139655) (lf 68727597867123) (lf 123159127523406))) (node (node (lf 11208417415) (lf 62125695688721) (lf 14564384979) (lf 3162443)) (node (lf 936845489248256136) (lf 33539064487979) (lf 6376087583) (lf 126454307012636)) (node (lf 972861642219094152) (lf 98531217785703672605851654) (lf 130307900334283) (lf 12214362166)) (node (lf 53328528777233) (lf 53331750412365) (lf 1990839) (lf 133055269191766))) (node (node (lf 10403045515) (lf 133602810945683) (lf 66526963769429) (lf 10939924496)) (node (lf 15944596496403) (lf 1548349) (lf 1859683) (lf 126454441230366)) (node (lf 87421711769739) (lf 13490512009) (lf 131957302001868) (lf 113262180548666)) (node (lf 1876137) (lf 123709085573265) (lf 8389615675) (lf 131956428636256))) (node (node (lf 25840603766799) (lf 12416622741) (lf 123709622395033) (lf 9664692240)) (node (lf 47832446984211) (lf 12617973936) (lf 2007269) (lf 14362632278)) (node (lf 103914386186381) (lf 1679437) (lf 132506789224625) (lf 1597530)) (node (lf 12416589993) (lf 50033618214931) (lf 1007711) (lf 136354877866086)))) (node (node (node (lf 1105927) (lf 7315365933) (lf 9003002018649834406036) (lf 3309861)) (node (lf 2951695242168969052168) (lf 66524279136281) (lf 123709890928797) (lf 86871887822876)) (node (lf 7896026205551489900678) (lf 1745101) (lf 136905372803273) (lf 14362001454)) (node (lf 10671571094) (lf 4058707078566841466894) (lf 68727597867061) (lf 128656685744206))) (node (node (lf 92919001325703) (lf 16174686353) (lf 118211661586583) (lf 3309923)) (node (lf 3422773267) (lf 4501284810151336230938) (lf 1843297) (lf 136349911810076)) (node (lf 972878684850651272) (lf 127008023109831) (lf 129758144512202) (lf 12214550582)) (node (lf 319523) (lf 53331750412305) (lf 1117025763931635894) (lf 827482))) (node (node (lf 13624369291) (lf 8929061901273753084066) (lf 136903762043093) (lf 13087408144)) (node (lf 99516339658901) (lf 12685107381) (lf 106994141370980030466244642) (lf 136350046027806)) (node (lf 102815008776339) (lf 15638143177) (lf 7584210991) (lf 12483076154)) (node (lf 30239724216359) (lf 132505178579089) (lf 8255266907) (lf 15436914790))) (node (node (lf 43433863536651) (lf 1499191) (lf 9150593986187843240088) (lf 10939990040)) (node (lf 87421443301523) (lf 581699) (lf 495453140528185382) (lf 15033720928)) (node (lf 121508719730829) (lf 7315529805) (lf 132506722107568) (lf 15435874371)) (node (lf 15637881001) (lf 1089988771796639938) (lf 778303) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 4058562945784431853606) (lf 52232775721031) (lf 3350935)) (node (lf 97316511015049) (lf 16711622839) (lf 123160135041180) (lf 100066027552796)) (node (lf 31337759301641) (lf 1630279) (lf 9150634525732254580904) (lf 1876014)) (node (lf 18144022470681) (lf 114912858267791) (lf 1103514964915290292) (lf 13825441870))) (node (node (lf 1138699) (lf 63225610018867) (lf 1777753) (lf 3309941)) (node (lf 12013707411) (lf 103916399648923) (lf 4722803383716721328160) (lf 100066161770526)) (node (lf 50029725442067) (lf 8486466154191170060422) (lf 129207784521898) (lf 126456051843126)) (node (lf 1368227) (lf 62128917192721) (lf 576527280542253112) (lf 16107044954))) (node (node (lf 24740957921293) (lf 3825639475) (lf 123709622509721) (lf 123154966773776)) (node (lf 1237015) (lf 4228341815) (lf 8929278099347788546210) (lf 12214255651)) (node (lf 837756402579759242) (lf 50033081294923) (lf 7449927759) (lf 131953878499386)) (node (lf 100616656707719) (lf 132506252353681) (lf 4722929499901061333052) (lf 16242221170))) (node (node (lf 87420906365067) (lf 279253966913945638) (lf 50033349713947) (lf 13087473688)) (node (lf 100615985504407) (lf 1630403) (lf 15638257863) (lf 15704809578)) (node (lf 990895282651873420) (lf 13758980237) (lf 549502933931933746) (lf 16241279043)) (node (lf 58827026571307) (lf 1744981) (lf 8658067553) (lf 16107143280))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201e32f822f0e35 0x20262a985550f29 0xe9a405c3510639 0x1c82406c3ab0692) (w 0x1c92407c7eb0aae 0x203e40785530ac2 0x1f4a408c1db09f1 0x1a2a409c7cb0a0e)) (q (w 0x52c0c4481588a6 0x20661e283a6902f 0x20563f788150f95 0xc7240dc14b0ea9) (w 0x141c2dd481d88c6 0x1eec0a5875a903f 0x208e2a985f89043 0x20961d483791015))) (q (q (w 0xf2e1e283cb0639 0x87a413c1db043d 0xc7c1d4482983f6 0x66c06081989057) (w 0x20be0ab82c8905b 0x16ea418c0fd0335 0x6c426048338a0a 0x17643a94835877e)) (q (w 0x15643f548378bae 0x12943d048398aa2 0x12ac3da483b8946 0x20ee41d883d8f46) (w 0xeaa41fc14b0315 0x12a43644825904a 0x12bc36548418946 0x882420c8410f6a)))) (q (q (q (w 0x111c26048438406 0x196c19b8664908b 0x70c1298014908f 0x212e28385c09093) (w 0xf0c18e484d8bf6 0x952427c349067a 0xf342b8485184ce 0x215615081d290a7)) (q (w 0x132a42bc46f0995 0x4040cd4859879a 0x2176080819690b7 0x1cd242fc6bd0e2e) (w 0x21860cb80ff0202 0x218e3b586ef0029 0x219622f8101025d 0x132a433c23305e9))) (q (q (w 0x12ac364486987b2 0x1d4c2e6876490d7 0x1dbc379801490db 0x1d4c0a9815510df) (w 0x21ce42e883a90e3 0x21d63e284ab0f65 0x21de38587890029 0x21e637b87710029)) (q (w 0x21ee3a686e50029 0x189a43ec2dd05e1 0x21fe30c83090c22 0x2152440c3370745) (w 0x116440e4855854a 0x12b425887a088b3 0x21bc044878c903b 0x21e4044878e9107))))) (q (q (q (q (w 0x221e0448014910b 0x222625384b10f45 0x222e38d84a50e2d 0x5760af800b02b9) (w 0x1cda0afc3c10639 0x1ee2446c7350956 0x52447c7a70956 0x1ee237dc31d0df6)) (q (w 0x1f12448c7c90946 0x52449c7d50946 0x4b244ac7310dc2 0x1d1a44bc29d01fe) (w 0x226639c8735088e 0x66244dc5570445 0x227e0ac889d8112 0x22863f3870b10a9))) (q (q (w 0x1c2e3f3870b03a5 0x1b8639e86e110a9 0x74a451c5c90bc1 0xc22452c7a70dde) (w 0x1d640e948a78c42 0xb9439546e58dca 0x56435e48a98e92 0x1c3438982e71092)) (q (w 0x1cc40ac88489157 0x22ac17482e50d7e 0x71c30886189157 0x186607b81968c23) (w 0x129436548ad82ae 0x22438a48af8966 0x5640ab886e9163 0x5640ab80149167)))) (q (q (q (w 0x22de26c8538916b 0x1b6245cc4a5097d 0xfb424148bb8bf6 0x17fc2fd87d2917b) (w 0x1bdc3e481d2917f 0x10540ba80dc9183 0x14c04648c384e6 0xcfa462c3a90746)) (q (w 0xdec18e48c785fe 0x232626483a30602 0x20dc3ae85db0f79 0x232e1e088c8906f) (w 0x131c466c0bb1185 0x16a467c137026a 0x1c3a02dc37b02ba 0x1b02468c6bd05c6))) (q (q (w 0x234646882e905c2 0x234e05e816b01b9 0x233c0cb841104e6 0xa7417880ff112e) (w 0x21ae43586c6919f 0x21ac25984af0f41 0x1b3c2af86c490d7 0x235e1f687ba91ab)) (q (w 0x1f0a46cc5c90bf1 0x5246dc6d7095e 0x37246ec6dd0e26 0x5b605e841502da) (w 0x1bae3b386eb0029 0x22bc3d184a90d8d 0x1b5426886d0915f 0x1aac09e87b491bf)))))) (q (q (q (q (q (w 0x213e427857691c3 0x147a0f1c1bf03c5 0x238e2ba857306a6 0x23962ac85530fe5) (w 0x92616b8249058d 0x239e1a883570aed 0x23a63f9855d0e49 0x23a42ab85510e45)) (q (w 0x1c5c223872891d3 0x1c6c2ae87cc91d7 0x1f5424987b491db 0xe0c2a748ef8d56) (w 0x163c2df48f189da 0x23d6074828291e7 0xae247bc33b0751 0x23ee16a88f98406))) (q (q (w 0x20ea47ec44d0b7d 0x90c15b48ff8832 0x240e2f7857e9203 0x1f343e5890589a2) (w 0x241e3e987d50b1e 0xea41d5837906d9 0xb1c02a820c9213 0x242e37b82eb0592)) (q (w 0x15042a185730f9d 0x9b415581f70bbe 0x17a448582f3059e 0x1f542c787cd0bde) (w 0x90c3aa823b0fa6 0x16b43e885b1120e 0x23fc3d185b50e72 0x23fe3e486f710aa)))) (q (q (q (w 0x15dc2b983830a99 0x582483c1cf03ee 0xc0c21e490b800a 0x76c3dd490d85fe) (w 0x114c2df490f8e6e 0x244e2a185dc9223 0x17bc48ac2430afd 0x246619c83aa922f)) (q (w 0x220a48dc23b0afd 0x22c47f84a70946 0x55c0cb491d9082 0x134448b8753123f) (w 0x1cdc3dd87c10b1e 0x16d447f84a30f7a 0x247408485ad0b62 0x9b416e491d9082))) (q (q (w 0x1e3448e883a9243 0x247647f84a70946 0x434491c1090029 0x249e1d683a8924b) (w 0x1fb2494c4ed0a99 0x1eba495c5b10b5a 0x24b649587a90b56 0xaaa497c5e91095)) (q (w 0x9b416449318b6a 0x2444342493384ce 0x16b43e0858f10b6 0xa342f4891d1076) (w 0x224c42088ff0946 0x23fe47f84a30f86 0xa1248ec2d50bc5 0x24de0ed89358486))))) (q (q (q (q (w 0xb3249cc2030449 0x169c41d493b841a 0x22d449d48ff91fe 0x1ed249dc0890116) (w 0x181a49ec78f095a 0x430a893f8c86 0x7fc1028941838e 0x81628285bc83ff)) (q (w 0x88c4a1c22705e9 0x1ac47f85f70be6 0x251e2c786d6928b 0x252638d84a30e31) (w 0x76c4a44945928a 0x108c1404945928a 0x108e2fb85ef0b02 0x25143e585b11079))) (q (q (w 0x1e2c49d8750907b 0x129c45786ef0ed6 0x16c43dd46ef894a 0x251441e883b0946) (w 0x24ee2da8736907b 0x24e24a2c4a3107a 0x8ec14586ef03aa 0x41c2c784d10afe)) (q (w 0x218c3d887af0f52 0x22c2d485af0b66 0x1e2c44587350112 0x251445787ab0f66) (w 0x17cc2f784a7094a 0x20f403588ff0bee 0xa2c0ea84f88ddf 0x15fc2be823b0842)))) (q (q (q (w 0x21e408385f30bde 0x13443c780890116 0x222445787a30b1e 0x16d43e987d10f96) (w 0x1ce42d485af0b66 0x20f437787d50f9a 0x104406e442191fe 0x4b409a82d70ddf)) (q (w 0xd6401d483d85e2 0x222e0cb88409113 0x22be3f785b10f61 0x22bc2d285a70f51) (w 0x23fe4a386d8915f 0x25162d185a70f5d 0x251440085ad0f61 0x20ec2d687c0928b))) (q (q (w 0x1cd42d787ae928f 0x16d42d687449293 0xb5445149499292 0x24ee49d883a9297) (w 0x181e30486070001 0x2442304c349118d 0x150c2f14911852e 0x253e01883a8929b)) (q (w 0xa0a4a8c2430569 0x18241d34953852e 0xb7417746098756 0x1d8c101872892ab) (w 0x128c253878c92af 0x2444342493d927a 0x17a44adc85b12b3 0x1f0c2c785b50e6e))))))) (q (q (q (q (q (q (w 0x16b425187c10b4e 0x240e2c7890292bb 0x1f3426885a70fa6 0x16b43e885b10f96) (w 0x108441d889312ba 0x56419c890892bf 0x16443c4909916a 0x10ec08681090756)) (q (w 0x8ec484819d059a 0x163c48b875512be 0x1f4c3e587d109a2 0x1dc437b87cd0e72) (w 0x1084449893d12ba 0x16b42d885a70b6a 0xb3c2f044219076 0x25760ed82829213))) (q (q (w 0x16fa210c4211081 0xf2418e495f852e 0x17bc12182ba92c3 0x76c11249638bee) (w 0x125416a85e092cb 0x248a4b3c5ef0bd2 0x6640cb80510116 0x2104251893d0ede)) (q (w 0x258c09c883b0382 0x22c4ad492383f6 0x1f0c2c785e91166 0x25624adc5a70946) (w 0x163c4ad887390e6 0x224c49e87c30ea6 0x17a4491883b0b4e 0x128c49d88410946)))) (q (q (q (w 0x251a491c4a3128e 0x13a426e49478946 0x22c0cd4959838a 0x1aa40a6886f12c7) (w 0x163c4ad875312ce 0x1bcc49285a70f86 0xda443984a30ede 0x13743e1853f0b1e)) (q (w 0x1bcc49d85a70b62 0x2244449893d0ede 0x248c4a3857b1076 0x10842f484a31082) (w 0x22141b483aa8de7 0x10ec0868109124a 0x21ce1c686f70ee2 0x224602a80570a7d))) (q (q (w 0x224e477894b0d55 0x22d43aa8879029a 0x1f5437b87710bd2 0x21cc0cd46f79082) (w 0x24f437984211082 0x224437b808b1076 0x1f442c788731116 0x16c42d687d312b2)) (q (w 0x20ec420893d0b4e 0x1bcc3ea87710842 0x1bce2a085de8843 0x1bde02880530a7d) (w 0x88a211c58f0845 0x76c13f483b83b6 0x21ce121827e9083 0x222e2d485a70e69))))) (q (q (q (q (w 0x248e02a80510331 0x24ee2d285a309b9 0x24f62d785b309b9 0x15404588b50415) (w 0x251e0e081970336 0x25924adc22f0441 0xa024b3c5f70be6 0x3ec21e496981c6)) (q (w 0xa024b5c01308b2 0x37c141496d8486 0x25c611880a692df 0x524b9c3c90751) (w 0x15c24bac0fd01ee 0x17cc11049778a26 0x4240cb49798bee 0x25f62a0857092f7))) (q (q (w 0x1e7a317c6430c5d 0xf34262497f8b1e 0x260e04588dc9303 0x17024c2c08b1061) (w 0x141c2de4987889a 0x262e206831c9313 0x147a4c6c297125d 0x263e2b8857503e6)) (q (w 0x264622a845b0639 0xc724c9c5f712a5 0xd2c18e499588da 0x26662c7857c932f) (w 0x10f24cdc9910995 0x15042ee499d9322 0x26862c785bc933f 0x13d24d1c0730441)))) (q (q (q (w 0x90c2c049a583b6 0x26a61468280934f 0x13da4c9c1db1325 0xe740cc49ab8be6) (w 0xf1c0af49ad8992 0x26be1e6823882bf 0x26c62fb85f31085 0x26ce1e780870749)) (q (w 0x1de24dac3cd0745 0x16d42d8873103b6 0x8bc1d5806b0446 0x195c46e89b50efa) (w 0x1dbc255876b1366 0x24007801305fe 0x218a4d9c5f70be6 0x524dbc86f0956))) (q (q (w 0x26ca33bc67f0cee 0x12b43dc49b38602 0x9b417949b98f26 0x73411c89bb85ea) (w 0x8c401e80a8937b 0x1882054c07f015a 0x18861848001127e 0x214412a826905e1)) (q (w 0x8f4120894090a3 0x269628389a4927f 0x1f0a2d0c2750b41 0x12824dfc79d095a) (w 0x17cc4d249c185b2 0x7260e48014934b 0x270e43784ad0dd5 0xbcc17881ef0555)))))) (q (q (q (q (q (w 0x271e1ec831c938b 0x1cca4e4c07f0331 0x1a124e5c737095a 0x131a4e6c681095a) (w 0x11e44e7c4cb0702 0x1e2a4e8c311062e 0x274e40e878d0956 0x71a4eac22f0445)) (q (w 0x23e43d5487f90fe 0x13241a884c691f3 0x1c54258871693af 0x276e0ed828493b3) (w 0x27763a884ab0ea5 0x277e3d081410d4d 0x27863d484ab0f75 0x278e38b84ab0e31))) (q (q (w 0x279634184ab0d09 0x150c4f3c4930bc5 0x1efa4f4c5ef0bd2 0x136a4f5c7ad0956) (w 0xc5c24f44db89d2 0xefc260449d893a 0x27b62d18728893f 0x6224f7c5db0f7d)) (q (w 0x13224f8c4b301ca 0x17fc2fc49f387aa 0x16c426e49f58946 0x176c45e44dd8b5a) (w 0xd7c1b1862093ef 0x15361c3854c93f3 0x15da4fdc2330ae5 0xb8c0c449fd8a22)))) (q (q (q (w 0x52c24249ff8296 0xfbc1f486209403 0x11bc234831c9407 0x26562338994940b) (w 0x15c24e3c3d3138d 0x1c40c54a078a9a 0xb8c09d81889413 0x191c0d086709417)) (q (w 0x2b4010803c941b 0x123c2424a0f8162 0xac4624a118b9a 0x13c1d34a138752) (w 0x158c2fc4a1580ae 0x28660fa803a942f 0xd94307861f0c61 0x203c2fc46318002))) (q (q (w 0x287604383a89437 0x10aa50fc5cd0e31 0x1fc0c94a2181d2 0x288e06f842a8327) (w 0x1caa512c3ad0725 0x3cc2154a278bf6 0xb9c07981889453 0x1af40a7869c9457)) (q (w 0x1caa516c1a7035a 0x114c25e4a2f8b9a 0x28ce24784bc9463 0x78a51ac23105e9) (w 0x69c33c4a3783da 0x28ee193842a9473 0x12f251ec48f0bb9 0xb9c2fc4a3f892a))))) (q (q (q (q (w 0x290e424820a9483 0x1c84522c55f0bf1 0x1af44ff870e948f 0x292e247872a9493) (w 0x28bc2c68a3d0e55 0x293e16c82f0949b 0x17e2313c6270611 0xb9c3864a518b9e)) (q (w 0x12bc0d38a4894a7 0x207c3924a498d7a 0x203c28384f294ab 0x4a40534a578e4a) (w 0x16342a08a3c94b3 0x1c8252dc72b0b9a 0xb9c4b44a5794ae 0x29761d684be92d3))) (q (q (w 0x1cac52fc48f0975 0x54458811894c3 0x22c638986dd0186 0x162429f80511485) (w 0xeb44758a609487 0x168c389833f0746 0x298e18b854e94c3 0x298a532c2970b81)) (q (w 0xcfc530871b136a 0x1c4c38f85ad13c6 0x17342fc4a618e32 0x299e09c8a1094c7) (w 0xc5c534c71f0a9d 0x29b625685f894d7 0x1c3c537c2091091 0x162c29f8a6d05be)))) (q (q (q (w 0x29c62d7870d0e26 0xb32536c55f14d9 0x29b416f870f116a 0x29c4539c5890a62) (w 0x1cac2e68a290d7a 0x23ac52685af0e1a 0x157c2a087130dba 0x293638b8327095a)) (q (w 0x131a538c4930d39 0x295a53ac40f0826 0x22440cc4a77899e 0x14fc5218a6f0416) (w 0x28a435e8a730b16 0x12b453a872b0b9a 0x168c526871b064e 0x1c5438985ad0e2e))) (q (q (w 0x1c34390871914c2 0x27e2521c6dd0b5e 0x157c5204a6f87de 0x215417a4a41895a) (w 0x29ac265856d14e7 0x290c21f844d0cf2 0x168c3948a4d0e36 0x298438a85ad0e2e)) (q (w 0x1c8438f86dd0e32 0x293616f85f89487 0xe4a52aca550e41 0x1c542af8393864e) (w 0xeb452a8a61879a 0x1c8452d871b098a 0x168c394871706ba 0x16342d689e30e32)))))))) (q (q (q (q (q (q (q (w 0x1c6a53cc413081e 0x29f64758a7b898e 0x16b4207841314f2 0x21544334a798b46) (w 0xb7c531880f03a6 0x54424824f0e1e 0x1c34389871f0dba 0x28a40cc86bc849f)) (q (w 0xda40298715064e 0xb7c53148559122 0x215438988490e1e 0x1c5c2d7870d0a5e) (w 0x65c52448558b5a 0x31c061867901d2 0xda400a8849049e 0x1b7442a855f0e2a))) (q (q (w 0x16bc38687210e26 0x16b44f187190e2e 0x1c6c2978a790b16 0x662127ca430e56) (w 0x1c3c45a884900a6 0x1b7417382df0d7a 0x17e442ac70d0e26 0xa02524c5af0b16)) (q (w 0x11a433c80e9052e 0xb540a082b694ff 0x105c24b869d1503 0x212405f870f14fe) (w 0x157c38a8369002a 0x1c4c36e85cd1492 0x16b438b870d0e42 0x215411d85a30e52)))) (q (q (q (w 0x93c39585af0b16 0x29e42d689e30e32 0x1af2127ca430a5e 0x216438a4417827a) (w 0x2926390880f0abe 0x21545248a630e55 0x93c21f88eb0e36 0x1c644f18a790b16)) (q (w 0x16b42d78a430a5e 0x10fc53e424f8b46 0xe9c01683a290ab 0x29261d684ba9487) (w 0x290c38a4a799486 0x296e52d871894fb 0x29ea53fc44d12bd 0x296e209840f14b6))) (q (q (w 0x12ec1d683b514f9 0x29ee38d87251496 0x65a53ec0310755 0x8cc1794a8381fa) (w 0x93415e81d3150b 0x162429f820b150f 0x2a26001871f0dba 0x20c545c0690159)) (q (w 0xb1c32882d9046e 0x12ec38783ad076e 0x162c2988a6d05be 0xc9c51486bd1512) (w 0xc3908a790e2a 0x123c2e685af0e1a 0x278c4758a7b0e56 0x16b438b85a314b6))))) (q (q (q (q (w 0x1c6438d8317049e 0x18dc26b8a5694f3 0x18941d48635063e 0xeec3288309010a) (w 0x1c441d683bd077e 0x1c94291871d0db6 0xa3417a43bb8976 0x2a260fb82f494f7)) (q (w 0xeb4546c2330aee 0x1b7412681d30976 0x168c47589e30e3e 0x292c1dd88510b5a) (w 0x29e4297836b0b16 0x1c4c36e871b11d6 0xc1ff83170af6 0x168c39485af000a))) (q (q (w 0x278c38c824f14b6 0xf3452143bb8b5a 0x162c543853e94f3 0x1a72543c71f0dba) (w 0xb34167815113ce 0x2a1c2c48531058e 0xc9c51486bd0a82 0x16bc386872b0b9a)) (q (w 0x29b24f3c5ad0e2e 0x1c544f3870f05be 0x29ac39585cd14f2 0x296c2d7870d0e42) (w 0x16b44f18719049e 0x8409749e78776 0x290435e80fd0336 0x1c542e684c7082a)))) (q (q (q (w 0x19e45358a790e56 0x1c844f3843f089a 0x1ca438b85af0e1a 0x16b438c824f0b46) (w 0x293438749e78776 0x293653286789483 0x1b741268a8d03a5 0x29a442883cd0e3e)) (q (w 0x16bc00283170dba 0x279c297836b0b16 0xc18b87130776 0x131a127c24f14b6) (w 0x16ac12743bb887e 0x214651389ec849f 0x290c19f424f849e 0x94438649e78746))) (q (q (w 0x12ea4f6c8d105ce 0x17f424788eb076a 0x296c264871a94b7 0x278c4f387190e2a) (w 0xe1c1be85ad0b46 0x1cac2a587250706 0x1c7c389824f063a 0x52c241424f8b56)) (q (w 0x2996193842694b7 0x163440f4a6b8e2a 0x29e625785f894db 0x29ca543c35d0901) (w 0x69c3288679046e 0x29ce38f86dd0352 0xc22547c8eb0979 0x215453246238c46)))))) (q (q (q (q (q (w 0xe0c4f3871513b2 0x1c84389837d070e 0x93c1f38a690e2e 0x21562d185ad0b56) (w 0xda429f80510755 0x120a19fc33f002a 0x19e435e8a830272 0xcfc21480e901e6)) (q (w 0x1c5c38687130dba 0x23ac535848f0b9a 0x109a19fc7170e42 0x260438a83270776) (w 0x1c644f1833f0e36 0xc741fa84070812 0x1c5c42a854b0e56 0x16b42d185870e42))) (q (q (w 0x93c1f385ab0b5e 0x297a127c7130e3e 0x28e435e433f8946 0x5449280fb07eb) (w 0x12ea42ac7130dba 0x279a492c3b5094a 0xc740af89d986ce 0x297e09c84849473)) (q (w 0x1c62184c6250611 0x173453c4625891e 0x29244f34a6985ce 0x16ea535c71506ce) (w 0x12fa53cc5070c02 0x180c25d4a83891e 0x6a411b86509523 0x28062ed8a009527)))) (q (q (q (w 0x157c279c32709e5 0x176c0a08484952b 0x2a6653b8536952f 0x263a54dc5cd1435) (w 0x27b435e4a9d879a 0x2a7e16f870e93db 0xf92458c0291161 0x2a864f383ab010e)) (q (w 0xdaa551c1af0979 0x2a9629c853700b2 0x294c35e4a7794ee 0x2a465258a9094a7) (w 0x2a9e4c783ad0e32 0x29da554c9fb03a5 0x1c5419383170e26 0x93c2d187290e42))) (q (q (w 0x120a53bc5ad0e2e 0x13e40ee848514de 0x29c2537c3270abe 0xb2409c8a6f02a2) (w 0x14244fd81d305ae 0xb7c3878a950a0a 0x1c7436e86db0e22 0x1af42e683ff0e3e)) (q (w 0x1c3438a855f14d2 0x2a9426785890bf2 0x1ca42d787130b9a 0x157c39583170b46) (w 0x1c642d687170e2a 0x1426127872114ee 0x29a64078a690e19 0x22d445688870331))))) (q (q (q (q (w 0x113433c89851482 0x221e2e687130dba 0x1b7445a89851499 0x25d452648b58e26) (w 0x22d40cb81990112 0x132a45ac7130dba 0x1c3a4bac4c9081a 0x16bc38682df116a)) (q (w 0x221c2fc85a30e52 0x1c342e68a690d7a 0x1cac2d687170b5e 0x1c94283880f0a12) (w 0x2a7439085a30e52 0x93c38f85090e32 0xed454845098b46 0x2a6c39548878e2a))) (q (q (w 0x22d62d7870d05ce 0xb0c12989830331 0x14e429b858b00b2 0x14d453382cc9483) (w 0x295c18f8aa106ba 0x1c3c52084cf0b12 0x16bc386871305be 0xc5c4758725110e)) (q (w 0x93c2d685a30e52 0x142438d88b50d7a 0xb222c4c72b1536 0x22d60a8888785b2) (w 0x1c6c47583ad1521 0x263c2d687290a12 0x162438f824f0b46 0xdec54c45098e32)))) (q (q (q (w 0x1c8438a83270776 0xdec1bc84c88777 0x162652b84cf0a6e 0x29063908715064e) (w 0x28e452089c7131d 0x1ca42d68717049e 0x1c4c284831d0b46 0x24945354a418e3e)) (q (w 0x1c9438b87131496 0x1c6c4758aa70e32 0x1c7c284831d1482 0x1ca42d6824f0e26) (w 0xeec40f45098b46 0x1c9453a831d1472 0x1c5c39087130e3e 0x14242c685a30e52))) (q (q (w 0xeee12785ad13c6 0xeec4c783ad14c1 0x168c38b87210e3e 0x14242c2853706ba) (w 0xeee12785ad13c6 0x16742dd85051551 0x1c944c78379063a 0xeec38d88eb14da)) (q (w 0x14242c685850a6e 0x93c389871f0dba 0x278c2d187290e42 0x168c3948a270b5a) (w 0x142628885708777 0x17e21ddc5ab0775 0xc144ac45858bfa 0x136e0e284da8dbb))))))) (q (q (q (q (q (q (w 0x78212dc1c304b5 0xc0c1fc41bf837e 0xfe6277859e83c3 0x96226fc1c509bd) (w 0xc0c1fd42598386 0x82e0e0820a87f7 0xdaa106c1c10419 0xc0c1fb436b8602)) (q (w 0xff618183fc87ef 0x95a19ec2ff0679 0x70c12a42578386 0x83e0e0820e84ab) (w 0x146a1b6c30106d9 0x13ac28e451b89d6 0x148627585208a3b 0x147a2a7c4ed0a9d))) (q (q (w 0x2244c1451f89d6 0x24960e2893a8b3f 0x168249dc1c51279 0x71426e45a18826) (w 0xd9617c836489bb 0x143a103c1b9040d 0x139c2cd450f89c6 0x91e0dd82468b37)) (q (w 0xfca2a4c4e50a91 0xbdc19743f385f6 0x13560de84d4865f 0x135a269c1bd09a5) (w 0xa7437044d7837a 0x24463018910927b 0x28424acc4af13fd 0x181441a49838946)))) (q (q (q (w 0x22ae12888aa906b 0x23ea508c605093d 0x17344fa48fb8b9e 0x18c617c863093eb) (w 0xa1202dc49900b5 0x6e40ff4a2785be 0x2906173828083ff 0x27e2526c4a50855)) (q (w 0x173424049f985f2 0x282625a8a0894af 0x280a519c4a31465 0x128c2414a0385f6) (w 0x232e18888ca94c3 0x2427c2ff109d 0x183c000460d8c1a 0x630580008c1f))) (q (q (w 0x71a305c615038d 0x190c31441c78c2e 0x632280008c2b 0x184a30bc6410c45) (w 0x18d430646138c6a 0xc2631a83088c1b 0x52307c61f0c1d 0x71400a41cb8396)) (q (w 0x6d60da8014838b 0x520e0c1c10029 0x1aec00a41c38386 0x188e37e80148c3f) (w 0x52314c7050029 0x1a6c00a46358e02 0x190e38380148c83 0x52322c6ff0029))))) (q (q (q (q (w 0x1c0e940158c9e 0x3600681d2800f 0x74a008c01103a5 0xbf426a41d38dd2) (w 0x134e17e84d289ab 0x135226bc2fd09ad 0x138426944d589c2 0x135e27084d689a7)) (q (w 0x137a327c30509b5 0xc1449244df89d2 0x1aee182893a8d37 0x1372277c4ef0b41) (w 0xc140e244dd860a 0x6d637381b4838b 0x187a0e9c77503a5 0x1de431145a18d86))) (q (q (w 0x188e3c086288c3f 0x1902314c77d0c69 0x1e1432146358d46 0x190e3bd86448c83) (w 0x28aa00ac6570029 0xb8447d46458966 0x1ba62578a008dcf 0x28ca02dc38900b5)) (q (w 0x12cc51446fd8bfe 0x1c0618c88ca8dff 0x131a382c4ab13ed 0xc74383c409080e) (w 0x1de61dd871f0e26 0x135a465c31f0745 0x263c2c448fb8c6e 0x14dc38a8379064e)))) (q (q (q (w 0x161c38b8a390e52 0x1de418b85ad0b46 0x93c38f87130e42 0xe4a2c4c5ab0776) (w 0x17e21c9c55906c2 0x253439147798ab2 0xe4c38a49258b12 0x1c944fbc3cd1277)) (q (w 0x1c8c2eb83ad124a 0x1a7416a84cb0b12 0x2496244840d092e 0x263a4fbc3ad13ed) (w 0x1c0e14a019252 0x12242644a29801a 0x28ce2eb85f89457 0x299e1d683c11275))) (q (q (w 0x15d2534c3610901 0xa408a4a6b870e 0x29be02a820c94db 0xada538c20d0599) (w 0x12242404a758296 0x183430e4a7786c2 0x278c49d87168c3b 0x162439187190b5a)) (q (w 0xdb453e493b875a 0x66c0cc81591156 0x27b44ba893b0b3e 0x1c4c38f831d0b12) (w 0x1c3c2fc88ab84a6 0x104c395858b124a 0x1c842ac84db0812 0x1c4c38f831d0e2e)))))) (q (q (q (q (q (w 0x1c642eb85ad13c6 0x5f2492c5890e46 0x1c3a49dc2d902a2 0x16bc38682df1156) (w 0x131c203840f0b16 0xc742c484db0e42 0x17e449287130e3e 0x16b44f187210ab2)) (q (w 0x162439187190bae 0x16b44fb8716881f 0x103c300872512ea 0x1c84391871913c6) (w 0x168c39485ad0b12 0x103e389871f063a 0x10fc52f8a23032d 0x1c3417389cf0d7a))) (q (q (w 0x12242eb89e30b5e 0x1624391871906c2 0xdec4f38715064e 0x1c5c389840f0702) (w 0x15642fc87210b5a 0x175c2d689e30e42 0x136e2c487230e32 0x1912455ca670991)) (q (w 0x136c4554925827a 0x278c20787170e42 0x162439187190b5a 0x4e40cc440f90a2) (w 0x16262ad8a3289b7 0xdb2428c55b0bf1 0xea41d188ab80a6 0x288e494857093db)))) (q (q (q (w 0x28ce38a84ad0e31 0x53c0cc804902f5 0x103e2d5840e94cf 0x5fc05d827301b5) (w 0x27ca06dc19702f6 0x144106417f8932 0x2a460cc82cd14fb 0x34008800711b9)) (q (w 0xbc415282a1152b 0xc845014a998e3e 0x27c609e89f0953b 0x1322550c0f30319) (w 0x136c2424aa7879a 0x14dc552835d073a 0x136c20b848489b7 0x14dc1ae87190e26))) (q (q (w 0x43408481c0882f 0x278c257899d0d7a 0x14e41b4839b082e 0x10244788537154a) (w 0x1c8c36e84970d3a 0x1c642e985dd0a86 0x1c94244840f0e4e 0x1c4c38f831d0e56)) (q (w 0x103c39587270b1e 0x267614e867889b7 0x2a921f8c3f113f1 0x163c2e98713133e) (w 0xf3436e87270e52 0x12b44fb499f8e32 0x2a424fbc3cd0e2a 0x1af43878a5f1236))))) (q (q (q (q (w 0x16d438682e705be 0x16241b089f70e2e 0x12244cf872309a2 0x103c393858f0ba6) (w 0x1c5425687210e56 0x1c6439484db079a 0x246e14b85bc89b7 0x1c4c38f89750639)) (q (w 0x133c2be44db89b6 0xa3447e8678933f 0x174c48482f11532 0x12242d887170b1e) (w 0xbc2484c72b0e32 0x242426d4a5f851a 0x136e20787270e52 0x1c5455283930e45))) (q (q (w 0x2a42484c7190e26 0x1c3c0cb81991162 0x4e409e81410d7a 0x24241c68483082e) (w 0xfb42d485d311e2 0x1c9c38c85a70e2e 0x25d4244869d075a 0xc7424b87210dba)) (q (w 0x136c20787130e3e 0x278a20bc4db0b4a 0x105e26d84170b4e 0x2a52279c4d109e5) (w 0x22c638f82a3054e 0x2a942b489098b8e 0x1c4c1e689f70e46 0x25d42d287210e32)))) (q (q (q (w 0x169436e85a70e2e 0xc74209840d082e 0x103c26d87130e3e 0x136e1138a7a882f) (w 0x12042be85250bb9 0x29ee0a084828a4b 0x14c00188c70751 0x17e2555c36d1553)) (q (w 0x3942144aad8ba6 0x5443874aaf889a 0x2ace2aa85f89563 0x286a55ac28d05dd) (w 0x105c2634ab78b62 0x2aee2c78a549573 0x257c38685b314a9 0x10fc394872b0b1e))) (q (q (w 0xc7455c84690cf2 0x103c39387130e3e 0x16cc532872094ab 0xf3438a895f0e1a) (w 0x2af42c7872a957b 0x11a433c843f12ea 0xc7422a871707da 0x103c39387130e3e)) (q (w 0x295652a87291572 0x291652285b10e41 0x66a532c3ed14c9 0x163c53c4abd8106) (w 0x10ac035882a957f 0x2b0655987249057 0x1c62561c5d50bf1 0x150c2ef4a5594aa))))))))) (q (q (q (q (q (q (q (q (w 0x2b1e0f98a88958b 0x2954263845513c5 0x105c389871f063a 0x252e249894a882f) (w 0x15162a3854510fd 0x2ae22a3c23905e9 0x1c7c18e841708ce 0xfb42be44178e26)) (q (w 0x29562af872090ff 0x191255cc0e50319 0x21443914ac98272 0x4f4249848290a3) (w 0x2b364e784169597 0xb64567c29d05e1 0xb9c468870d15a3 0x49c0bd4ad38306))) (q (q (w 0x7c411c4ad5832e 0x2b5e467829d05ea 0x2b6638782df0e1a 0x1af456c815115a9) (w 0x267c29b4ad395a6 0x29a4391499f8ba6 0x1c5c1f6899f933e 0x103c393858f0ba6)) (q (w 0xdec1c384890e52 0x2afc3924a69882e 0x29a42d88721131e 0x1c9c38f83870702) (w 0x29a63948417081e 0x2b4c34e8493133d 0x174c38b89d107da 0xde41ea87290b1e)))) (q (q (q (w 0x13241e983850706 0x267c2d88aba933f 0x1c9c53484c907a6 0x10fc3948417081e) (w 0x2b3438c87150e56 0x152c4198570933f 0x29dc39148338b1e 0x2b041e988330992)) (q (w 0x1c9c2e9841707da 0x1c5a534c729081e 0x10fc2e98a69148a 0x1cac38a840f0e4e) (w 0x267e5668719133e 0x12ea522c71f1529 0xe3e2138481071e 0x16b44754a6987da))) (q (q (w 0x16b43934a778e4e 0x2b4e2c785dc952b 0x163c45182cf1531 0x114c56ac6790e56) (w 0x85c2a44ad98e52 0x263a10bc5dd1146 0x14144be45498b62 0x1cac2c785bb0bba)) (q (w 0x1ca456c84bb075a 0x85a4becab30e4a 0xbca10bc6170c7a 0x292c4be4617846e) (w 0x29124beca770c7b 0x8dc2bb4a778542 0x2a5631e8a9495b3 0x181c24280410731))))) (q (q (q (q (w 0x10ac27c801d13f2 0xc24453863709ae 0xfa41f784bb075e 0x762af8327071e) (w 0x93c1a085ab0e42 0x1b6c388871d0a46 0x2a5438b863d0e4e 0x641cc4adb92fa)) (q (w 0x280c00cc3290856 0x12ec02283b1075e 0x156c1b084850a56 0x1c742a08adb0e46) (w 0x2a5438b838f0db6 0x1364390452b92fa 0xc441a08aa5003a 0x1c7438985230776))) (q (q (w 0x1c9c1c686db0e22 0x135200ec38f07ce 0x1141cc852d064e 0x18dc00c86070082) (w 0xec41d78309114e 0x156c1b084850976 0xfa4295801d0e46 0x2a5438b838f07de)) (q (w 0x18f436d87110e3a 0x136429b401992fa 0xe3e2d58720803b 0x134a00cca4b0031) (w 0xb6c00643af8c6e 0x43408283f489ab 0x163c48943f590aa 0x6600c87188a57)))) (q (q (q (w 0x6600c8a2f0e31 0x136400e837b1549 0x18f613482588a5b 0x244e16688558596) (w 0x25f610481550595 0x28be08280fb11b9 0xf4c566843f1065 0x6438d84170e52)) (q (w 0x292e4e384c89067 0x20ce42888330e4d 0x1c3455685b314a9 0x10fc237867912be) (w 0x1c9c2c787190996 0x6438d83d90e52 0x2882419c72b1066 0x16ac33c8721064e))) (q (q (w 0x1c5c265843f08de 0x16bc386840f07b2 0x2b0400c871b1066 0x14da419c72b143e) (w 0x233409b48518a9e 0x131a466c2f1026a 0x21a250fca4b08aa 0x20cc1c6899f08b6)) (q (w 0x236200cc0190e36 0x1c9c00c87250aaa 0x6641985ad0e56 0x20ce18885131445) (w 0x8e22bec4d30af9 0xd841ca499f83de 0x29562d287209443 0xaa454ac23705e9)))))) (q (q (q (q (q (w 0x6bc0d686510cf2 0x14dc1c3854e9583 0x2b6e1da84be959b 0x19e403f81b10ca1) (w 0x65c42f819907ea 0x14da56ec7170d7a 0x115c18e4adf8a96 0x11ac18e445788c2)) (q (w 0xaa417a446188e6 0x10341c0880a88d7 0x202e2a5857088e7 0xb1c16580c704b1) (w 0x2b8e2d3871695c3 0x621fcc27507f1 0x1c642e98a470b4a 0xc5c20b4a478e4e))) (q (q (w 0xfac1f84ae58626 0xfc64e3880a87d7 0x291a405c14b1305 0x232a00cc0190b46) (w 0x21c0cc48cb86ba 0x109c46584809307 0xc72523c43f1197 0xfd40cd4ae78a96)) (q (w 0x2b743288a2d010e 0xfd60d381b10d7a 0x279a516c3ed084d 0xfd256ec3a30696) (w 0x19e425e83f58832 0x1c6c00c871508ca 0x29245234465887e 0x174c232871707da)))) (q (q (q (w 0x1c9c38d80190e2a 0xcba232c719087e 0x183c318862d060e 0x120c00f8047016a) (w 0xc1e21484270902 0xd96453862f06c9 0x1c8c316c5d10ef1 0x18c64078aac8c5f)) (q (w 0x55c13582750591 0x8cc04685c7148a 0x82c46e8ad91162 0xc4c28b8051109e) (w 0x14fc1d183a71486 0x2a1c38f871313ce 0x169c38f869b0b4a 0x169400c87150c62))) (q (q (w 0x169c38b83ed0ba6 0xbd40f8803a84d7 0x3644c282a9026e 0x6c434e86bd0cf2) (w 0x194425f8ac10352 0xf441e183c9063a 0x1c4c13583ad0c62 0x1c7c2d280190e2a)) (q (w 0x1c8c2ac8aac84d7 0x1c642d2872104d6 0x9ae38d872708ca 0x10a4213801f065d) (w 0x11961f688ca803f 0xe9a183c3ed060d 0xda429f863180a2 0x232e2e48ad2909f))))) (q (q (q (q (w 0x1192523c36715bd 0x174c1834a498ba6 0x2a1e2c788a2860f 0x2b52556c5d30e31) (w 0x1ca438d84bd07ea 0x6438a872704d6 0x2ade5568ab687eb 0x10f4198839b131d)) (q (w 0x1c64517848107ce 0x15041b9853706d2 0x1c7438f85dd042e 0x163c2b285230e22) (w 0x6438a872b0e52 0x10fc2d8871f09ba 0x114c33c844f08a2 0x9ac39483f5156e))) (q (q (w 0x1c9c556871b0e4e 0x9e613c85bc842f 0x16c439082170c5d 0x159c2ee42178e4e) (w 0x1c621b9c58f0976 0x1c5425d83ad08ca 0x23ac38b87270032 0x2ab438d826b042e)) (q (w 0x18fc2cd42178e4e 0xdec4c5426b8612 0xfd654d87188613 0x2062228c369074d) (w 0xdf42b8456786ce 0x18be1b383a28b37 0x1de231fc3c312c1 0x27623bcc7230b96)))) (q (q (q (w 0xd7452b48198622 0x22ac1d449618e32 0x11d2455c3371102 0x6624ecc311062e) (w 0x295e1d58a2f80ae 0x24a254dc0f312b1 0x9a412a4aad86fa 0x2ade2cd8a2284ab)) (q (w 0x27ea556caad131d 0x20ac0c64ac18a2a 0x2b4e12982cc9057 0xf9c2c389610a6d) (w 0x1c843bc83bb049e 0x2a3a127c5ab0e56 0x1c6c10b85ad0b46 0x1a7416d8a9892c3))) (q (q (w 0x19440d881af0cf2 0x29cc52286bd010e 0x1af2539c3c9151a 0x15dc46e8a93105a) (w 0xe9c1a6833506d2 0xf244b08a730752 0xfd400c8715049e 0x1c6c10b85ab0e56)) (q (w 0x16ac390872b0ef2 0x150429b4217842e 0x17e42d5880e849f 0xea1fac72b0b9a) (w 0x163c2dd4779813e 0x1c6c312872a92c3 0x7b40df4217842e 0x2a3e1c1831c94e7))))))) (q (q (q (q (q (q (w 0xea2549c5a90e19 0xfb42144a99866a 0x29de53b867895ab 0x1af20cac14d0329) (w 0x119256fc7171572 0x1c5410b8ae502be 0x1734389871f0032 0x2ba41fa872695d3)) (q (w 0xd5c38b871915b2 0x10fc20b89910912 0x57c265817f0992 0x1c7c00c871515ca) (w 0x2ba610b872b0e26 0x1322575c0e515a9 0x85c5728aed82be 0x1c4c38f80190e2a))) (q (q (w 0x2bc6083819695df 0x5e2579c58f12bd 0x2a345228af585b6 0x19c0a681970176) (w 0x1c34579872707ea 0xfd62cf814d15e2 0x1cac38c8ae915be 0x281433c8729087e)) (q (w 0x27b41b489951322 0xd2c1d183a900d6 0x2bbc24c84170996 0x1c5410b8ae502be) (w 0x167e389871f0032 0x167c0d283f50d79 0x27b41d483a306d2 0x28141a587290cf2)))) (q (q (q (w 0x57c265843f132a 0x1c7c00c871515ca 0x2ba4328872b0e26 0x2bbc38c8499082e) (w 0x263c55d43f5842e 0x57c22e83370e52 0x6438a821715ca 0x167e21f87130e3e)) (q (w 0xe1c2cf84650e2d 0x10fc25083110e02 0x2b940af84cb0992 0x1c7c00c8715042e) (w 0x1c6424985c90e26 0x167e1fa869d0e56 0x2aee38c84930bc1 0x2b940af84a10991))) (q (q (w 0x1c4c38f80190e2a 0x1c9c207831107ea 0x27b200cc2170b3e 0x17fc39542178696) (w 0x1c3a2cfc71b07eb 0x299438b4adf85ae 0x17ec394843f08ba 0x11b4207872714aa)) (q (w 0x1c6426585fb0e52 0x64395859f0e2a 0x1c8c4fb8ae294ab 0x144439086dd154a) (w 0x1ca438987190ad2 0xf641e9840f0bf6 0x17f4392859f14aa 0x24221e9c0190e56))))) (q (q (q (q (w 0x119c1e984c70826 0x1c943948a55138e 0x1c4c39585fd0bf6 0xf4e00c859f0e3e) (w 0x167e18e83870ae1 0x62391c0df0501 0x142456e43f587ea 0x13241bd83871213)) (q (w 0x1c7c389899508ba 0x1c941e685fb0e52 0x1c6c1e980190bfa 0x1c941e684cb07ea) (w 0x6439583d30bfa 0x265200cc3f50e36 0xb7c54943d38782 0x27de16b83f58e1e))) (q (q (w 0xb6434e84951545 0x2956118865107ea 0x2912549c1af0d39 0x1cac2f582f514aa) (w 0x27de00c89f7087e 0x177a52ac4950bc1 0xbc2551c5f10bd6 0x27de458871b13ee)) (q (w 0x2a9638680ff0335 0x228e34e84951145 0x1c342d9881f0e41 0x17ac16c870f05be) (w 0x642f5858f1146 0xefc25d48a3859e 0x1a7411884950ca2 0x1c3c16b82d9148a)))) (q (q (q (w 0x1c9c2d7870d05be 0xbd400c85eb1146 0x1ca438d82f1087e 0xa6452248a38e4a) (w 0x64173870d15c7 0x4ac0c04ae983de 0x2bbe2f588f28257 0x1c3416f88b50e1d)) (q (w 0x1af4522829904ce 0x6417981ef15d2 0x642f585c095d3 0x29da57bc28d087e) (w 0x1a7424a84bd035a 0x17ac17981ef15d2 0x1c3253bc43f0032 0x1c3c52282df0536))) (q (q (w 0x2a1a574c26d05b2 0x21c0cd4af98bd6 0x2bdc283838e95f7 0x1a7424a8af90e4e) (w 0x6453b82cf15d2 0x1c944fb87291146 0x15121c7c71b0e56 0x19e22cac5970b2a)) (q (w 0x267438648a3954a 0x2b7a4cec2e7034e 0x7cc3868a4505be 0xbc417a85c70b52) (w 0x21c0d688a293ef 0x1c3c468869d05be 0x8c452282d705b6 0xed41df87150ca2)))))) (q (q (q (q (q (w 0xbd42f584bd0976 0x12fa451c01905e2 0x8c40d18651077e 0xb5c16c8a450d3a) (w 0xbd42f586bd11a2 0x29de00c82f10c4a 0xfd425f82d91525 0x29141188651077e)) (q (w 0xbd42f589f704ea 0x151a1fac01905e2 0x4d40cd81f1013e 0x114c33c810113ef) (w 0x29dc1fa872911d6 0x1c9417a86251146 0x228e2f584bc87eb 0x1cac38d838f07e9))) (q (q (w 0x17ac4ce84bc87eb 0x2ac434e499d8032 0x19e438681ad05be 0x66452282a10532) (w 0xefc38a8651010e 0x1af425e84bb076a 0x17ac17981ef133a 0xa94522499d8032)) (q (w 0x1a7425e81ad0cf2 0x17ac4ce826d15d2 0x189639286250032 0x10f4097840b01b9) (w 0x56446e802d0042 0x217c456819b02a2 0xb9c38786bd0202 0xa8414e870d05be)))) (q (q (q (w 0x23ac22984470cf2 0x6431288b10e52 0xe3c38d872b07ea 0xfd62e68736871f) (w 0x882312c14d1129 0x155c386485f83f6 0x267622986fc91d7 0x1cda26cc4d90a7d)) (q (w 0x14342a24a77891e 0x53c312450b8a16 0x112425284c08a1b 0x2a4e10482cc8c4b) (w 0x42433d84490e69 0x172c4a64aa581ee 0x50c0a3860e929b 0x5140a4860c9563))) (q (q (w 0x126424b831c8293 0x44006889495bf 0x158c3864ae98e7a 0x1d042ae870c95ef) (w 0x23ae475874295fb 0x15dc539c02b14e5 0x137c2a885030e86 0x1c3257fc7310e82)) (q (w 0x140c580c73f0ac2 0x15dc2b88a730a5e 0x27b447587330746 0xd4457b8733104a) (w 0xc4418983570696 0x2bfa412c73d0e62 0x1d042ac873f0b56 0x1d042ad87330752))))) (q (q (q (q (w 0x16c44ec89ec95ff 0x156439f8aff0a22 0x156c39985510e86 0x25d446449d98e82) (w 0x156c39988250e7a 0x29824ecc9d90e82 0x1c5744aff8922 0x2c0e2e1857095d3)) (q (w 0x123c53484650e65 0x265422b87390e6a 0x1cc43a48b030a96 0x17b42f3843f0e7a) (w 0x115e3a289d90be6 0x163c2f685e71479 0x1194264873888cb 0x152c18e8749081a))) (q (q (w 0x209439e87310a82 0x2582232c74513b2 0x14143a285e7087e 0x115c3a384650ae2) (w 0x2c0222bc7370e92 0x23ac22b84658b56 0x123c183873488af 0x1b7c39787490b62)) (q (w 0x16ac3a285230be6 0x10fc38685610e7e 0x115c39b83cd0e72 0x2bf44758af70e66) (w 0x115e20381e0860f 0xc1c18f843f1459 0x1d1439b87350be6 0xc1e23283070866)))) (q (q (q (w 0x2652232c5a50e7d 0x662412c46707e2 0xde41b6496182a2 0x28f612682c693b3) (w 0x2252534c4930e91 0xdaa57bc15902ae 0x2bf629f853906fa 0x11de23b831308f5)) (q (w 0x132223dc73d15d1 0xa9417a4ae9879e 0xbc2583c231160b 0x2c2e16d8b098542) (w 0xe9c1d4837b132d 0x2c3616d82f0932f 0x147a587c2db08f5 0x13fc1a689e70b4e))) (q (q (w 0x7e41ad8a0e9623 0x10ec08a435b8162 0xb5c23d4a0f8062 0xb2c06382c69627) (w 0x194c0438732962b 0x5ea58bc3bf076a 0xd842424b1980ce 0x30450a88949637)) (q (w 0x4f4257818a963b 0x157c51284c8963f 0x7ec4ad4a25864e 0x2c860d7869692b7) (w 0x70a591c1d50445 0x21e2592c0c30052 0x30c0e14b27821a 0x27664ec83a88387)))))))) (q (q (q (q (q (q (q (w 0x2442109c2131281 0x22452b4b298b1e 0x2cae105853e94af 0x2cb634181090ced) (w 0x1952597c9010f81 0xe041f24b31845e 0xbf427089409667 0x13de0ed84f6966b)) (q (w 0xad259bc0730445 0x41c4314b398406 0x2c08a4b3b8216 0x90c2114b3d8006) (w 0x2d060ed87ca967f 0xea219ac33512e5 0x125c0af4973869a 0x21ba5a2c4cb1687))) (q (q (w 0x132a5a3c0f701fa 0x108409880d902be 0x13225a4cb470ede 0x11a4502815f0932) (w 0x2d263b784211692 0xea401880c1136d 0x21ac4e9819b0332 0x254e07489529697)) (q (w 0x23da4c6c44d1319 0x25d44cb4b4d8116 0x21c1e78ae90996 0x153a5a8c421169f) (w 0x82c29c8b2b06ce 0x1a6c48187c296a7 0x80c3de8b53099e 0x25e63e2824312f2)))) (q (q (q (w 0x16ac3e1898d13c1 0x27ac4bc87c10b46 0x22c44180110466 0x223c40e886b00d6) (w 0x277411384ab13a6 0x1f042d589e092f3 0xa5c2678b3f134a 0xf4c1b687c316a6)) (q (w 0x283c26389eb0756 0x3040b883cd0782 0x25e40cd81991696 0x2c344f289dd0f8a) (w 0x21ac2108b4905b2 0xbd43b789d3111e 0x5c6255888d05e2 0x4b409881cd1111))) (q (q (w 0x26dc45980bd05ba 0x2d445a38985032e 0x21ac44789d30ede 0x24244e8497985e2) (w 0x25d4250837b070e 0x8e41e684cb0992 0x2d4421082dd039a 0x2426435888f13a6)) (q (w 0x223c0038011136d 0x24263b78908931b 0x27842d588f30f81 0xa5c5a3c92f167f) (w 0x2b725a4c4ab0bd2 0xf4c4ca84c906f6 0x10fc5a487c30b4a 0x223c4e9876f0842))))) (q (q (q (q (w 0x11345a44b4b8956 0x57c20985c70f86 0x27ac5a584cb098e 0x26343e281f30466) (w 0x25e44f2890905ae 0x223417882f502e2 0x223c4e9876f0842 0x2c8c14541718956)) (q (w 0x220c5788107018e 0x17cc2fb806b0116 0x20764e9881d10d6 0x21ac0858107136d) (w 0x66c4a1881c9107 0x12ac43581711106 0xa6c14c898c82e3 0x163c3e2481d82e2))) (q (q (w 0x2d1c4f549098f82 0x10fc2e283cd0f86 0x10842f484c70992 0x1f024a1c9d3051a) (w 0x24bc4f085ab0a56 0x2c424bcc5ef0bd2 0x7dc18e88c906f6 0x25e44f58a0706ae)) (q (w 0x1714239840d0f86 0x1dbc1468421087e 0x250c244888f13a6 0xbca4bcc7bd0f8a) (w 0x150c2f182cf133e 0x25e426583cd13d6 0x1ef43e289430912 0x2d4421085ef0bd2)))) (q (q (q (w 0x21ac44789d30ede 0x26ac20f892e9287 0x177220fc1db0a0e 0x163c11f85bd0a16) (w 0x27842d587c10846 0x1edc2f785e9083e 0x8fe255876d0de2 0xe740ed896f0335)) (q (w 0x1a6c2d28acd13c2 0x27ac1ff823f0f86 0x10842fb83cd02be 0x21ac44789d30ede) (w 0x8fe24484ab0f8a 0x108e25585e9168d 0x2782285c5e911e5 0x142c3e085ab1076))) (q (q (w 0x10fc25585f30bee 0x15d44738ae68a17 0x108c4f5850b044e 0x17144cb87c300d6) (w 0x8fc2658975087e 0x274c3b7828d0842 0x8fe25587c5111e 0x1f0c4f5841f167d)) (q (w 0x132421f85c5079a 0x17a43e2823f098e 0x274c446828d0842 0x12ac40e89430956) (w 0xf4c264417182e2 0x231a11fc421098e 0x10841d383ab078e 0x108e0018369083f)))))) (q (q (q (q (q (w 0x96a285c34d118d 0x16cc20f476d84d2 0x66c0cc8b3d00ae 0x5c4044811b0006) (w 0x2cba20fc86b13a6 0x1b9c3de84230b56 0x22cc44689dd05aa 0x66c0cc80ff0272)) (q (w 0x1f1400185ef0bee 0x1a144e9886b0112 0x107e0b884ab083e 0x1aa4211c14f0331) (w 0x21ac0b88089083e 0x5c64f184ab13a6 0x17602e805f1281 0x17e09f80cf02cd))) (q (q (w 0x14fa09fc5170ae1 0x294220fc53906fa 0x1f4325481d8bfa 0x1bc32c48f380e6) (w 0x1afa479c8f30d8a 0x6324a0c2e905ca 0x2d0439c494380fa 0x25e6079842892df)) (q (w 0x14e24c6c151032d 0x188a4cbc41f0a9e 0x267e3ef800d000e 0x1d64006800710f5) (w 0x34003886e9357 0x27861728a9e93bb 0x2a7e2fb85f10909 0x2b9e58982e51489)))) (q (q (q (w 0x2c4617382e30e59 0x1b824a0c94114a5 0xa8414e8a4505ca 0x56416546e1854a) (w 0x2c8e1f6858094a7 0x1682597c40907f5 0x2cfe3668007001a 0x2cfa5a0c9890d9d)) (q (w 0x253259fc6cd0022 0xe0c4944b478bd6 0x2be25a4c5730aee 0x9b41634b4b8926) (w 0x2d5620481e096a7 0x1e625a9c26716a5 0x1ae25abc3b7077e 0x21e25acc48f0922))) (q (q (w 0x2d6e3aa815902ae 0x2d7634e81ad0cf1 0x1a7457fc5f115fd 0x17c42414b5f8e32) (w 0x114c3424b618bee 0x271c2bb4b638f86 0x26ac16f847a96cb 0x11ec16f87589357)) (q (w 0x114c41a47598022 0x2d9e170870c906b 0x25ea5b4c2df0b6a 0xe140c04b6b829a) (w 0x1cb25b6c4990992 0x27862da8b6913c2 0x1a4bdc15712f5 0x9625b4c2a3054e))))) (q (q (q (q (w 0x2dbe49982cd0b5a 0x22c25b8c48f14c1 0xa8c14f847b05ca 0xb9439b4b73854e) (w 0xb9444a4b758e32 0xb9439c48dd91ba 0x12545184b778e36 0x1aa424a87c496f3)) (q (w 0x25fc3cd4b5996b2 0x19bc2c7866a92ff 0x2df62c787c096f7 0x16fa5bfc45315dd) (w 0x16d446e4b81887e 0x66402882ca9707 0x7bc4984b8582b2 0x1b845a9893185e6))) (q (q (w 0x1a7a5c3c9e10b4e 0x2ddc5af82e515fe 0xf9c2178b2f098e 0x16d45ba85ad0272) (w 0x1d245778948885f 0x1c9a577c28d0e8e 0x19e439587291652 0x2bbe3708aef05ca)) (q (w 0x116c4c8851f07e1 0x10fc5778b7708aa 0x16c40e8842f087a 0x1b8449885b50b5a) (w 0x83417981ef0832 0x2e1c17981ef0472 0x24001897b0b4e 0x5440cd802d0106)))) (q (q (q (w 0x10be4f0810d032e 0x24c61c7845b081d 0x1d1c3a48b4b1291 0x2d2c3934aef8d3e) (w 0x2bfe34e872b0e52 0x16b45ba8aef05ca 0x54421782cf0b6a 0x169c20c810d032e)) (q (w 0x964166442f93c2 0x131c4e784a095df 0x6640288b6e970f 0x2e0c0ac8197021e) (w 0x10be4f0897b085e 0x1d1c3a48b4b0e89 0x278657f82e50d3e 0x2bce22685eb15e5))) (q (q (w 0x2ddc5a5cb5d0979 0x17ac1dd8313170e 0x113434e84930bee 0x1ca43868af30e4e) (w 0x2bce5ba86790e56 0x7845af8ae516ed 0x17ac38b8af307ce 0x1c9c172874495e7)) (q (w 0xf9c1f6858b16bb 0x1d0c172872496bf 0x1cd4172871696df 0x2bcc51284769713) (w 0xc4c1a084a113f2 0xeec39087150622 0x14d4393801d0756 0xfb41f483ef0a62))))))) (q (q (q (q (q (q (w 0x2e242fb83e716be 0xfa636d871d16ea 0x2d84512c4930e55 0xfa65ba869d07d2) (w 0xeac39f8a3b0e65 0x14c429a8745003a 0x29a45b08b5f07da 0x19ec34f8747089a)) (q (w 0x17dc10683e905ca 0x4e459e80df1712 0x5c5ba819102a2 0xfa606081150062) (w 0xb1a51dc3ed16c1 0x9c4151893307d2 0x9c621786e104ce 0x54434e849316c1))) (q (q (w 0xb221f4c72b0272 0x2912579c199164a 0x2c9613882f303de 0xc9c1dc8073072d) (w 0x11ea5afc5f70bea 0x2c9417282f303de 0x17dc451427184e2 0x17d41d983969147)) (q (w 0x280c21343b38bee 0xecc54f836306be 0x2da43a38a69089a 0x1b8433d85f7064e) (w 0x5c39d86df0e7a 0xfb453484828767 0xecc39f85ab0e8a 0x10bc5c485f70be2)))) (q (q (q (w 0x54434f8af70272 0x1ccc32989410e6e 0x66c4b1806b0106 0xece4a08af704e2) (w 0x2d841f7805d02d1 0x1cec36f872f0356 0xe140344a69802e 0x194c04180a7015e)) (q (w 0x11342df859714d2 0x7940fa84930e8e 0xbac589874916d2 0x1a7c39b83b3059e) (w 0x4e40ac8af702a2 0x10bc5c4828d0bd6 0x1cf4370867b1282 0xc9619285948767))) (q (q (w 0x1cfc4fd884b0e85 0x2a442c585ab0a62 0x27842df858d15a6 0x70c167828d0bd6) (w 0x7dc16c8b3d0e62 0xa408a80c51626 0x2dcc3a3844d0332 0x19ec1d9819704e2)) (q (w 0x25042178b890dc2 0x11245a543b396ea 0x1b8433c85f70bd6 0xb940a8842f1712) (w 0x275a2cac9410766 0x103c425c3110942 0xb942f58ae502a2 0x1c9a4f0c9410766))))) (q (q (q (q (w 0x10bc5c489e11476 0xecc5ba82e50272 0x28944a0859516ee 0x25040a88b750d3a) (w 0xe3a2cac3b305ca 0xc4c4fd84a113ae 0x162c1dd85310622 0x16fc569858d1522)) (q (w 0x31422681f715fe 0x4540e18729148a 0xb3c45882d905ae 0x66459e82710052) (w 0xa342fb85eb032e 0x1c4c4a0842f1712 0x1b841d982e50cf2 0xecc17287190b2a))) (q (q (w 0xece5c28af284e3 0x10ac2f183250bc1 0xc962fb85f10bd6 0x168c39f8747089a) (w 0x1cec36f872f0b56 0x14dc1c18818885f 0x1d1a2cac6dd10a2 0x1d142ca85a5150e)) (q (w 0x8cc2498743085e 0x2c4c34f867b03ca 0x10be45482cf0bd6 0x132456e85011599) (w 0x2b940af8b870746 0x1c7c5228233071e 0x17dc2f5842f05ca 0x25ec5c4801316ea)))) (q (q (q (w 0xb5c4a080f701be 0x2b9a217c27105ea 0x10bc047459585ae 0x70c4a088b50462) (w 0xbd42ca88dd0026 0x70c13883b31522 0x65c4a088dd0026 0xca454e442f9282)) (q (w 0x27860cc89409163 0x2dd42498aa51145 0x250407b867b0356 0xdec20684a09147) (w 0x194a4d6c9ad0996 0xe3c172869f1146 0x23c1ce89ad16ee 0x17dc45482330462))) (q (q (w 0x23744a089e1085e 0x9c417a859505b2 0x25040cb827105e2 0x228e0cb8940885f) (w 0x250445180290331 0x183c2cc86269147 0x184195832300ba 0x25402f85e1072e)) (q (w 0x17ac430867b0356 0x1cbc2fb85f50be2 0x1a7c249873b0dbe 0x2dd42d5873f0772) (w 0x2dbc4a0819900d6 0x9642d5873f16be 0x1c343298733059a 0xb64167803f0016)))))) (q (w 0x2240288b6f03ca 0x165411982310332 0xbd411382d71152 0x2504451842f04e2) (w 0xbf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(12,6308741166),(14,1094504467595583690),(15,807167736690852362737047683144),(45,557139818393957665187208216715),(46,16616688715103144019930474951534026758),(47,6973711533058422202422),(84,515043508500448168123758108806),(109,66498742214450520209424524),(149,66498926812511039862808716),(159,1121528814205796553),(164,122407096840658888262115334),(174,102265185861787),(175,8412728724089973891266),(182,121508115734677),(184,14362075223),(191,123708816728209),(201,716157013214765195),(202,716158662482223246),(218,80273610948643),(223,100066833784966),(224,873792345753075846),(225,873796744135131270),(226,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873797843311214726),(233,13087703208),(240,117661972979858),(241,126455112851590),(255,2170465435547780508135207559380998),(258,1049409090042626104),(259,10994736881380184383498),(261,12483649674),(262,15704875146),(263,128655344099466),(265,16616688737389691836617105506075492358),(267,8634053621978312048841),(287,9187505490382569357407),(291,11289920815357093109778),(292,102816619602090),(295,129207784521837),(298,851282596369686674),(299,1089973376620331187),(300,1089971177462849682),(301,1089973376486105234),(309,2434178864865468816033824912195636),(312,102816753827903),(316,38690090862208706373115943),(387,119309226336310),(388,8412710712439840768194),(402,93547158655442418387722525702832373925325605968298006),(407,12027736546106405347334),(410,1085481323139809415),(414,1035941177416278150),(415,4722929486155488100432),(429,8597119583838369095820),(434,2150183031385254387290908018622474),(437,113263389532298),(438,128656552321162),(441,174245343525708220499559552772610842132568),(455,131956428488750),(457,32342566127358913182040143),(471,222108463186019),(473,7158183480144260448407),(477,1094503916161794094),(485,8412670175645416308881),(489,75264044999737504878420162),(500,56523148829707329079861294),(501,2332724719933924086383570313297926),(504,596758131887771846590951170242),(505,12470404365078758055954),(506,100063947743286),(507,133055269994707),(508,134706416484541),(509,133055135768722),(510,133055269986450),(519,133605763907630),(523,1013422079767216174),(527,129207784546474),(528,1835103),(529,87421711663243),(535,6899902023371211194431),(552,1058460275534053515),(555,119311374639250),(556,8412692696941886718105),(560,9187505488733100589209),(562,136901412306998),(565,16711549081),(569,1026942225639678146),(571,1117015867454570648),(573,100067639099446),(590,15034196124),(591,38689795628729638756548625),(617,194620672491619),(618,1026924630164873355),(619,194621209395299),(620,1094503917571096746),(621,466993),(622,15302680791),(623,133056612294850),(631,136355885326525),(633,34760676079559146520371279),(635,4058752127206894788655),(644,1121528814205984976),(645,1049465171377447046),(646,6715331001493094449206),(647,13282196226605859799080),(653,1117024664621465768),(654,1080992019110232232),(655,1117020816129196200),(656,1117024664621220008),(658,21270183535851543102898591488895836242),(661,316950433490470860305430569052),(662,73450951463264434129584322),(674,20771479616325677961960456857401491490),(675,131953744740496),(676,74962293209725407650775240),(678,130307833233629),(679,16108069068),(691,1058459725644046478),(702,106994436563929452900040786),(706,4612235519711716819006),(708,4722848419712927916094),(714,851283146125410367),(717,1085495067505434827),(719,596757225045801650684908077250),(720,711649014735487006),(771,14351864145614343323654),(772,8486466158039661658246),(773,14315123789751604543522),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3318049),(778,3187015),(779,16174776465),(780,87421510426771),(782,11326598117525976858630),(783,1035908187906162790),(784,2028448957264014187361744988487686),(785,1089951383434608754),(786,4722803379867624931353),(788,1080944184179867760),(790,4722884455657577889854),(791,1058460275534569670),(792,936862535503929483),(794,702641815480746012),(798,1089975025887764626),(799,8892357580805304344770),(800,1116972981198831736),(801,1053922586415644778),(802,391843406298734618),(807,15705358563),(827,684627416971264024),(845,16711975139),(861,15302680759),(878,16242229475),(880,12416393279),(882,102266662355002),(883,4612167936026263920666),(884,414381198463688735),(885,927821796849270862),(887,977380085656101010),(889,8744333220418295857212),(891,129207784038539),(893,64080595611984007657504902),(894,563003285842886688),(895,396364600662482975),(896,1013426478284120262),(898,4243165518152532975642),(899,15101239507),(901,12080971900),(913,680077632351952946),(940,6863008549519456624703),(950,1089975026156200082),(956,7379494858986439647366),(1027,1008885488952279089),(1028,126457662546031),(1029,4612122917623988445215),(1030,113813011112078),(1031,16108011631),(1032,4058747620858488348719),(1033,9150621011627119288416),(1034,9150621011629736509529),(1035,28413114347620815381717014),(1036,71032878368518053767520450),(1037,8264979067335235330075),(1038,4612194985664729038907),(1039,4722911482203815600216),(1040,1035930175721955355),(1041,4722915984153504366654),(1042,616566986015765833424005963970),(1043,33249260347934903160397866),(1044,6309281903255759478822),(1045,4219253733148815375362849581031446),(1046,10671513742),(1047,846779546229530771),(1048,87421443227783),(1049,1085496168560591049),(1050,4464621025928226742289),(1051,15704998011),(1052,131956831281259),(1053,33249260347934903160397838),(1054,56524071171448703609356424),(1055,28413114347620815381717006),(1056,3800308533151081578543),(1057,33249407921889691860066318),(1058,38690090776634818042658848),(1059,7637848342013284106256),(1060,8965991420966902775942),(1061,123709286850716),(1062,4612231016111619637304),(1063,1058470171206344843),(1064,1080993118353457354),(1065,1085497268139466959),(1066,73146911988722182323912850),(1067,123709018415257),(1068,132506252411087),(1069,118208171548814),(1070,118208171557017),(1071,6309281903255759478798),(1072,716157013415608374),(1073,963850593868234838),(1074,8302003194510626160776),(1075,16174743721),(1076,132506252411081),(1077,14362591327),(1078,12483256378),(1079,80273610948698),(1080,707150362641645626),(1081,4243030392569445408806),(1082,14362312799),(1083,80273610948732),(1084,1008886590141939808),(1085,837749804301860922),(1086,102266930888860),(1087,4501528034770401583191),(1088,1040449725382910154),(1089,963870935705796703),(1090,67705712620638843091812430),(1091,102816283861146),(1092,977373487780929670),(1093,16710811702),(1094,117659958763574),(1095,15369683039),(1096,129207784136843),(1097,554644290429744830295080435771),(1098,819735405792378934),(1099,824246153252077704),(1100,9150593984536427307062),(1101,4169243410226689130510),(1102,113810125045899),(1103,113812004135051),(1104,12416393340),(1105,100065893998655),(1106,117659825143894),(1107,14315123807345938333762),(1108,12214829119),(1109,8634116676221453066444),(1110,102815008759955),(1111,8053899350),(1112,2028466291749516073565333873770506),(1113,842260551895662682),(1114,102816283877533),(1115,1094504467595583658),(1116,4722803382616874156064),(1117,86870076629022),(1118,36876480672772091640733722),(1119,136354475286653),(1120,123157383282784),(1121,121508719665298),(1122,7674777888648294695046),(1123,1035945575462789254),(1124,68917073707744516361486534),(1125,4722929499351238410332),(1126,995414277253963912),(1127,1013410532143865992),(1128,12483543103),(1129,954867036932235413),(1130,1035941174596984862),(1131,1035891143059628115),(1132,4722929496052367867966),(1133,136350046027871),(1134,819735405792378943),(1135,8929278060856559296542),(1136,1008892084880662555),(1137,74962293209726508034556072),(1138,131957099716711),(1139,132505715417264),(1140,16108044399),(1141,131953610055734),(1142,128657893744736),(1143,123155772080221),(1144,16108069073),(1145,927828394320977935),(1146,3210012722792375828505),(1147,1040445877024571527),(1148,4746613722466715639444347703123994),(1149,222109000089699),(1150,4722911482202070384665),(1151,1116979576859156510),(1152,36876480528639309231087642),(1153,4612231017210795778098),(1154,4280162597888548659250),(1155,1085496165473321129),(1156,133049028091994),(1157,837755303000883335),(1158,118761685803158),(1159,1035927975893524519),(1160,544999333096251417),(1161,8929066404872709161106),(1162,4501528034770401321015),(1163,4280162592940209168439),(1164,968387732895285383),(1165,4722911482203211227161),(1166,38690238463185095320100893),(1167,102815008735379),(1168,103916332589212),(1169,11476918411),(1170,3357699264821437128733),(1171,113812742193233),(1172,15906717900),(1173,14429339750),(1174,7651246166),(1175,4464621029226829250616),(1176,8966198603044851793966),(1177,102816753819802),(1178,4243030392569378160662),(1179,34760417622455389121798166),(1180,33249407921889691792883726),(1181,990894733030301844),(1182,12416393270),(1183,16616688732438838669006218255830958086),(1184,12215107647),(1185,28412671625756449282711574),(1186,8053997654),(1187,932351786970505366),(1188,7651115062),(1189,38690238436167345779466269),(1190,4722929494952654897212),(1191,936862532081139847),(1192,36876480528639309231087658),(1193,4464503913093844484121),(1194,837770697841705116),(1195,1116994970223206443),(1196,409860003831472150),(1197,51685748248116102602825742),(1198,3800308533151081553942),(1199,4722911482202137485337),(1200,102815008792718),(1201,113810125013127),(1202,33249260347934903093248014),(1203,3800457151388492054542),(1204,252231819058208793),(1205,68916704763853643288092819),(1206,4243030392569445408790),(1207,8486511180284925698087),(1208,761188061149233288),(1209,1049453076279795854),(1210,15101239504),(1211,1085497268072218825),(1212,3468384250458863493151),(1213,118210050646163),(1214,1058449279075721355),(1215,1089984367642452046),(1216,1085491220020134095),(1217,113810125045905),(1218,113810125037703),(1219,4722911475605000618009),(1220,4722911482203815600184),(1221,8412710712439907877058),(1222,102815008792726),(1223,74962293209726508034818248),(1224,8412728726839155589314),(1225,36573806500493921026777110),(1226,9187505493132019597506),(1227,131957167767722),(1228,4612235524110098907218),(1229,8412728725739174199490),(1230,4612231007314720849945),(1231,1089970077145645170),(1232,4722929499351238377528),(1233,33248374904215516744073233),(1234,36574175471427834958241839),(1235,4501528034769327579191),(1236,833200019615399958),(1237,6863008549519456616511),(1239,8301976199302751781008),(1240,3948031106177258872846),(1241,1013423728699367519),(1242,1085491219147604166),(1243,963850593868234847),(1244,15369617503),(1245,1482928),(1246,16107610256),(1247,136353267253343),(1248,995412079573180603),(1249,927821796849270879),(1250,1116996073896181912),(1251,8892357587952331268290),(1252,87421510361227),(1253,113261912252470),(1254,113259898986520),(1255,15101264077),(1256,1117016417008984216),(1257,14362984543),(1258,34156212967058508257304590),(1259,15101296841),(1260,8634008583232654786698),(1261,3800308532600990195734),(1262,1026919682362458202),(1263,963856087936098331),(1265,14362075182),(1266,117657945497624),(1267,69521130771167260737863874),(1268,37783101309055213106593821),(1269,131955757547615),(1270,1053956675907190982),(1271,131949650640955),(1272,27506272408942410350174233),(1273,123709823754385),(1274,563010433071145022),(1275,72543518999077241895461014),(1276,2028466290842674116885172300431366),(1277,132506990739625),(1278,1121528813870252208),(1279,3468397745861227175958),(1280,614091105900292577526392914120),(1281,2028466291749516060052333485178886),(1282,8412728726838417309849),(1283,8892384613399460028624),(1284,2914864804417272758289),(1285,3468253615829677219862),(1286,5756068777307792465944),(1287,896316391606640786),(1288,4169401061505165950993),(1289,7674777888648898789520),(1290,114363102093451),(1291,4722915973706533027887),(1292,900821639964467334),(1293,8855473053671812218942),(1294,936862535235395729),(1295,8892357587952868188354),(1296,33249408066022474269712398),(1297,1085496168627699916),(1299,265742617940377622),(1300,8412589094907325776018),(1301,15101198429),(1302,4243174525351855054918),(1303,111611101692043),(1304,38690090776634818377809945),(1305,13825204270),(1306,12349415569),(1307,126455716831366),(1308,4766935778193287541307972288839874),(1310,1094478076094881962),(1311,38690238350587407785787421),(1312,252231819058208790),(1313,114363102478471),(1314,12080971822),(1315,1085496717980852429),(1316,515045622497057777319638925399),(1317,8892357587952868163778),(1318,436897548205604886),(1319,12550865053),(1320,4722929493302514794555),(1321,846779545692659851),(1322,38690238463189493702164509),(1323,113812742332555),(1324,55919313100224310939861132),(1325,36875705900513246224801823),(1326,7711315536895518933024),(1327,1540153),(1328,4501442453732627988506),(1329,4722929493302515032126),(1330,34760417766588171598618703),(1331,990879339733221515),(1333,1085489020191482032),(1334,7896026202252887867535),(1335,15704875163),(1336,1053945129088532618),(1337,100067437764751),(1338,36875595084923771172569119),(1339,819723858168487990),(1340,544999334170386520),(1341,36875705900513246224801821),(1342,15704875151),(1343,4722911482202070376473),(1344,37783433278372801751171101),(1345,38690238350587407987507232),(1346,16174776489),(1347,4722929499351238279228),(1348,15637807273),(1349,62871669684262096637902986),(1350,16174940329),(1351,8744783628215627874498),(1353,1058448728715903115),(1354,16174743697),(1355,3468402267055859392541),(1356,936862535436583047),(1357,3357699267022003896351),(1359,414381198463721498),(1360,28412966773666026682048526),(1361,563013732343996476),(1363,132506252443855),(1364,69521130771167260804972683),(1365,579425459516329135913662243016),(1366,614091105900292577526392905928),(1367,4464535452036943306777),(1368,123615100291544634567647238),(1369,4722915984152900263998),(1370,12617908281),(1371,1085496168627699915),(1372,28412966773653382231171086),(1373,38690238463189491219021853),(1374,87421241925767),(1375,4612231017211802476632),(1376,132506990731433),(1377,4722884457306241089595),(1378,38690238463189494776291388),(1379,1908905),(1380,698105774689484831),(1381,37783433291899545095233565),(1382,1080993118353596618),(1383,12617965721),(1384,102816619405465),(1385,1094477525197996179),(1386,4243174525351855054870),(1387,8855450565912728641680),(1388,132506722107537),(1389,38689795628729639025369120),(1390,69521241478653850850771138),(1391,8412728729037172129949),(1392,8929070911221921120426),(1393,101717107867694),(1394,123709353361454),(1396,123709823770769),(1397,34760085711682396609568793),(1398,8412728728488221728962),(1399,73146911988722732079726738),(1400,100615985512595),(1402,815237854552817804),(1403,6899902026121131114550),(1404,4612231017210392862780),(1405,113810125013137),(1406,1058470171071824010),(1408,126456051916854),(1409,1121528814205870288),(1410,11812544665),(1411,11342651537),(1412,12617949337),(1413,12147990681),(1414,12349513885),(1415,851280396406726710),(1416,102266795712543),(1417,851283146125410358),(1418,103366643761299),(1419,55011991501157942717718582),(1420,66498447057536491931697290),(1421,36876185524866912287842330),(1422,62871780391747587306209334),(1423,3357586662186302021646),(1424,5829873742162616893457),(1425,4501528034769931788338),(1427,67707778714526292569571424),(1428,4612231017210728341529),(1429,1058470170803519626),(1430,48060409819999336426815512),(1431,133055739748498),(1432,6862837375892594237487),(1433,8855446083207178027152),(1434,245127845437653925773738852358),(1435,33248374904215516744040465),(1436,36876185380734129878220847),(1437,7896030709700805869654),(1438,963870386017198219),(1439,98967322083358),(1440,569500175364061186509813252126),(1441,68917073748277462763585693),(1442,68917073748281311054282909),(1443,4612194984015327387708),(1444,132506856521904),(1446,1040445877024710791),(1447,8412728721340187795601),(1448,8412647649397720621151),(1449,102816753819818),(1450,121510397894802),(1451,1080977166776803345),(1452,10469777501),(1453,8264857502583775559738),(1454,133053121708095),(1456,414381199000592410),(1457,1116976276981891161),(1458,72846340947976033335263408),(1459,100059786469430),(1460,136904499994759),(1461,118208171581587),(1462,1013422628717961364),(1463,131953610063935),(1464,4612235510914348630042),(1466,12214550591),(1467,123157516910655),(1468,316950433453469274216646025241),(1469,1089950282781990928),(1470,1089939837421527130),(1471,37783396492990287110930457),(1472,977351496004698168),(1473,968354193495605311),(1474,103366643671179),(1475,123709555376284),(1476,117659958689855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c498846f0229 0x2b945c382cd04b2 0x14402f82e5071e 0x17ac17a82330332) (w 0x2c13889410bee 0xb5c16c88a3085e 0x65c13882f10b2a 0x280c4a4405f9282)) (q (w 0xd8c39d86df07d6 0x17c4241873306be 0x1cfa04aca9f0bee 0xc841918b890b62) (w 0x124c1dc8095072e 0x17d434f86530e66 0x66c0358b6f0bee 0xcc04b40959282))) (q (q (w 0x24c45c440338772 0x17dc1f58a030e4e 0xd7c1b186db0e3a 0x19e40d580330906) (w 0x3745c38a9f025a 0x194438a849315ca 0x254172869d071e 0x17ac0cd896300d6)) (q (w 0x2dd44a085f70be2 0xbd44548227002e 0x1cc329403396de 0x103c1f68726812b) (w 0x2dd42fb838f07d2 0x212a04bc94100be 0x17ac1c7809715ca 0x250402f81510bee)))) (q (q (q (w 0x1d1c192873e812f 0xfb43a285a30b56 0x1b7c3978b6f16c2 0xb9434f84930e76) (w 0x37c0868b89012e 0x4e416781e50066 0x55c46e81f10462 0x5442ca823302b2)) (q (w 0xb5c13882f51152 0xc8e4a0805f16ea 0x2e1c26384130b8d 0x11242268b770e8e) (w 0x25c1728323087e 0x7cc019810d1712 0x7c4118813905ae 0x5440ac815711ba))) (q (q (w 0xbd4119805f1282 0xb9433d859504e2 0x43407e8b89012e 0x7c411982310066) (w 0x54409c827105ea 0x25040ac815711ba 0xce2ca805f05ae 0xdc09a86ef0259)) (q (w 0xcc178405f81fa 0xb5c178403384e2 0xd8c1af8a02812f 0xc8e04b8b3e84e3) (w 0xbb2192c1f10259 0xefc541432b85b2 0x5f41c4806686bf 0x2d4c17843e982f2))))) (q (q (q (q (w 0x103e0748a4c87d7 0x10be18883130941 0x275a2cacb5911dd 0xa9c17a4599885e) (w 0x19462a18aa28c4f 0x1b6e2fb85eb16f1 0x1bbe2c585ad16a9 0xf561ea83db0639)) (q (w 0x1c7636c85cd0d91 0xc4c18589c71065 0x212e2568a209067 0x82a451c5db14f5) (w 0x14e429b88a980b2 0x23be1f688a291bb 0xc72498c2330c4d 0x12242f043dd87ba))) (q (q (w 0x278624786c8935b 0x280e36085cf0db1 0x22fc3ea86031009 0x28963708130917f) (w 0x28ee3b1844d0cf9 0x16d4394844d0e2d 0x29a638686790b52 0x29ee33d85b50d05)) (q (w 0x29a616f82e114d1 0x1a1a290c3530a41 0x1f4a541c447089a 0x2a0e54186930892) (w 0x2a463d184530d05 0x1ec254ec29b05e9 0x1f42541ca831522 0x2912548c6910892)))) (q (q (q (w 0xbc417a827303e2 0x1c3407f8a25026a 0xb7c17086e1087e 0xd5401d4a2594d2) (w 0x2a7e2d486d694d3 0x16d436b84470d8d 0x28944684aa38b52 0xb6c59f4a25855a)) (q (w 0xc445028868954b 0x2bce1198b3e95cf 0x2bfe1e683df11e5 0x2c9615382a3167d) (w 0x20325a5c5ab0da9 0x2d221b6c31106da 0xaa41784b558a32 0x34008864296bf))) (q (q (w 0xa9c15187d916d2 0x2dbe1548a4e96c3 0x11ea5b9c23308f5 0x11540af4b758462) (w 0x4ec3734b778992 0xb5409d82b696f3 0x2e3606b81369717 0x2252421c55d1085)) (q (w 0x137a5c7c0f701fa 0x13a434d44df860a 0x1aee27486ba8d37 0x5c226ec4e909b9) (w 0x104c1fc41718832 0x2c460198b1087f3 0x1082597c0c9165d 0x13b42a649b39366)))))) (q (q (q (q (q (w 0x43e0878b3a8a9b 0x2e3a184c3010611 0x445144b3b81fe 0x4fe1e4813e9453) (w 0x25321e4c5fb150d 0x12cc4bc494d8bfa 0x2a1e2558ad492f3 0x26aa5c7c0fd1579)) (q (w 0x12b41c947598eb2 0x26ae2578aca8727 0x20fa540c5cd1501 0x12b4532483f895e) (w 0x27c60cf89f094cb 0x2a821c7c421071d 0x6f459a4aa18966 0x2b6e3028ada9597))) (q (q (w 0x1522380c3170e01 0x174429545498b4e 0x9ae273826a966b 0x17a17cc2f906c9) (w 0xc054405f839a 0xd962fd85f88153 0x2aca5c8c5fd0bb9 0x12cc5574ab38c0a)) (q (w 0x15162728544955f 0x12fa5c9c4ab090d 0x17fc52a4b958946 0x2bae2578aea94ab) (w 0x1612259c4b31571 0x12c42134ab98aa2 0x2e5e30184c0884f 0x12f21b9c5f306e5)))) (q (q (q (w 0x1408b4b998946 0x1641b541138226 0x28a208bc5370a72 0x17344d54a2983a6) (w 0xb8e171883e9357 0x2a8241fc4ab1459 0x129c56d4a2d85ce 0x2b6e3008b349543)) (q (w 0xd9202fc00500bd 0x129c55943658b92 0x16262568588894f 0xdca559c5cb1571) (w 0x12ac52443738bce 0x3540a683e88957 0x242a06ac00b05b6 0xb7c5b343e98006))) (q (q (w 0x1e7c1db866e85bf 0x19241db86a49217 0x2ae614c82ee9493 0xf2259ac3111251) (w 0x13b408b4b6785aa 0x2b8a5cdc4e90632 0x2e7e17a8b9d8536 0x2e8627584ed0ae5)) (q (w 0x1fc2213c327084d 0x78a5d1c79f064e 0x1db25d2c1cd0b66 0x14014828b0b5e) (w 0x2cd659a851e8edb 0xb7a5d3c14d15e1 0xc242644ba98b66 0x1fc428388049757))))) (q (q (q (q (w 0x29562c78a54975b 0xf8c2624baf85aa 0x2ec618983170812 0x65a5d9c5b50d8d) (w 0x2e7c16f4bb581fe 0x17404c4bb785c2 0x22dc454801c8133 0x22de5ce82f09153)) (q (w 0x1c9c394858f1575 0x1cac16785af0b52 0x1a742f885eb05e2 0x2e741198a45161a) (w 0x2aee17082df176e 0x12aa19ac08b0669 0x299438a815f1456 0x1c7c51285eb15ca))) (q (q (w 0x16bc39387190e26 0x1c8416f85b50e2e 0x2aec1c782e11752 0x12241e442df85c2) (w 0x197c1dc878e85c3 0x12ae1f68b92871f 0x1b3a38acaa505e1 0x141c400471f8b66)) (q (w 0x31c1454a258fda 0x2aee13a82f09457 0x1c00680110c81 0xda43044b938fc6) (w 0x2a1c3d14ba98006 0x29325dbc7d10f6a 0x163c3d94a4d863e 0xe2c5114bb98f5e)))) (q (q (q (w 0x10cc1d14bbb8ae2 0x2efe1c58068977b 0x2f0657982e91489 0x1406081e30515) (w 0x2f1614c82f09787 0x25044688bc785ae 0x2f241198bc09793 0x2f2e24983c89783)) (q (w 0xa6c5ce82e9167d 0x2f045e4894105ea 0x2f0624c8990973b 0x1f8c3ef858f0fcd) (w 0x21dc2c7899e9793 0x1c00680110c82 0x440e24bcd9792 0x2f3e2748007001a))) (q (q (w 0x1fea5e8c94d0fed 0x1fa25e9c7ff0b1e 0x124c3e14bd595b6 0x23fc36a4bd78d6e) (w 0x2b7417f83a297b3 0xc04186885095bb 0x34402e4bdb860a 0x1760b48167019e)) (q (w 0xbd416b8231167d 0x6bc32580cf85e2 0x8e40ef828a81a3 0x16bc2d48bd882cf) (w 0x77e32886d082d3 0x2f6616c81530589 0x14a25eeca830979 0x150c2fa85f111be))))))) (q (q (q (q (q (q (w 0x2cfa46fc6d90da2 0x1b025efc29b0532 0x2f7c5f0c2df0066 0x19cc2268bb297bf) (w 0x2d1e2498b469767 0x77a5f1c44d150d 0x5a45ce86d3132e 0xb3c5f086bb0db2)) (q (w 0x2e7432886d282d3 0xbc20efc58f059e 0x5a60b4865197be 0x2d225f2c22f0c95) (w 0x16bc5f04b35966a 0x2cfc0f682f497cf 0xb7c360865105ae 0x2ecc53c465197be))) (q (q (w 0x2e7436980f91767 0x23fc36b85b30d9e 0x2eca07ccbe10b52 0x23fc07c85a10206) (w 0x2f9c36a8b9d0da6 0x1b5c2d986cf0516 0x2f845ef86510b52 0x164408f809881f3)) (q (w 0xbc204cc5bb0b82 0xb7c36080f9057a 0x1b5207cc16917be 0x77c36a41038b5e) (w 0x2f8416486d90b5e 0x3e410486d100aa 0x1560b482df0d82 0x7ec2d988df0d9d)))) (q (q (q (w 0x3e41048b9d0da6 0x1b040b48be104a2 0x2f8454f805505be 0x3e637e86c880ab) (w 0x1b4a08fc44d14f1 0xf2436b4169957e 0x1b4c2ab86bc83bf 0x344152867284a3)) (q (w 0x2cfc16c8697035a 0x154c36740d185ae 0x1b3c2b086bc857b 0x15da2ddc5150b23) (w 0x94411985bb14ba 0x108416b8b3f01a2 0x1b6436584950bfe 0x12f2068c2d90d2e))) (q (q (w 0x298c3644251888e 0x1b642ff842100aa 0x2d2a068c6cb01a2 0x7c446645bb8b92) (w 0x19f2328c2f5098e 0x14f246fc2df0066 0x19f44d8868d10be 0x19dc323897b045e)) (q (w 0x1ac04480870d1e 0x1a2452183a7131e 0x19e444085f30bee 0xc241c384af0ce6) (w 0x27344f2845b1322 0x130c33f86890d0a 0x16c44f249b18b72 0x2a7e16783c894bb))))) (q (q (q (q (w 0x10825cec5a713c9 0x1a4c4d88bb38996 0x1a424d8cb9d0842 0x2f7e1e48b9d8b5a) (w 0xa342de858f1739 0x17a45ef82cf05e2 0x1a542d386930a0e 0x26c41e6868f13ca)) (q (w 0x10842448a5d0d16 0x43459649b1939a 0x42c33b4a5d8832 0x155c33c4b2d820e) (w 0x340088676973b 0x2f7e34480070d12 0x4400680070c85 0x1c0e04be18fb2))) (q (q (w 0x1c3754be78022 0x2fa63c98011001a 0x2fae3ca81db0e65 0x1fa25f6c2df0571) (w 0x1c3a5f7c5610aba 0x1aa2387c01905be 0xb7c4214bf18276 0x2ce616f8b3897e7)) (q (w 0x2fd616f82e50e59 0x2fc2480c5d51201 0x76c4394bf18296 0x11245434bf785ca) (w 0x2fee039879a97f3 0x2ff62ea85d10eb9 0x2ffe07980e30d05 0x300639682030e81)))) (q (q (q (w 0x1f4434886031461 0x12444374a318842 0x52601c63510f2 0x191a602c635035e) (w 0x19a603c1af035a 0x19e0c0817d0096 0x1a5a439c2df10e5 0x1b12604c1410296)) (q (w 0x1a82605c4ad095e 0x39439a4c0d827a 0x1cca607cbff0cf6 0x197a510c7411442) (w 0x52608c1a5034e 0x108425d4c13801a 0x305625b84530c06 0x4460bc0070c3d))) (q (q (w 0x267a60cc7d7001a 0x76c3f7499f8022 0xf442bb4c1b8e8e 0x281c2978570983b) (w 0x207616f881c983f 0x88c10f80430425 0x84e16f82b68087 0x65a610c1db12a5)) (q (w 0x9041424c238052 0x3ec08281c08483 0x5e4032849a984b 0xfb44d3406582fa) (w 0x309e1748054934f 0xea614c2df0bf1 0x1fa2050c3550142 0x88c421874103b6)))))) (q (q (q (q (q (w 0x158c2ae87969087 0x12643b58a049857 0x30b622f87a70d4e 0x30be193855f072d) (w 0x2a62618c34b0995 0xc72619c15f0116 0x1dac4e389b51862 0x1bc3634c318f4e)) (q (w 0x30de5dc85bc986b 0x30e60cc814f10c5 0x5441d9c3b3032d 0x30f62e987a09877) (w 0x17e261fc4211039 0xa443084c418aba 0x54c4314c43852a 0x311e0a68618988b))) (q (q (w 0x173c3d78bb91229 0x21447b49158f66 0x312e0a587a09893 0x2072626c5cd0f41) (w 0x53c4e44c4f8aa2 0x30ee16c8c3a98a3 0x181a629cbb90afd 0xf7c2ba4c55828e)) (q (w 0x31662e78c2898af 0x202e1ae880b0f41 0x316e2a583670a79 0x29d616f8a750f41) (w 0xf3c2654c5d8b9e 0x131c24b83d498bf 0x2814631c4cb18c3 0x29d43634c6582fe)))) (q (q (q (w 0x65607b819494eb 0x2292633c2a51149 0xbd2634c9bb0c4e 0xb6c4524c6b9242) (w 0x31ae63582f298db 0x16fa637c5ab0f51 0x17f41af4c719506 0x31ce1518b0c86bf)) (q (w 0x281263ac0f10c0d 0xb7c5c54c778782 0x12a44ff4b8b8b9e 0x27fe50284c68953) (w 0x222263cc57b1259 0x9cc098812d004a 0x1754614402584da 0x145e28b8b6498f7))) (q (q (w 0x2d965258467098d 0xf52480c2df1201 0x31f626384c908d2 0x2cce4068b33074d) (w 0x1ea24c4c6011311 0xa8c1784c7f8b4a 0x17e2641c8a51903 0x15844574c858ac2)) (q (w 0x143a643c5b90e2e 0xd1e27a84f9068e 0x2d431c82010c1d 0x240426982b503b2) (w 0x2454121887312da 0xb7c37687690f5e 0xc7205ac7b30b9e 0x15d4473850f870e))))) (q (q (q (q (w 0xb7c4a8892c9913 0x1ecc3a885cf0e6a 0x13624a8c7170ac2 0x1eba26cc7b31016) (w 0x7ec10d84d910e6 0x1e8c3a8873512a2 0x15843d4855d0f56 0x1584637480b8e2e)) (q (w 0x2452645c71718df 0x310c31c84d309b2 0x202c4a881fb03fa 0x1d4439a86ed0f4a) (w 0x15743d587a30d8e 0x1ec438b85610f52 0x18e4269891489b3 0x157437687a50c22))) (q (q (w 0x1ecc16882d30ac2 0x202c0eb827e9017 0xb7c64587af0486 0x1ec438b87350ea2) (w 0x13641678a5f09b2 0x202e16f82b489b3 0x8dc60e49518486 0x158463f84d89887)) (q (w 0x17fc52844d98e2e 0xb7c21087b30f46 0x63a26cc4d90ea2 0x315213ec22504fa) (w 0x284c2814a518286 0x8dc2898333183e 0x126464484791862 0x25d426584c9185a)))) (q (q (q (w 0x1ea43b587a70d4e 0x158c3c583cd0ac2 0x284e38b85570f5a 0x284c16a813b1201) (w 0x321c3d786c70f66 0x1cd42b087a90b56 0x17ec62c8a138e2e 0x13643a887b30f62)) (q (w 0x17ec62c4c1f90d6 0x31560758c749863 0x1cd2618c86b1861 0x5fc4ca427d84fa) (w 0x1bc3c5865b18be 0xb54353827d00fa 0x1dac3d382bb0572 0x1b1c62585cf05be))) (q (q (w 0x135c1a3427d90d6 0x31fc30886390c76 0x1bb43d282230456 0x24fa115c5b90af6) (w 0x7f410081d903ae 0x14644dd88a48573 0x8ac32d83df15b2 0x1eb415c8223044e)) (q (w 0x1da411e85f90bfa 0x1cd416f86ed0f4a 0x317410181fd0b9e 0x63c5af8c0e8457) (w 0xb7c11582cf068f 0x307c13e86c71896 0x1d443d984d91426 0x265462f422b8e2e)))))))) (q (q (q (q (q (q (q (w 0x1bc3c5865b0ace 0x1dac3d3806b00fa 0x18ec435822a8c77 0x307c13e82030f56) (w 0x284c36387b30e2e 0x1eca115c75109b2 0x312c15d427d9862 0x1b1c3d985cf05be)) (q (w 0x307e3d787350486 0x29d416782b1068d 0x1b1c3d985cf05be 0x18ec39a87af0486) (w 0x80c3d5827d0f62 0x1c5c3638a13183e 0x1d4426c822b10d6 0x173c63785f88457))) (q (q (w 0xb7c3d185ff0842 0x1ea406f89da84fb 0x1c5a158c5ab032e 0x9f63d9875104fa) (w 0x218c07b89110d05 0x65c0cc80290112 0xbc41468872868f 0xaec167821b09b3)) (q (w 0x1e2c1a381391202 0x1e8c2e782df0ac6 0x1ec45dc87af0486 0xb7c13e85f90f66) (w 0x1d442e787170e6a 0x1e8c2ff84210456 0x31b464143478f66 0x207231dcc690466)))) (q (q (q (w 0x277c31d87ad0aae 0x24463d789010842 0x18ec3d68557187d 0x9f448882d50d4e) (w 0x1c5c39a8751068e 0xacc4b2427d8f66 0xb7c2d582b10f52 0x664035813918de)) (q (w 0x136c14142b18272 0x65c03580df0446 0x5c49f43478332 0x534636886303ca) (w 0x5e37687a50ed2 0x1ecc3d885fb14c5 0x1d4416f871718de 0x2a3445244db8f42))) (q (q (w 0x8bc4dd87ad079a 0x26bc1d44911844e 0x79400b803105e6 0x2ea449f816110c6) (w 0x1b40cd8199105a 0x1e943b4822300d6 0x76c3a882df0dda 0x196c48887350f52)) (q (w 0xadc38b822b04fa 0x2d445f6820103fa 0xb7c3b587a713a6 0x1ecc1588c6f0b9e) (w 0x8ac2d584db0ea2 0xac447c87170e6a 0x1d442e7873505be 0x5e3d987170456))))) (q (q (q (q (w 0x76c10f82af04fd 0x31bc16f85ab0f52 0x89c39a8a5f0e2e 0x1d4400b82cf05e6) (w 0x1b64ca84ca802f 0x8fc24b849902be 0x2652157c9d3047f 0xac626484cb0932)) (q (w 0xd1a00bc5a3002d 0xb7c15bc2130272 0x90c1a3c1db0ac2 0x132226dc7350f5e) (w 0x1eb43c583cd05c2 0x1ecc3d785570ac6 0x90c2e782df056e 0x2b2a15bc7b30f5e))) (q (q (w 0x8040fe82910172 0xad405a89150b02 0x173c16f8b390426 0x2ee43d987af0486) (w 0x136c15b81d703b2 0x1ec43d987350b9e 0x1ebc16784d8816b 0x245462084d2856b)) (q (w 0x1ecc2fd85cf05be 0x218c04589d2856f 0x65c0cd804f029a 0x184431c82b70e46) (w 0x1a9c5fb82b503ae 0xb5416982d114be 0x1e943d880b5059e 0x90c3d982df0dda)))) (q (q (q (w 0xd1a05ac7350f5e 0x1ebc12187b30b9e 0x1d4438b80170e6a 0x2d42dc88af0456) (w 0x9f43a88717002e 0xabc2c242b58456 0x18ec3d687a70ed6 0x321c15a82d50d4e)) (q (w 0x8ac13e8017016a 0x1d4416f87b30b9e 0x1d430640178e2e 0xf7c26440b580f2) (w 0x9f660786c68457 0x1312157c40d1911 0x32437742b5887e 0x2c2463342b78b16))) (q (q (w 0xf342bb42d385e2 0x13661678900868f 0x131a1ebc3d707b9 0x271c15843dd932a) (w 0x9414544db892e 0x2292308c269039a 0x1bb614c863b8536 0x1bbe35a858f0d71)) (q (w 0x1c8e41c88e50fd1 0x1da62e585cd0f79 0x111c3ce83b71171 0x17243e04839897a) (w 0x91e30e82469173 0x2a1a30ec6fd0e6d 0x145460e48e581be 0x24462238a3e91f3)))))) (q (q (q (q (q (w 0x2de0dd80b7048d 0x91e36985ab0579 0xaf61f6843f12f1 0x245624785cd0bc1) (w 0x204245cc5cd1171 0x16ac46a4811864e 0x200c2e987c492f3 0x12f4223866c935f)) (q (w 0x292442248399072 0x242c42249db8d6e 0x20e44ed8495100a 0x19641da86689073) (w 0x22e44d7484596ae 0x158c2b087949173 0x52603c81489217 0x1f3a4d7c4470f85))) (q (q (w 0x8d42bb49db8bfa 0x19ca4efc3d10a32 0x284e20c8c0f01d2 0x29260e9800d17cd) (w 0x56a20ec41d0905 0x1fd20adc011001a 0x20ea52fc5d30bae 0x10740c4483b8ac2)) (q (w 0x11f4214441d897a 0x267a23ec4bd0312 0x155c3cc499f8fbe 0x123c5ca4a758ac6) (w 0x1ffc24787be9673 0x19bc247865c96a3 0x27864f086d896af 0x2e565148a490599)))) (q (q (q (w 0x10725f3c5c90f5d 0x13da20ec14b0bb6 0x17b459144f7864e 0x2fde5a586ce9647) (w 0x1cda60fc5cf0f89 0x1922618c7a101e6 0x17443e04c3f924a 0x31122e8ca5f0f7a)) (q (w 0x111c37e4a5f82aa 0x311645c85f89883 0x304a625c039014d 0x19aa609c0070022) (w 0x1cb262cc66f0b92 0x176c60f4c5d8296 0x255e4ab87f6983f 0x23e2633c43f150d))) (q (q (w 0xe40964235846a 0x188c45e886291f3 0x150c5c84c699166 0x1f142eb87f898df) (w 0x105409747698ed2 0x9341644c75881a 0x3c009861e98ff 0x1ffc2e687be990f)) (q (w 0x1c00886349913 0x53c0c94c8b801a 0x1c00886288327 0x123c3de4c8d801a) (w 0x13444084c8f8ff2 0x68c4924c918ac6 0x32560f98a489927 0x2ff43b085d90fe9))))) (q (q (q (q (w 0x68c0d48648992f 0x2f965f286d29933 0x1ffa64dc1a90ca9 0x1fca64ec6050bfe) (w 0x8e264fc75f0406 0x2c843254ca1839a 0x1f43604b219932 0x2cc43af4ca38e9e)) (q (w 0xcc5fa870e9663 0x21b660f886c97eb 0x200a60fc4ed11b9 0x1d82652c5d50b9e) (w 0x329665287650b92 0x1eea653c5cd0cb9 0x329c3374ca98b9a 0x313662687b2994f))) (q (q (w 0x1ac2655c1a10d55 0x155c3144925924a 0x32be2e687b8995b 0x2c7a658c3f50e91) (w 0x12a258fc06f0342 0x176c3b04cb38352 0x176c33e4cb58ba6 0x176c3964cb78d0a)) (q (w 0x39423e4cb98e6e 0x444ee447d8892 0x69c0d1867093bb 0x19cc0d686969977) (w 0x1f6c6464cbb9976 0x2c6e2eb8b1a991b 0x305a4eec7b913b9 0x6c432d4c17801a)))) (q (q (q (w 0x198c6094cbd8d06 0x19c40d88648997f 0x6b46454c07980e 0x28445a84cc197be) (w 0x1eca508c4bd16ae 0x32325a8c6950892 0x8c43134cc3846e 0x331e2ca8bdc998b)) (q (w 0x33260d481b10ce5 0x332432581a70c8d 0x332e14d88669993 0x1972666c4490d15) (w 0x19744ea878d00e6 0x1a924eaca750f7e 0x1a52667c681035a 0x2d5c0d88685091e))) (q (q (w 0x33461b2899e96af 0x334e34781ad0d65 0x1ab266ac1510595 0x33066608bdf035a) (w 0x1ecc3d88bb90bc1 0x335e16d899e8bc3 0x1e7a259c06f0965 0x336607281a71286)) (q (w 0x20ae26083ad1055 0x1e3266dc2db13b9 0x33764a1874f12b2 0x1e3266fc9590eb9) (w 0x1bdc5d44ce19286 0x336437e8ce099c7 0x20ac0728449034e 0x39422481a7184e))))))) (q (q (q (q (q (q (w 0x33662478aa09057 0x2d5266ecc2719b9 0x52c3e24b558466 0x52c32a4ce18eca) (w 0x6340c4806f0cba 0x1c2c6688b9299cb 0x1e6c1db866a99a3 0x1d9410187f899cf)) (q (w 0x33ae2e48c8499d3 0x16cc4a487b30f52 0x20ac61382770b6a 0x1fdc62787fc9057) (w 0x17e2627c763100a 0x52c3c64ced97de 0x1d7a651c07d1946 0x14545a449ef93de))) (q (q (w 0x2b0c36a4cef8466 0x309c2b086c10b5e 0x2b0e41585b30d9e 0x2a8c07c8a4f1975) (w 0x20ac36c8ac30236 0x15841b281029587 0xa7c36b85b30d9e 0x20ac61386d91586)) (q (w 0x198c5858c128207 0xbb2415c1a91932 0x32942fc4ac389aa 0x1adc58f87c29827) (w 0x173c6424c998cda 0x309c33e86950d16 0x1bcc46e4cf18206 0xb3c119870b179a)))) (q (q (q (w 0x2c2c379c2f105ea 0x309c2fc4cf3994a 0x1abc5d787ee99eb 0x15843ad87f10fda) (w 0x286c6798ca519ea 0x33c42d786bb194a 0x2ebe2d485b3184e 0x25560e6823112a9)) (q (w 0x2b12678cb8b0d5d 0x1fc43f687e90b1e 0x20dc6764ac58fd6 0x2ebe61385b3175e) (w 0xa7414d829917bd 0x322a5d7c103175e 0x25643544cf38462 0x309c50d4cf79416))) (q (q (w 0x325e64b8cec9437 0x1fba46cc8d90d21 0x16a4402880119d6 0x33ae2d98c270b5e) (w 0x1a5461385af11b1 0x40c2d9868b0ac2 0x33b62e4870a91b3 0x1bc62c4cf9933e)) (q (w 0x2ae40fd82270442 0x17e467c82d70492 0x2a545d785af184e 0x1ea2124c8d9053a) (w 0x15843f886af1222 0xa745278ceb0492 0x16d42d98baf11b2 0x24463568c8a8493))))) (q (q (q (q (w 0x9262d982491435 0x33e250dc2d705dd 0xa745d78249012e 0x1aba124c5af11b2) (w 0x32143f887ed14aa 0x16bc5d78a4f184e 0xbbc1678ceb0b66 0x236414e82490466)) (q (w 0x3112124c5af1172 0x309c2d78249101e 0x293c59042498b66 0x2ebc46c8249053a) (w 0xbd416b8cf294ab 0x2b44356c6ad05e2 0xa741248a550346 0x1ab2124cbaf11b2))) (q (q (w 0x2a8c07c48d9949e 0x2c8412486d90492 0x40c339829d149e 0x33a07cc249175e) (w 0x92433980f9053a 0x331a067c103175e 0x1d8a07ccc07096e 0x19f43b286a10db6)) (q (w 0x2c34379410385be 0x16a407c86dd194a 0x9262d785b30b6a 0x1c2c16f8a6319b5) (w 0xbc417a82330dca 0x40c64b46db961a 0x2fbc2d486db180e 0x40e2d785b30492)))) (q (q (q (w 0x19543b188350ebd 0x1eb2124c2df0cfa 0x1aca36dc68f0892 0x2272379c649077e) (w 0x28fc3794835829e 0x127c3ff46f38982 0x127e54186f30cde 0x82a52acc07096e)) (q (w 0x203c60949239246 0x40c2d985a90492 0x112434241038b5e 0x28be03f8a2e8493) (w 0x187a551c10b1579 0x16cc3208a83157e 0x18a443b85b50b52 0x2a545d38c510c46))) (q (q (w 0x33c0818aa3096e 0x12541e44ab98b5e 0x21dc31a864115a3 0x2f2c3a94baf8c46) (w 0xb545d74c138d42 0x2ebe43d88770c6a 0x12f466984a7199d 0x1d94609876098b3)) (q (w 0x16543048c5905be 0x41c5d7807f145e 0x265c1348c4f0516 0xb3c11b82dd1246) (w 0xbc417a8a8303c6 0x16d42d485b30d76 0x16bc6528ab912aa 0x33c25b81031546)))))) (q (q (q (q (q (w 0xa2c0158a368207 0x16cc58582f504b6 0x28de07f819b174e 0x28dc178861105b9) (w 0x2eba308c0ff0b5e 0x16a42d981e31456 0x2e3c2d78a3712aa 0x65c0cd804f0c22)) (q (w 0x40e067810301fe 0x29c05683550079 0x21dc16f8364807b 0x78e311864110f6) (w 0x1d943b08b7f0ec5 0x3e24aac2df0cfa 0x3e6081829d053e 0x3342515ccad03c5))) (q (q (w 0x22453a86e505be 0x2e9c515814f0332 0x15843eb8c169457 0x2e9c37282df0bf2) (w 0x329414d8299019e 0x3e408185af0b66 0x158430f40f98b6a 0x2a8c5d38c5103c6)) (q (w 0xa7c30b85b31242 0x33c07c85af0206 0x28ae5518a2a83c7 0x66c2ca808718b1) (w 0x28ac4aa8ca5020e 0xa6414d80f903c6 0x12dc541828d019e 0x16bc081829f053a)))) (q (q (q (w 0x330c2ab8cd0946f 0x1fc0cc804b007a 0x25545518a37175e 0xa6c07c81e31456) (w 0xa7c2d780cf0532 0x16d4081828d053a 0x43c56a886e81f3 0x40e08380df0c46)) (q (w 0x78e33680730f39 0x2824aacbfb0cd5 0x40452e40a18042 0x28de07f8b2c9457) (w 0xaea509c2771425 0xb7c54042bb85be 0x20ce18a883294bb 0xfc2258c4b1185d))) (q (q (w 0xc3440c43f18632 0xae015876c9033 0x19423b6c30b15cd 0x128c1af4651854a) (w 0x960e6802486bf 0x2472408c55f1021 0x2e84471491d8b9e 0x2a062038bb091c7)) (q (w 0x269a55cc0c71785 0xc4c28b49a78ba6 0xae60dd82b88a2f 0x13da41dc2e51075) (w 0x180c2df44f78abe 0x2cb62b1822095cf 0x24fa421c2df1085 0x12d44a1493f8376))))) (q (q (q (q (w 0x128e2518ad49287 0x30ca49cc55d1271 0x129441c4ad58626 0x20e62e88ac4894b) (w 0x161202ec1ab00b9 0x17dc5fa45858b92 0xfc618683f0958b 0x25b23b6c3150ed9)) (q (w 0x17fc48a496d85be 0x2c6e2568b1a922b 0xdca28bc30b0a2d 0x2fbc42143738bda) (w 0xabe5d082ae9087 0x2624a1c2e91285 0xe042bc40998c02 0x2b444884b7f870e))) (q (q (w 0x8cc385899f1726 0xbd416782d905ae 0x2f346384ad185e2 0xa6c14c893d1726) (w 0x16a413b8ad1051a 0x16d407c84b70b5e 0x42c08381c095a3 0x7040b382ee975f)) (q (w 0x2f6c4cb82c10586 0x127a0b3c5b30dba 0xb0e25b819701fe 0x127e25b8ad1093d) (w 0x218a508cad11421 0x4d40108641088e 0x3fc0cd8a11087e 0xb0c0ac8157093e)))) (q (q (q (w 0xb0e56880f9019e 0xb640cc8a7d0595 0x8441e449f82a2 0x65c0cd8159180a) (w 0xb0c60380ff115a 0x16a407c80cf093e 0x3fc54181028587 0x12dc0cc819700fe)) (q (w 0x14ac31141039546 0x1904321862910ee 0x1744081815902ae 0x6b431a452b9546) (w 0x65c578807f146e 0x14aa508caa30332 0x16a425b849f0b2a 0x2b4407c80cf0586))) (q (q (w 0x65c07f8bdc8587 0x21da24fc4b70b2a 0x14ae0ab81590de6 0x2a0c295810b02cd) (w 0x127c0ab8159096e 0x3e40678ad10586 0x218c223852a82cf 0xb0e0ab81590c82)) (q (w 0xb0c295c05f0a8d 0x3e4067849f02ce 0x14ac602416795a2 0x3fc456819702b2) (w 0x16a40b342c3980e 0x3e45688a4f0586 0x9444314167819e 0x40c0ac81570c82))))))))) (q (q (q (q (q (q (q (q (w 0x55c63441039546 0x40c508813902b2 0x2a8c25b85951172 0x33c52781670b52) (w 0xbca0b3c5af01f2 0xa6c16c82518472 0xa7c5688a550587 0x127e07c8167053a)) (q (w 0x14ae31a81ad0ced 0x12dc2ca8cc10205 0xa7414f82990536 0x33c24f80f902ce) (w 0x22d414381968207 0x3e4067810302a2 0x33e2da85af02ce 0x10fc54180ff13ed))) (q (q (w 0x30a437240f985ea 0x19540d8867c8207 0x2a0c14e80f882cf 0xa1e1188a9c81f3) (w 0x12c224fc5c90a49 0x12cc348452580e6 0x1a2a379c6d50cd6 0x1c7c2d986650966)) (q (w 0x1a524fbcc270ac2 0x172436c866f0966 0x1bcc61389f719ea 0x252c34244b3984e) (w 0x15842d987a88de7 0x1ecc3d785c90bf2 0x23f2259cc270966 0x3945db49f7851a)))) (q (q (q (w 0x1f2a508ca830d0e 0x86427a4a378b66 0x203a10cc4d10a52 0x8bc33345298b66) (w 0x17e252ac203193e 0x155c2e485430432 0x1f4c07c8a788433 0xa7430840f98f9e)) (q (w 0x1f542c780f88c23 0x33c51b87d30fa2 0x2bc403f887881f3 0x21e251bcaa30332) (w 0x252c3558ba718a2 0x2a8c51b8b5b0f6a 0x332c5e388c0946f 0x23045868892953b))) (q (q (w 0x1d5466587d50b1e 0x1a1c4fb80cf153a 0x28dc07c8a9d0c22 0x1e8c3e887d50b1e) (w 0x1efa07cc0cf0fa6 0x184655f86b31796 0x141c10c48399072 0x1a2c347868d0433)) (q (w 0x2f4241cc839089a 0x20e641c87fd17ae 0x8244fbcbaf128d 0x20e45ed8997022e) (w 0x20e62a782cf0dba 0x1fd44cb8ce313ed 0x124c4ba83e3129a 0x1ad43fd87c1063a))))) (q (q (q (q (w 0x274436e88390f02 0x26241cc599059e 0x20fc543832d01c2 0xc742268975075a) (w 0x1f145d687f10356 0x200c33786950ffe 0x1e2438487e5100a 0x166441c87870d72)) (q (w 0xb6411381cf03ca 0x274417882f50a8e 0x2be41b2409981f2 0x24445c989dd0926) (w 0xa6c4078251059e 0x38604c82c30532 0x1a543ff8bad130d 0x28942e041e5900a))) (q (q (w 0x1a4440087fb089a 0x26414681e501c2 0x1a9c24985e08133 0x22e41788a4f059e) (w 0x26437687a10f66 0x3864ba84788133 0x16cc04c41e58996 0x190a04cc0f915ae)) (q (w 0x792128c61f0432 0x722161c9d107c6 0x11e4208830f14ce 0x1f122e0c4c713ae) (w 0xf242f0c69517c6 0x200c40e87fa8e13 0x8643d548398ec2 0x1c243d987a90f5a)))) (q (q (q (w 0x42c2e084891072 0x23741458c4f01be 0x153c16e8ba704b6 0x151c1678ca103da) (w 0x2b5c4e882f105ea 0x203c36e809901f2 0xb7c1b2870a83db 0x203c04c86e51726)) (q (w 0x7b60f682990536 0x203c0f68c290ec1 0x19c204cc099194a 0x163c2268a3b0de6) (w 0x86616a8bca83db 0x1a9a12dc5e11009 0x1e8463685479796 0x170616787b30f62))) (q (q (w 0x277204cc5b30131 0x267c3858b931796 0xb6416b86ad0de7 0x2292356c2f1059e) (w 0x2f7c5e68b9311fa 0x1ab4384c28d0532 0xbd2356c099050e 0xa74467819b013e)) (q (w 0x944314409f81fe 0x23f65518af11392 0xb746468c5104a1 0x1abc5a38ab284a3) (w 0x18443f587e90f76 0x2ae41288b0d03da 0xb3c04f8aa311fa 0x7b614382f10b82)))))) (q (q (q (q (q (w 0x2fb4128c1410d71 0x1f143858ce9161a 0xa1c62781ed0eca 0x26404f86ad194a) (w 0x7b607c82f1059e 0x20e22e0c6dd11b9 0x1ab440785c103da 0x26404f89d10a9e)) (q (w 0x124c35041ed81f2 0x1d8a2a7cc290ea6 0x17063e18bd711de 0x40a0f6c5b303d9) (w 0x7b414c8103994a 0x26404f86ad050e 0x155c646461181f2 0xa1c0f682990c22))) (q (q (w 0x1bcc48840998132 0xbc416782d905ae 0x27c01d41ed8e12 0x1db4467819b0042) (w 0x7b204fcccb01fe 0xbc20f6c09f1996 0x27c308cccb0e12 0x23a356c0f90132)) (q (w 0x65c01586f3809e 0x132406f83cd0336 0xb3c1e4848917c6 0x2f7c5c989dd114a) (w 0x1c2604f8ccb0e16 0xa2a2a7c54f0791 0x178241cc269174a 0x20122a7c0df0a9e)))) (q (q (q (w 0x20e22e0c6b70b82 0x153e2e082cf0a9e 0x42c2e0c02b0335 0x17864a586a48217) (w 0x1e7c3a7878d12fe 0x32942a785630f3a 0x1ec42a387a08a9f 0x7941e6854f0f66)) (q (w 0x27c3848b0d0b32 0x7b4356810b059e 0x1e6a085c0f90132 0x16640f283cd142e) (w 0x1d844cf82df161a 0x329404f8ccb0216 0x42e07c809903da 0xf34070c8e701c1))) (q (q (w 0x40c2b18be910b2 0x27c665829905d6 0x1ab407c809903da 0xbd411b810a81f3) (w 0x311204cc09901f2 0x1a1207cc099184e 0x40e364865d034a 0x3e2085c1a50c91)) (q (w 0x2c7c35c41ed8a52 0x309c36c866f0f8a 0x153e50686728a8f 0x1ab636c819f0d71) (w 0x1c26369819f0d65 0x267a41cc2d71725 0xb6c46048e785ae 0x23f650284ca91df))))) (q (q (q (q (w 0x12ca4a5c2db05d9 0x192c55286970356 0x7b466580990ce6 0x153c0cf810a930f) (w 0x261c04c84b30217 0x131c2348a4a8967 0x184630881ec930f 0x27de3d18a110d95)) (q (w 0xf7c11b80e10995 0xd2c00388c481c3 0x21641e681e5062a 0x12cc07082db17d2) (w 0x33c30889f701c2 0x158c0f68ccb0132 0xb6c44940e181f2 0x2a74460858f0eaa))) (q (q (w 0x332c3e987d10faa 0x20643eb8a048967 0x2fa42d98859079a 0x332c16b81d317c2) (w 0x1322308c29d05e2 0x1e32449c3cd135a 0x163c449874f0bc2 0x184416785ed0a8e)) (q (w 0x157417880cf0966 0xa7454a85630ac2 0x2640f680f901c2 0x151c2d987ec8a8f) (w 0x2fa22a3c0f90ac2 0x2c2c3858bcd1126 0x151c64c45e1859e 0xbc438f84b30bc2)))) (q (q (q (w 0x1584070829d152a 0x332c07c85ed0ac6 0x33c04c8c2703da 0xc9c3dd40998b52) (w 0x65a067c42b150e 0x792070c19b0de6 0x12c207cc4cb042e 0x274407c41ed8772)) (q (w 0x85e03981ec81f3 0x1c6204cc5af0131 0x1c9c395869d1796 0x1d4422387548967) (w 0x1fac2af87988a8f 0x111c54345e19012 0x19e42c7811e8c23 0x1ca439587170e42))) (q (q (w 0x291208fc7270e4a 0x238a379c70f05ae 0x157c3c74719966a 0x124c377471f8f96) (w 0x177c5be85e30bbe 0x197c65586ca8ddf 0x26408f47219642 0x1c962448ada823f)) (q (w 0x1ca208fc5b3023d 0xbc416780990966 0x2b8a08fc11f053a 0x47c16c82f103de) (w 0x47e04c8b9f0132 0x12ce357819f0d9d 0x1ca62658a69026d 0x47e04c811f0e1d))))))) (q (q (q (q (q (q (w 0x1bce66586f3116d 0x1eca04cc099023e 0x26208fc7d5088e 0x1c2434740998b5e) (w 0x1c3e40387ce8e13 0x3062395c19f0d55 0x32345e685bd0a0e 0xb8616a82e09013)) (q (w 0x224e348819f0d69 0x1fd245bc2991619 0x231635a876116f2 0x2624d6c55b0f29) (w 0x2d0436b40998b6a 0x6ac32549f78da6 0x42e085854f0d2e 0x22945c984471181))) (q (q (w 0x1eb422387ce8a9f 0x151c3b1464b8ffa 0x1d542ec87cc8a8f 0x28360a08b1a8bb3) (w 0x265a508c23105d9 0xed42584a178382 0x55c0a88634944b 0x1d3c40b878c946f)) (q (w 0x20604084509477 0x29a643d85db10dd 0x222609888890259 0x2a760ab81590c81) (w 0x2a8e0dd81bd0b05 0x190a318c0590c61 0x263a55cc61f0ab2 0xe8c188831906fa)))) (q (q (q (w 0xd3c0994ad193da 0x26b43f44ad78696 0x2b8e5f387b2935b 0x2dc2578c63f0745) (w 0x157c3cb4af987da 0x18222acc9ad0ab2 0x2024d6c057009e 0x12d43c6408187a2)) (q (w 0x26ea25acc0b0d92 0x57c5214b1f8ada 0x258a59ac0090842 0xc43589d31106) (w 0x1eec25786ce9107 0x1f1425786d89683 0x1b3425787b8968f 0x1eec256879496e3))) (q (q (w 0x1efc256879896f3 0x25fc256890896fb 0x307a2dfc5bf1213 0x16d44414b9f89d2) (w 0x1684257886e9107 0x1efc25786d2974b 0x1a142578672974f 0x1b3c0b486d4975b)) (q (w 0x5a425787c082d3 0x5a65d38b41157e 0x2afe3de84af0da1 0x2ebe3e084af0da9) (w 0xe8a5d8c5b510d5 0x207a5e1c2ff0602 0x2e9240fc5e91792 0x6625d2c00f0026))))) (q (q (q (q (w 0x2ec40448883135a 0x1d4410c8874935b 0x65c0a681570d4e 0x220c43187af0f42) (w 0x16a40b887b1021e 0x16d45d885af135a 0x1d442da89d28ea3 0x2ab42758ab68ea3)) (q (w 0x288c2758a009107 0x2b44198898f070e 0x26b626484208663 0x280627584ed0ae1) (w 0x288e166823b1209 0x2ab63a784ad0ea5 0x2b463e284ad0f3d 0x1aa2228c08908a1))) (q (q (w 0x87a5d8c6a5095a 0x1d425e5c5f30bee 0x10fc49747518b66 0x1f5c40f87da97a3) (w 0x1afc2578736903f 0x257c5d644af8ea2 0x17a44c0843f08be 0x12bc25a886b0842)) (q (w 0x257e5d788db0b1e 0x257c2d882b502d1 0x5a646d886b0842 0x134427a82791209) (w 0x2e9c2d88b410a0e 0x17a455f8169079a 0x12d443584210be6 0x2ebc46d858f095e)))) (q (q (q (w 0xc041b3899084f3 0x5a60b48b46856b 0xad44c88b351749 0x12d4435842108aa) (w 0x9e41e084c716e2 0x12d42108169168e 0x2e920b4c86b0b4e 0x284c13e42798012)) (q (w 0x5a42d6886a84fb 0x1f8c3c2831c82d3 0x1f8a482c45d08b6 0x20260e881cf1012) (w 0x246e612891b1361 0x1f9c5e48c6f0fb1 0x2323f3c5ef0fb6 0xdec455495f909e))) (q (q (w 0x10841e683311102 0x2dc425a886b02d2 0x2d1c39281688663 0x236c1988ba7157e) (w 0x264442c4331975e 0x2dc425a8421148e 0x1c9643584dd04f2 0x108456683090995)) (q (w 0x16f2509cb7102d2 0x116c26545bd8bd2 0x13742108a13157f 0x284e43583310e4a) (w 0x150421e891b0a71 0x163c5c883690736 0x57c2048b47159a 0x2e9c2838a130986)))))) (q (q (q (q (q (w 0x16c45a083310e4a 0x17bc2f48baf09ba 0x21ac0b484890842 0x9e42578b71096a) (w 0x169c43585ad11b6 0x4c4e1416990d6 0x2af213cc009001e 0x17a42df4331821a)) (q (w 0x1d444e5439b887e 0x12d625687bc895f 0x1e5a2dfc10d032d 0x21345be44b5896a) (w 0xe1c2d8854916f2 0x9e414b899115a2 0x26c425789b9137e 0x108421f845f135a))) (q (q (w 0x2cbc0cb44af9766 0x1c960358bf28bdf 0x5a2257c4af13a5 0x10cc464486b9366) (w 0x12bc21084cb12ea 0xa5c50088088867 0x132c264845f1362 0xc643f1873d1156)) (q (w 0x1d4421085e90866 0x10f2219c5ad095e 0x20260b48339021a 0x108425782b51779) (w 0xa5c49787d69157 0x28043448c8d0b62 0x7440e787e30e7a 0x2ecc21f845f1156)))) (q (q (q (w 0x10ce21987510842 0xe9c521808910c5 0x1324456830902d2 0x12bc0b4842103ca) (w 0x1d4400b888f1766 0x1f02219c43302e2 0x274a256c79b095a 0x12be2108433157e)) (q (w 0x1a262198abf0841 0x26dc0ab89c10765 0x275c56a80f908a2 0x108442b8689002e) (w 0xc4418581690ea2 0x5c421983150626 0x71450b430b895e 0x1a7c373872c8867))) (q (q (w 0x169c4e944af8e82 0xc242d289e68d13 0x5c44e9888f0ed6 0x132c264846d08ba) (w 0x282185c30b0842 0x216c432813103ea 0x108426181690202 0xb421e46e78616)) (q (w 0x5a408688658336 0x6640288a229157 0x25ec45589c302b2 0x24242048917155a) (w 0x9e44dc8169063a 0x108426187511396 0x13444df830b0702 0x2de425a85ad095a))))) (q (q (q (q (w 0x10f225ac9d30b62 0x108426181690bde 0x264c4e645ef8616 0x17bc06f81011466) (w 0x16c45bc84b50692 0x274c0b489bf0b5a 0x169c18587511396 0x117c26344b593a6)) (q (w 0x131c5e88b7c8bdf 0x274c2108297143e 0x1d444e582791372 0x17bc21048db937e) (w 0x17bc46d89cc8bdf 0x12d44e985b116f2 0x241225ac9d30b4e 0x10fc22a8991103e))) (q (q (w 0x10841e685b10782 0x131c210481f8616 0x1a9c208893a91b7 0x2b6c2448493098e) (w 0x55c0ac8628920b 0x264456f84c69237 0xc2c21083c70782 0x225426889a4925f)) (q (w 0x1c4c3bd8781190e 0x2400780130f0a 0x66404486288e27 0x245c3af891b12f6) (w 0x236c2048bd31012 0x1df40af899109a2 0x1d0c3fe87f30fd6 0xf043a887db0ff6)))) (q (q (q (w 0x10840b4830b079a 0x24ac5ea87f0922f 0x236c2d88489122e 0x188a4c9c5ad103e) (w 0x1d84167897b170a 0x200c2a1891d13d2 0x5a42f486b50f82 0x269456d87488a87)) (q (w 0x150e3a8854309a2 0x1fd43fc82971341 0x264c28385430e82 0x26c449789170ea2) (w 0x202457284150dce 0x1f9c0af85e90812 0x16b440f88db0912 0x108425a85b1079a))) (q (q (w 0x2a741d945438616 0x25345e582cf12ae 0x1fdc3368805045e 0x202457285431836) (w 0x12243f3815f0812 0x1d442f4881f11b6 0x5a418583cf079a 0x16b42d889170842)) (q (w 0x1d443894543896a 0x16b42d889170a86 0x24144964543896a 0x5c3d087b102d2) (w 0xf344f587ab0ea2 0x108425a888f02be 0x21d418581710ed6 0xa3442047138a86)))))))) (q (q (q (q (q (q (q (w 0xb3c11d82f113c6 0x1024209894d0b16 0x1d4444685f70912 0x213414b89e48827) (w 0x104c263843f140a 0x1c4c27885b70c9e 0x22343d883c110ea 0xf344f587ab0ea2)) (q (w 0x108425a888f02be 0xc2c0b885430ed6 0x10822a1c5a70827 0xa9c452423f847e) (w 0x253416782f10546 0x27ac3d587a10926 0x1a9c1858421079a 0x104c447876b047e))) (q (q (w 0x1ecc2a18171096a 0xc7211fc1710a86 0x274a209c7db0efa 0xf2425644b58b5a) (w 0x12245d884b505aa 0x137408b44ad95a2 0x12b456f83d911e2 0x26e413c89bf155a)) (q (w 0xe04210823f13a6 0x236a1ecc6890616 0xa5c25a89091702 0x27341ec85e9137e) (w 0x131a256c7511396 0x10844e984ad08ba 0x1bdc0cc43d987b2 0x22ac4e184ad9122)))) (q (q (q (w 0x141c5be89c70812 0x16c426e8b790b7a 0xc2c21084c312f6 0x26e44e9823f02d2) (w 0x1d444e5829704f2 0x141c1cd88da8a0f 0x272c4df82971212 0x12d41ec8751139a)) (q (w 0x22c0ce439b8d12 0x66c0848432833b 0x2b34404839d06d2 0x21ac263815f0812) (w 0x10841e6823f02d2 0x3c59543d98616 0x8fc1ec8991056a 0xad6210830b0782))) (q (q (w 0xda4084810d0df5 0x1dd44cb8537128e 0x137415a831b09da 0xf341e0823f02d2) (w 0xc2c210839b078e 0xad63a88171002e 0x105a1ecc89f02d1 0x2b4c03581fb12ce)) (q (w 0xf042f4882d02ae 0x5a41858421078e 0xa0c0ed8416896b 0x12d44db896301be) (w 0xf1c1e085f70bd2 0x24b43a8873507b2 0x10840b8857b02d2 0x1cd44a282970616))))) (q (q (q (q (w 0x1d442bd85ad0d06 0x12d60b882b50736 0x10cc283c10d12c5 0xf345ed816912f6) (w 0xf6411f830b0842 0x105a2a1c39b056a 0x70c03582cd12b6 0x218c0ab81970332)) (q (w 0xf042f985f70bd2 0x27ac1ec8169078e 0xad45ed83cf0cb6 0x8fc1cd8421079a) (w 0x105e0b885430616 0x240c11d8a9f058d 0x16f611f84cf0a6a 0x16f42818ac70a41))) (q (q (w 0xeac01786a70926 0x22c19d896312c2 0x1ebc2db87b1082e 0x21d43d08751096a) (w 0xad40b8854302d2 0xc2c1cd8421079a 0xb045b482f0805f 0x55c4db88f10a72)) (q (w 0x1a6c428839d0332 0xf642a187a7005e 0xad40b483c102e2 0xe6c1858421079a) (w 0x1054373402f847e 0x108418589c7143e 0x273c1b58acc856b 0x65c02784dd0bde)))) (q (q (q (w 0x108422f823f0336 0x9e415a81690202 0x9e601789d31372 0x10f42d68b2f0bdd) (w 0x40442d8197073e 0x5a4017830b08be 0x10ca15ac2790842 0x5c3b588ad07b2)) (q (w 0xbc3a88985056a 0x9e41e6823f02d2 0xbe0b8830b0842 0x26ec15541698bf2) (w 0x18042fd87fe82e3 0x94612887c4847f 0x9e6396883b0eb5 0x1ff215ac02f19ed))) (q (q (w 0x1972185c5fb0bfa 0xbc40b818d00e2 0x296a1cdc02f1476 0x3044365439d805e) (w 0x23021cfccc90d0e 0xbc54b43d99056 0x1086017881c882f 0x2b7a25ac02f0979)) (q (w 0x38c4ac452190d2 0xc44189849a8a87 0x16f61c08a6a8937 0x17a61c08387131d) (w 0x132a2f7ca890ae5 0xbc61445f387b6 0x17e662886428bef 0xd6e1c0838906b5)))))) (q (q (q (q (q (w 0x2012344caa10d95 0xbc25f46e7847e 0x120e0178482897f 0xbc3da8b630979) (w 0x6260178188897b 0x1bee06980fb025d 0x521cec5db0739 0x38c0c445db8342)) (q (w 0xc2e18586e68e27 0x1b9e35289ab0d89 0x1d4633281db0ca5 0x29c20c5c02f0315) (w 0xbc24047e79092 0x20260a8885c8903 0x1d0a40bc2a50655 0x1f5240ec7eb03b6))) (q (q (w 0x195240fcc9d13b6 0x1f40c5484180e2 0x21464de89c4909b 0x2922435ca090ca5) (w 0x25fc3ce48758466 0x636017818c911b 0x63a260c02f0981 0xbc242418f805e)) (q (w 0x12ee01784ba890b 0x10b2215c02f0855 0xbc214442d805e 0x121e01784868853) (w 0xe5a1cac02f0729 0xbc1cc4397805e 0xd9601783648733 0x31ea447c02f1415)))) (q (q (q (w 0xbc00c48ab805e 0x7e017801e8033 0x2aca451c02f1145 0xbc31648db805e) (w 0x240e0178b968c5b 0x298a482c02f1441 0xbc2c24909805e 0x1076017841c8b0b)) (q (w 0x208a23ec02f08f9 0xbc45e4823805e 0x245e0178c84917b 0x3392067c02f019d) (w 0xbc51f491d805e 0x1bce01786f2925f 0x31624a3c02f19b9 0xbc24f494d805e))) (q (q (w 0xbe0178098893f 0x2aaa04cc5ff1005 0xf342ba89e706fa 0x256e236885886fb) (w 0x259e3ef830910b1 0xf344ca85c30b35 0x166c4b389808b37 0x169c2d2895b13ce)) (q (w 0x166e1e687810fbe 0x13244ca83871605 0x256e3c087df0996 0x24c44b3cc73133d) (w 0x1fb4258894492ff 0x166c3cd85b90b4a 0x624c9c95b075a 0x19ac4c989a180e6))))) (q (q (q (q (w 0x1e6c2f5895b07be 0x9f435f459b8b36 0x124c20b427d981e 0x256e074842a882f) (w 0xe624c9c361082d 0x168c2cd49a5864e 0x7bc2a685788b37 0xe561ae83948a9b)) (q (w 0x132c1fc856f0b8d 0x26b6193895a8af3 0x1b9a4d8c3270855 0x1e2c3cf878d07da) (w 0x6244ac8c0c8dcf 0x26ce037818c92b3 0x2e524dbcc350cb5 0x17f4385415b82b6))) (q (q (w 0xa9c15189b9991a 0x26fe09e87c0937b 0x1f024e1c31f072d 0x42431149cb891e) (w 0x2736211819b021a 0x6324e9c2af0995 0x1b524edc06f0352 0x2e431049e385c6)) (q (w 0x272c40140b98806 0x65c0a686228c43 0x188a0c9c193171e 0x5a24e5c08300fe) (w 0x158c0b449e58aae 0x12ea4f5c79b13d3 0x1fb225dc603088e 0x11ac113883b0b4a)))) (q (q (q (w 0x1ebc31084bb1002 0x1a4407f81010e8a 0x2240d8872719ce 0x3144211866b00d6) (w 0x3f407b86229417 0x31241d68c149427 0x1e6c30288230fda 0x33144b34a17894e)) (q (w 0x185c3fd8a171002 0x1d8416f8ca50d22 0x267a4b3c19902a2 0xb6c0b7897192e2) (w 0x8c3108967142f 0x19ac4e586230332 0x282c50986910362 0x5e404d82f28c43))) (q (q (w 0x32942ff816892cf 0xb944b382d91006 0x260c3cd87270ac6 0x41c06087450332) (w 0x6c433586210176 0x41e5058a130d22 0x188611b8a591529 0xb7c4b3c60513c9)) (q (w 0x1fec4b387269417 0x32d43b082df0c42 0x6643e081590096 0x1a443358a1300fe) (w 0x41c35a81ad035e 0x259e118899e820f 0x25c609180d712e1 0x282e11b8a0b0ff5))))))) (q (q (q (q (q (q (w 0x29c01c81291585 0x1d8465287271416 0x1f7c031804f02aa 0x267a031c66b0d22) (w 0x129c3cd4a0b8542 0xa8446c81629443 0x282a0b1c231133e 0x58c1768a0b854a)) (q (w 0x188c0148023142e 0x19ac34880c100c6 0x282c17a40638d6a 0x1ad425b80648183) (w 0xb6c5c6817d081a 0x8c4051899f01ae 0x19635a8a0b0182 0xb6c4cf82311895))) (q (q (w 0x1ad4032897102f2 0x5ec239813680cb 0x25c60a5818e82c7 0x8c44cf80d715e9) (w 0x18c03280c10136 0x68c348866b0d6a 0x41c36a81a70352 0x1fec1e28a2080c7)) (q (w 0xd441eb8ca5063a 0x1d8409a80b105be 0x267c11888170072 0x1e043ef80d901ae) (w 0xe466b40659416 0x282c032812d02f2 0x306508899e80cb 0x41e50580d702e6)))) (q (q (q (w 0xe4051894b133d 0x282c0328107025a 0x6a40d1866b0d6a 0x19603181970daa) (w 0x4b401c8b0b133d 0x35c06040399416 0xe6505803902d6 0x1ad2051c8f9133d)) (q (w 0x6a40d1866b0072 0xcfa01cc06500c6 0x4d4401843f0bfe 0x200430181688183) (w 0x339c2b180c10552 0x8416f87270f36 0x1d843e08ca50116 0x5340a881930c46))) (q (q (w 0x1fea060c19b009e 0xb7c5058a95094e 0x1e6c0ab8761194a 0x6bc33580871396) (w 0x1b540cd80c10d6a 0xe603180650072 0x65c0a689cb0335 0x1b5433586b500cb)) (q (w 0x1a440d381b1035a 0xbd201cc0630072 0x306586806392ce 0x26e04d82eb02f1) (w 0xf7c11581770161 0x1fec2108760820f 0x200c0fa810705b2 0x26c17989bb133e))))) (q (q (q (q (w 0x1c9c3cd80bb0ac6 0x3040c880871396 0x4d63008168820f 0x1fec39381738aae) (w 0xb7c50b88010c2e 0x1d84652802316d2 0x66441689610c46 0x314403280c1020e)) (q (w 0xe43e887df0daa 0xba403e818e80cb 0x22e44f287268183 0x194300802f1622) (w 0x5fc63189951002 0x1f7c3c080390fa2 0x2bc1ac81e4820f 0x41c3fd823707be))) (q (q (w 0x5fc63189951322 0x1f7c3c080390fa2 0x64e15784c8820f 0xbca19fc23707be) (w 0x63a0bbc0b102ee 0x9bc04d83c58272 0xd640bb8231133e 0x1ebc07281e50992)) (q (w 0x1ac0328b110d22 0x1fec300802f020e 0x26544008991067e 0xe43e8817f18c6) (w 0x5ea04dc7df0f02 0x2742398411078a 0x41c035809b07aa 0x2c4434887af01ca)))) (q (q (q (w 0xcfc3fd8601005e 0x318c4ca88011322 0x1f443ef878102fe 0x1fea04dc0650072) (w 0x2c4445c8801026a 0x20043fd8601005e 0x26541e7879b0aaa 0xe43e8817f18c6)) (q (w 0x2763fd87df0f02 0x5dc1188b0d133d 0x2740f284c906b2 0x26444ca833f0136) (w 0x1f7c0bf806518c6 0x19601c87d10f02 0x214416c85f70ec1 0x159411f88b9005e))) (q (q (w 0x1f7c3c082b11002 0x26e01c87d100ca 0x17d404ec5570031 0x24aa04dc09b01cb) (w 0x180401787451076 0x273422e806b1002 0x69436a80390fa2 0x19ac393822f0d22)) (q (w 0x32940b4410780ca 0x11e430084111276 0x1a440d286d51002 0xd443ef878108e6) (w 0x19433580e50136 0x14f43fa4135820e 0x5443b08bf31246 0xe0c1c2895501b6)))))) (q (w 0x265423383d306f2 0x69436a80390fa2 0x1e0404d84730d22 0x19ac393822f0fbe) (w 0xdb80ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,117660227911766),(12,507950),(14,1094504467595583690),(15,98531217830747915955060808),(18,6973684503214254375056),(21,6973707030560253272199),(23,16644497536),(25,12550848575),(28,133048558166049),(30,53198934853679317580349574),(33,10048938883754731715258243558865563937642545037318),(42,10603716638),(45,557139818393957665187208216715),(46,136128234229114510654125435729395507666950),(47,6789163014883785252999),(49,1089972276974198898),(50,8928931280389535580193),(51,8117486230120816607376),(54,9187505493131415617730),(64,1085496716705276043),(74,6715263404610951700495),(75,12550865077),(76,133049564938337),(77,73147686639368440275410977),(78,7584211006),(79,1085491217536639129),(80,114910240563337),(81,599218596243343325744944259186),(84,62871522033746114272919691),(90,122406174417886809864421391),(91,282270278373146871828672757766),(92,16617236416925606785221221818539524102),(96,355810211166109718),(103,8486020236247892090902),(104,1008910232930467870),(106,815238954265763984),(109,616567287582800138666811203617),(112,927828944480239750),(114,925807),(124,74962034905761082764812440),(129,711652313672663073),(131,599228571172645247091043344417),(133,711654513233231905),(135,824246153117778006),(137,963870386419859607),(139,1062978719843991756),(143,1008923972597653593),(149,66498926812511039862808716),(154,5030636810274647065534570128982049),(159,1121528814205788361),(164,1002758937318736161087940681743),(173,8412557569709195903132),(174,102265185861787),(175,8412728724089973891266),(177,37887237383853617200278203406392328328),(179,6862873421734660751393),(180,70376932360254),(182,121508115734677),(184,9150418326558371807384),(185,549505682576490543),(191,123708816728209),(196,279240771163602966),(197,279240771163602958),(198,279240771163570190),(199,279240221072211982),(201,8892344072755134087344),(202,716158662683549838),(206,932332544376094855),(218,80273610948643),(223,100066833784966),(224,873792345753075846),(225,873796744135131270),(226,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873797843311214726),(233,13087703208),(239,74959230550247482564509726),(240,117661972979858),(241,9150512881256066572303),(242,9150598488137800417432),(246,4169428079254035374094),(255,2170465435547780508135207559380998),(258,1049409090042626104),(259,10994736881380184383498),(261,12483649674),(262,15704875146),(263,128655344099466),(265,549472143847866394),(267,4169428079254035619857),(268,4612231017210325721117),(277,132506252443793),(282,1085494517682217105),(288,2287662007757119340563),(291,1094506661450473502),(292,684600475714789463),(295,129207784521837),(296,85770228949019),(298,851282596369686674),(299,1089973376620331187),(300,1089971177462849682),(301,9150269675880737071126),(309,297140974714950986839901093940),(312,2028466291749516073564784185065478),(316,69520097636323618739052558),(318,963870386419859479),(323,12282306705),(343,8892326058356624605360),(344,9187505493131415535773),(346,702593979610554390),(347,9003105606939358675099),(348,247607957310063223079140941863),(349,549471593488007194),(350,8006404891980710993951),(353,614090803336724210853124178064),(361,117660361891926),(367,516155),(368,8154023897061214609437),(369,409860003831472142),(380,262473514573395310948597170186),(387,119309226336310),(388,1026942225639629000),(389,16644964481),(401,842274296663621662),(402,6789199049178161004692),(405,102816686669981),(407,12027736546106405347334),(408,118208171483271),(410,1085481323139948679),(414,1035941177416278150),(419,1085495068646301872),(429,8597178146578054185105),(431,4612194978517701885969),(434,563016481593212990),(437,113263389532298),(438,1053956125748215946),(441,309521584070648515997811310680),(446,4888640139939974756698420328022192),(455,8265069165717538734161),(457,3948067152569081397327),(458,914291202865094670),(459,495439944778039310),(460,495439394686681102),(461,510087516549130302358051610646),(462,414381199000559647),(463,1008893188151312417),(471,222108463186019),(473,873801694353547418),(477,1094503916161794094),(484,563016481593065532),(485,8412670175645416308881),(489,75264044999737504878420162),(492,67706487482974628923842591),(494,9187505493132220924098),(500,102265051635847),(501,103366643851434),(504,8892389116998885998797),(505,12470404365078758055954),(506,100063947743286),(507,133055269994707),(508,134706416558269),(509,133055135768722),(510,133055269986450),(519,3579064714900315496473),(521,1080980472493310064),(523,562999986166915101),(526,2596388617443686728443721152725023),(527,129207784546474),(528,68727060938811),(529,87421711663243),(531,463919145969926223),(532,48384350765078),(533,48384350666774),(534,47834259308566),(535,14832705692),(537,8855495607955443761286),(552,1058460275534192779),(555,119311374639250),(556,8412692696941886718105),(560,9187505488733100589209),(562,136901412306998),(565,16711549081),(569,1026942225639678146),(571,1117015867454570648),(573,100067639099446),(574,316941969865882273801390252057),(576,549489738181656650),(577,549489738181656602),(578,549489738181591066),(579,549489187821797402),(589,15034196169),(590,15034196124),(591,316950433269082905423695798354),(593,4243188036150737166358),(594,614080524921291509471438888992),(595,549501283456376894),(596,3579078210303484485654),(597,4501523517975896342554),(598,129207784169611),(599,579412160151487522004661559322),(600,463918595744325646),(601,8486213928416270622745),(602,576514084792107040),(605,544988887400505424),(606,74961665642069548990152736),(607,576514084792041504),(608,576514084523606048),(617,194620672491619),(618,1026924630164873355),(619,194621209395299),(620,851243555451494426),(621,75264524628598619060584605),(622,1859799),(623,16242262243),(631,136355885326525),(633,34760676079559146520371279),(635,3837386685927263756335),(643,118211392823431),(644,1121528814205984976),(645,1049465171377447046),(646,6715331001493094449206),(647,8744783633163631526082),(651,9187564041576979701936),(653,1117024664621465768),(654,1080992019110232232),(655,1117020816129196200),(656,72846193360510446021918877),(658,3800421136337515962385),(660,16107626607),(661,47153715432770366409023521),(662,73450951463264434129584322),(673,3357573164031870754841),(674,2535581007851665260734022372622370),(675,9150593984536695742522),(676,8892393618398818992328),(678,72846414752964527391187113),(679,9150593984536293736537),(684,128658297176175),(691,1058459725644046478),(700,5050919227134362721644771410378929),(702,106994436563929452900040786),(706,563013182924111934),(708,576519582283063358),(712,126454441304094),(714,15033663581),(716,15101141148),(717,1121528813466951794),(719,596757225045801650684908077250),(720,711649014735487006),(733,1040418383730794526),(734,132505983885488),(735,118208171556999),(736,57128607994349595879719047),(744,16242262139),(748,1053965470590263392),(749,44131105699797611298676765),(752,131956832059503),(756,74962293182703810289180872),(759,132506990280873),(761,123709555286161),(763,70376932360251),(764,70728027219216661935603818),(771,14351864145614343323654),(772,8486466158039661658246),(773,14315123789751604543522),(774,14942159955973048975366),(775,15089733908562725388294),(776,4464630033127280664598),(777,3318049),(778,3187015),(779,16174776465),(780,87421510426771),(782,6715177846115918069792),(783,1035908187906162790),(784,8892019777293851410572),(785,1089951383434608754),(786,4722803379867624931353),(787,16711549097),(788,1080944184179867760),(790,576523981403512894),(791,1058460275534569670),(792,114363102224523),(794,702641815480746012),(797,963872037365252182),(798,1089975025887764626),(799,8892357580805304344770),(800,1116972981198831736),(801,1053922586415644778),(802,391843406298734618),(805,9150666047630171045977),(807,15705358563),(808,123709555024025),(827,684627416971264024),(836,67705675578503866731462686),(845,2040035),(854,711654511353274393),(861,1859767),(877,8855401009271242760281),(878,16242229475),(880,12416393279),(882,102266662355002),(883,7896134291942814933070),(884,414381198463688735),(885,927821796849270862),(886,117660160811094),(887,599210131844018523490386542652),(889,16174735406),(891,129207784038539),(893,7969961800084342595720),(894,563003285842886688),(895,396364600662482975),(896,123708951339206),(898,4243165518152532975642),(899,15101239507),(900,8855148809893817745441),(901,12080971900),(903,1080987065535692849),(905,2287643980713756409881),(906,828754701017391134),(908,9150670556728430821544),(910,10604208158),(911,1035951073422860384),(912,1008893188419747873),(913,131957100691567),(914,644073574545883183),(916,557138306461838821665126088838),(917,8264843959342521901081),(936,8486322008206566809616),(940,837769598330011711),(948,1917051),(950,132506252288153),(956,7379494858986439647366),(1011,73450877491616360816525446),(1027,1008885488952279089),(1028,968376734893449369),(1029,549472143847866410),(1030,113813011112078),(1031,16108011631),(1032,3800470679781707800623),(1033,9150621011627119288416),(1034,9150621011629736509529),(1036,8671005660219488985293),(1037,8264979067335235330075),(1038,8855473083357954695207),(1039,16107962497),(1040,1035930175721955355),(1041,576527830096863294),(1042,616566986015765833424005963970),(1043,33249260347934903160397866),(1044,6309281903255759478822),(1045,6198795138680744058911),(1046,10671513742),(1047,846779546229530771),(1048,87421443227783),(1049,1085496168560730313),(1050,113810125070475),(1051,15704998011),(1052,1116996623987441784),(1053,463901001410535438),(1054,56524071171448703609356424),(1055,517963990832963654),(1056,6862837357200896417807),(1057,70730646769417284110114830),(1058,1080977169931051089),(1059,7637848342013284106256),(1060,8965991420966902775942),(1061,4058765631409378418702),(1062,2914864812663677116442),(1063,1058470171206344843),(1064,9150666027836814590096),(1065,1085497268139466959),(1066,73146911988722182323912850),(1067,123709018415257),(1068,132506252411087),(1069,118208171548814),(1070,118208171557017),(1071,6309281903255759478798),(1072,716157013415608374),(1073,963850593868234838),(1074,7969961829221803409543),(1075,16174743721),(1076,132506252411081),(1077,450653698544249363225538453530),(1078,1523835),(1079,80273610948698),(1080,707150362641645626),(1081,517946396499173414),(1082,1085492866602901675),(1083,80273610948732),(1084,1008886590141939808),(1085,837749804301860922),(1086,102266930888860),(1087,4501528034770401583191),(1088,1040449725382910154),(1089,74962293200719307437859016),(1090,67705712620638843091812430),(1091,102816283861146),(1092,55616786497414924738887814),(1093,16710811702),(1094,1117025762320228430),(1095,265729972281516054),(1096,129207784136843),(1097,8928926776787827171359),(1098,819735405792378934),(1099,824246153252077704),(1100,9150593984536427307062),(1101,4169243410226689130510),(1102,113810125045899),(1103,113812004135051),(1104,12416393340),(1105,414381199000559645),(1106,117659825143894),(1107,14315123807345938333762),(1108,1094504467595583674),(1109,70376462598203),(1110,102815008759955),(1111,8053899350),(1112,2028466291749516073565333873770506),(1113,842260551895662682),(1114,102816283877533),(1115,12282405021),(1116,1982587),(1117,86870076629022),(1118,4501523518525920698394),(1119,16644833409),(1120,123157383282784),(1121,121508719665298),(1122,599233708037462934546846965791),(1123,1035945575462789254),(1124,68917073707744516361486534),(1125,4722929499351238410332),(1126,995414277253963912),(1127,1013410532143865992),(1128,12483543103),(1129,954867036932235413),(1130,1035941174596984862),(1131,1035891143059628115),(1132,102816686415900),(1133,68727060914238),(1134,129758144512186),(1135,100065759191064),(1136,1008892084880662555),(1137,9150670557827942449320),(1138,680106771759169623),(1139,1089975026223218802),(1140,16108044399),(1141,131953610055734),(1142,128657893744736),(1143,1008910231655391328),(1144,16108069073),(1145,927828394320977935),(1146,3210012722792375828505),(1147,1040445877024571527),(1149,222109000089699),(1150,8412728721890614984857),(1151,1116979576859156510),(1152,517946946456313882),(1153,544988887132012576),(1154,579418204780378410877723262990),(1155,1085496165473321129),(1156,576529479162880062),(1157,126457662529583),(1158,118761685803158),(1159,1035927975893524519),(1160,98967322066972),(1161,8929066404872709161106),(1162,563013731606028348),(1163,576527829425438767),(1164,968387732895285383),(1165,8855279415932480438384),(1166,56220363553622502542663702),(1167,102815008735379),(1168,103916332589212),(1169,12483649695),(1170,579403090403642558215566393375),(1171,113812742193233),(1172,15906717900),(1174,7651246166),(1175,4722929486155286315037),(1176,16712081577),(1177,102816753819802),(1178,4243030392569378160662),(1179,34760417622455389121798166),(1180,3947882487389488463886),(1181,990894733030301844),(1182,12416393270),(1183,2028404386284037923462673126735878),(1184,12215107647),(1185,355810211233259542),(1186,8053997654),(1187,62266542610543404246097942),(1188,7651115062),(1190,39881018436209064592321521976013946942),(1191,936862532081139847),(1192,4501523500931586908202),(1193,4464503913093844484121),(1194,8929151952371149299727),(1195,1117021362931564587),(1196,56220806406092907102855190),(1197,396364600662482969),(1198,3800308533151081553942),(1199,581900130447714822408081891462),(1200,102815008792718),(1201,113810125013127),(1202,33249260347934903093248014),(1204,252231819058208793),(1205,68916704763853643288092819),(1206,517946396499173398),(1207,8486511180284925698087),(1208,3357586677029708939278),(1209,1049453076279795854),(1210,15101239504),(1211,1085497268072218825),(1212,1094487969752801310),(1213,118210050646163),(1214,1058449279075721355),(1215,1121529364296736882),(1216,1085491220020134095),(1217,113810125045905),(1218,113810125037703),(1219,8892357587952868016281),(1220,544999334170386488),(1221,8412710712439907877058),(1222,102815008792726),(1223,74962293209726508034818248),(1224,8412728726839155589314),(1225,4612167953620597694493),(1226,9187505493132019597506),(1227,131957167767722),(1228,4612235524110098907218),(1229,8412728725739174199490),(1230,4612231007314720849945),(1231,133052987932786),(1232,43434870185999),(1233,33248374904215516744073233),(1234,4058747614811778531342),(1235,4280162589091381600311),(1236,833200019615399958),(1237,562999986703556637),(1238,3800425643785434095641),(1239,1116946039942357079),(1240,463919145969901590),(1241,2287607951916737413137),(1242,1085491219147604166),(1243,7895918111459421577231),(1244,131953476305025),(1245,1482928),(1246,136905305301121),(1247,1089933784067055643),(1248,995412079573180603),(1249,896276804355612686),(1250,1116996073896181912),(1251,8892357587952331268290),(1252,87421510361227),(1255,15101264077),(1256,1117016417008984216),(1257,8892344074954157342896),(1258,72543149884003947343372326),(1259,15101296841),(1260,8634008583232654786698),(1261,3578947599317153792017),(1262,12080971866),(1263,1121528812259319953),(1264,86867928915998),(1265,73145841771272746547019790),(1266,576527830096527407),(1267,69521130771167260737863874),(1268,576527827814826031),(1269,73147612721771263568625711),(1270,1053956675907190982),(1271,131953878589552),(1272,3357699268669660700697),(1273,123709823754385),(1274,563010433071145022),(1275,614090803520939407124495532062),(1276,2028466290842674116885172300431366),(1277,132506990739625),(1278,1121528813870252208),(1279,8412728728487684751513),(1280,16175112400),(1281,102265185591326),(1282,8412728726838417309849),(1283,8892384613399460028624),(1284,2914864804417272758289),(1285,133053323354226),(1286,3948017612972643278877),(1287,896316391606640786),(1289,8928940288138948984946),(1290,114363102093451),(1292,900821639964467334),(1293,102816686710960),(1294,936862535235395729),(1295,8892357587952868188354),(1298,4169428084752130891790),(1299,265742617940377622),(1300,125356406628520),(1301,968361341193633816),(1302,391843406298734606),(1303,111611101716619),(1304,73148276912643758413807648),(1306,12349415569),(1307,6899798441129537486876),(1308,4766935778193287541307972288839874),(1310,1094478076094881962),(1312,252231819058208790),(1313,114363102478471),(1314,12080971822),(1315,1085496717980852429),(1316,125356406562984),(1317,8892357587952868163778),(1318,896269658066968598),(1319,12550865053),(1320,117570471193471488694116358),(1321,846779545692659851),(1322,594281947880267333963476230187),(1323,113812742332555),(1326,562999985160208413),(1327,7896048723000072126550),(1328,4501442453732627988506),(1330,4243215057748501389391),(1331,990879339733221515),(1332,837749804301860987),(1334,7896026202252887867535),(1335,15704875163),(1336,1053945129088532618),(1337,100067437764751),(1338,131955220668463),(1339,819723858168487990),(1340,544999334170386520),(1341,83568655515672),(1342,15704875151),(1343,4722911482202070376473),(1344,8855450582408893153424),(1345,1117015867252736089),(1346,16174776489),(1347,517963990832963606),(1349,62871669684262096637902986),(1350,16174940329),(1351,8744783628215627874498),(1352,8929233021562488823895),(1353,1058448728715903115),(1354,16174743697),(1356,936862535436583047),(1357,3357699267022003896351),(1358,9150427321111833264248),(1359,851249057170874460),(1361,67077927485475),(1362,851272699154243614),(1363,132506252443855),(1364,69521130771167260804972683),(1365,579425459516329135913662243016),(1367,544983389170819097),(1368,123615100291544634567647238),(1370,12617908281),(1371,1085496168627699915),(1372,8634112134683976319087),(1373,16443179189),(1376,132506990731433),(1378,1491007),(1380,698105774689484831),(1381,29922832695026112912244742),(1383,12617965721),(1387,7416487435122425118868),(1388,132506722107537),(1390,8486479672687237652682),(1391,8412728729037172129949),(1392,8929070911221921120426),(1393,133055269265494),(1395,544999333096521784),(1396,123709823770769),(1397,4243161012903637934105),(1398,8412728728488221728962),(1399,73146911988722732079726738),(1400,72846193301955953345216706),(1401,1085466478122352670),(1403,6899902026121131114550),(1404,37783433386478436409335834),(1405,113810125013137),(1406,1058470171071824010),(1407,8892344068353730928655),(1408,126456051916854),(1410,11812544665),(1411,11342651537),(1412,12617949337),(1413,12147990681),(1414,12349513885),(1415,851280396406726710),(1417,851283146125410358),(1418,103366643761299),(1419,55011991501157942717718582),(1420,66498447057536491931697290),(1421,481935743771074586),(1422,62871780391747587306209334),(1423,132507057660085),(1424,711654512695975969),(1425,4280162600086766542898),(1426,136901614092318),(1427,67707778714526292569571424),(1428,4612231017210728341529),(1429,1058470170803519626),(1430,2914864813214439653390),(1431,133055739748507),(1432,8855274904080005603375),(1433,72543814313632103021019278),(1435,33248374904215516744040465),(1436,4722929486155488034848),(1437,716156463526002742),(1438,963870386017198219),(1439,98967322083358),(1441,68917073748277462763585693),(1442,68917073748281311054282909),(1444,132506856521904),(1445,127004197142558),(1446,1040445877024710791),(1447,8412728721340187795601),(1448,963853891463290969),(1449,102816753819818),(1450,136905372811433),(1451,684626314707836961),(1452,10469777501),(1453,8264857502583775559738),(1454,133053121708095),(1455,16711647385),(1456,136904902647914),(1458,9187564041576979857602),(1459,4612231017210392829981),(1461,118208171581587),(1462,1013422628717961364),(1463,136901748301977),(1465,1085467577835462710),(1466,819754100107386934),(1467,68917073743778261719703746),(1469,1089950282781990928),(1471,1085495068377850032),(1473,968354193495605311),(1475,123709555376284),(1476,117659958689855),(1477,562982392370028573),(1479,87421443252359),(1481,136351522816120),(1484,4722803382617142657056),(1485,15772459214),(1486,83570467921944),(1487,15772459194),(1488,16175112368),(1489,1035941172315086919),(1492,8671005660219421343883),(1493,8412728726838685819080),(1498,100615985512601),(1499,8929233055646141317142),(1500,1089988765688963158),(1501,1085496168627699853),(1503,130302598029450),(1504,68917073748281861346967709),(1505,13960339651),(1506,12617965749),(1507,12550856885),(1510,1117025760575815797),(1511,15235186856),(1513,1090003059340124272),(1516,842270998262947987),(1519,98967322034200),(1520,128654941421674),(1521,4464630029828476837910),(1522,8855148803289835233310),(1524,113261778632782),(1525,8486430115490425069607),(1526,549472143847800858),(1527,128658296397871),(1528,85765866643483),(1529,481917598943272974),(1531,86869069840414),(1532,4243188036150669549590),(1534,128655343706227),(1535,963853886832238615),(1536,8633913996085943459883),(1537,8264843986837359870045),(1538,47153494062834282639663137),(1539,702645114417979425),(1540,711654509138894875),(1548,126455918166118),(1549,9150620988537844391975),(1550,1085495067438088337),(1552,36573806464468972835561497),(1553,87421510344839),(1557,128656685785135),(1558,8302030247994227081244),(1560,963870381855465495),(1563,73147907869675892494745656),(1564,64683398121143515860746326),(1565,106665178554525),(1566,117655999504470),(1567,386280816944244037240253308944),(1568,4612231007314721300512),(1569,132506722099345),(1571,87421711753363),(1574,14362304598),(1576,87421711687819),(1577,599227661047023988480561299506),(1578,117570471175457090184601610),(1579,1085497267669303441),(1581,1085496716705767594),(1582,6863008500583537827867),(1583,123709555335313),(1584,68917073725759463754014865),(1585,8412728726287990104209),(1586,8412728714190879137937),(1587,977344347165614102),(1589,12483690652),(1590,963874235381686358),(1593,16711590045),(1594,995412625906122888),(1595,68917073730263064254103705),(1596,16308289622),(1598,8412728728487013326993),(1599,1094478076094881946),(1600,16711647413),(1601,1121513967577268310),(1604,16107135088),(1606,131953476305008),(1607,128649974784093),(1608,34760565381070958293868591),(1609,3579078225698190778397),(1610,1049464069583937707),(1613,6862837367096501084191),(1616,131953543487632),(1617,62266542610543404178956303),(1618,16241868923),(1619,9664684048),(1620,126452226809958),(1623,15368953979),(1624,12214820918),(1625,3579078210303417303057),(1627,102264782938136),(1628,102266796204086),(1629,711654513232846881),(1630,7895891089862395871265),(1631,98967321968656),(1632,6641584557044945133601),(1634,16711491729),(1637,16174735529),(1638,8486186877131357364311),(1639,7600761203479598972961),(1641,8855139800492855271457),(1642,846779545692659869),(1644,4612194978517702271008),(1645,103915124400218),(1647,70729023113682817101586454),(1648,102262903136283),(1652,1053944575707963435),(1654,98967321796723),(1655,132506856513705),(1656,69518990574998207399870495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104416f893b0ec1 0x41c06d8479026a 0x1f7c04d847306a2 0x19ac0d286d50f02) (w 0x27a204dc69100ca 0x22e42fd801905be 0x1e6c3b082df1006 0x132420883cd1276)) (q (w 0x20043c087df1496 0x1f4404d87fb12fe 0x19ac0d286d50072 0xaba06dc69100ca) (w 0x17ec4f541078466 0x295c311413585ca 0x3543938135066a 0xbc3a28107133e))) (q (q (w 0x200c45c834b0bf6 0x200406d84c315be 0x1f7c04d87fb12fe 0x1b5401c87d10f02) (w 0x1a44032866b034a 0x17f445c816880cb 0x26e3cd85551006 0xcc06dc5a9005d)) (q (w 0x26e04d82df0ec2 0x200c1e387fb0bfa 0x131c2658adf0a42 0x1f443c087df00ca) (w 0x17f440140658072 0x4d45a7809a826b 0xe43e887810fbe 0x6ac33588930daa)))) (q (q (q (w 0x26e34880650d6a 0x26ec2658107133d 0x1fec11b83df0456 0x1ad40d5866b0136) (w 0x1f443c0869100ca 0xae411140658072 0x25542b1821317da 0x26e3bf87dd0f36)) (q (w 0xec0448a130259 0x50404d8985074e 0xb3c13988e70ec2 0x1c9c0d086d505e2) (w 0x8cc3358a0b133e 0x2d742ba8227046e 0x200c2fd802f0e8a 0xe1c35a87c11172))) (q (q (w 0x281456f83091002 0x1f7c26584c908e2 0xe43e8876d0f02 0x3f4394417780ca) (w 0x1944505823f8262 0x105435a81a10daa 0x19ac23484c715be 0x1db40bb83df138e)) (q (w 0xe43e887810fbe 0x5b4097417780ca 0x564549416d898e 0x49c24c8a66866b) (w 0x328432882dd140a 0x71a19fc9c90472 0xa0c0d982950c26 0x8e40fe82b90122))))) (q (q (q (q (w 0x1c0c3bf87dd0e4e 0xe45f68213047a 0x1d1406f81830236 0x22e40bb80ff16ba) (w 0x53c43e81cd00ca 0xcd43b0833f0272 0xb3c17a87810fbe 0x282c17880f70c7a)) (q (w 0x5dc07f80390fa2 0x1fd20d9c0651426 0x2d7440181b311b6 0x5dc3fd806501fe) (w 0x29411f40ff9002 0x132c32888cd1186 0x3dc07f8471098e 0x19450582f105ea))) (q (q (w 0x233207fc0390fa2 0x131c26586510142 0x4b401087788367 0x4b211cc99f04e6) (w 0x8e40e681f111a6 0x65c0d9846f08d2 0xbd417880ff0336 0x19401c87d11416)) (q (w 0x26c0a587c081ff 0x329426487450782 0x293c0ba802f0ec2 0x200417486b50c02) (w 0x2814393812d0342 0x19440f8866b08e2 0x1943c087df0462 0x3fc36a81770ff6)))) (q (q (q (w 0xbc416782f5044e 0x188a0d9c0390fa2 0x2fb406581fb00b6 0x31f401a83f702ba) (w 0x11bc234866b0472 0x4ec0d0845f140a 0x1ad46528131025a 0xb6c13482730ec2)) (q (w 0xb3c0d9899f11ce 0x1e043ef82f505e2 0x1b5403280390fa2 0x16e0328a0b01fe) (w 0x2812065ca0b00c9 0x1f43cd8c5f0ace 0x4ec0c788c500d6 0x239c17487611006))) (q (q (w 0x68433582310e4e 0x1943c087df0d6a 0x16c06f80ff0daa 0x1f4406582f505e2) (w 0x4e404d40ff8072 0x13241e0838502c6 0x1c9c01784990e8a 0x17f42388a05024e)) (q (w 0x200c16f865103e2 0x2c2c3b08ca5133e 0xb3c07f8c65149e 0x32c17a82f1044e) (w 0x1f443c087df00b6 0x5dc3fd80650072 0x16e2aa81688073 0x1eba032c9c30879)))))) (q (q (q (q (q (w 0xeb4262409b8b62 0x3fe1f6842c8197 0x120209dc9d90755 0x3a45f1415d87da) (w 0x5de2e9816882c7 0x6020d9c4931179 0xdec1b542399776 0xae62f38396847f)) (q (w 0xe9c055804d177d 0xc742848818809b 0x2b82055c13f0c7e 0x1a6c29c413f96a6) (w 0xd46121875e867f 0x2bba1cbc5e5090d 0x13ca1e2c00b00b2 0x1bc0c543d58bce))) (q (q (w 0x9e6421827887af 0xad615a89590ea5 0xfde29b8379022d 0x1e7a208cca90fe1) (w 0xe4421644c58bfa 0x15d21c8c487031e 0x26dc0c544f387a2 0x2c2434145098d8e)) (q (w 0x17ec01745658356 0x1ecc17a829f0f62 0x132a14fc017046e 0x1e8c1ef822b020e) (w 0x1a9c1528683035a 0x26ec17a82d9114a 0xa7c3b582370c2e 0xf7c4e9822a820f)))) (q (q (q (w 0x17f4445802e853f 0x5c13bc2770f66 0x22922e9c1070f5a 0x184e2e98287178e) (w 0x155c31fc9090f41 0x1eb43d987b10c02 0xa8c38b8033020e 0x174c16b861305e2)) (q (w 0x1c5c53a863e8e07 0x184c0198199010e 0x41c3d687b10c02 0x189c0cf86c70f66) (w 0x1a0c17982d90d4e 0x229411882f5054a 0x29a083c5d30e06 0x55c03488630106))) (q (q (w 0x1b1c4e8810702b2 0x1a0c0d6819f0f46 0xb6415281f50d4e 0x8c431382f305ea) (w 0x41e2e98703114a 0x6a436381951871 0x32f432d81af0d4e 0xb2a0cac1070f46)) (q (w 0x2ed400b85d385b2 0x654431804f00a2 0x1a9c0d486c7188e 0x1e8c65e865b035e) (w 0x5ac5674195820e 0x5440108017112e 0x65407e81970336 0x32f40d486a70d8e))))) (q (q (q (q (w 0x41c32d87a3035e 0xb640958a4e832b 0x1eb4300802f002e 0x1ec42648a4b070a) (w 0x11c42348a05185a 0x5940ca87a70ed6 0x4ac32888a48257 0x1e2a095c1951616)) (q (w 0xa9402f461393d2 0x5c16982d7114a 0x3f40cd8021119e 0x4ac35381a10d8e) (w 0x4ae0ca81070cb6 0xb4e0a88c2312c1 0x5c45b863b05e1 0x1a9c0d286c705a6))) (q (q (w 0x196c09586830356 0xa6c015463b820e 0x43c0cd863b18da 0x1a9c36382d3002e) (w 0x4ac34181ab034a 0xae083865b0006 0x4ae66582770f59 0x9de2d4830b01b5)) (q (w 0x6ac3638683013e 0x4ac63686a70342 0x4ae0ca81070cb6 0x4ae09586ed05e1) (w 0x6943538cd50d8d 0xa8c3418a490356 0x41c32d87a70552 0xbc40f7812b002e)))) (q (q (q (w 0x294c431429b85e6 0xb4e00b802b115a 0x6843538a5f0595 0x271452482d30d8e) (w 0xac083865b0f4e 0xbc40f7812b002e 0x45214dc29b05e6 0x297c363819701aa)) (q (w 0x159434186a7034a 0x196c178829b0542 0x4ac00b802b020e 0x1e842e686128537) (w 0x56418581990112 0x218c38b823308e2 0x1a0c4568b050ca2 0x1ecc0d081ab0d8e))) (q (q (w 0xb6416b86a7114a 0x4ac00b80330536 0xac0ca81070cb6 0x1db456f89868057) (w 0x4ae5da8016820f 0x3f443180510ba5 0x4ac45681970332 0x2b3c14e85c08257)) (q (w 0x53400b8863021e 0x43e0958151029e 0x15da095c2a5149d 0xefc25f41958a2a) (w 0xa7616b88a48537 0x5a2169c2a305dd 0x181414d43bf8bfa 0x1ebc0bb87a08537))))))) (q (q (q (q (q (q (w 0x155c5c481688acb 0x31343d985fd0e2e 0x1eb427d85708b83 0x1ec2302c6dd0b82) (w 0xb1c2d2823b18a6 0x1b7426787af0a62 0x18ee00b8ae309be 0x2a0c32dc29715cd)) (q (w 0x12543538b0b0d06 0x184a341c5b90f46 0x4e428446a7879a 0x1e8c34184be8a13) (w 0xac5dc85fb0d4e 0x22bc1d68ae30f66 0x2e2439a863b0c0a 0x13c42e087ad0e2e))) (q (q (w 0x2b0445246058dba 0x1eb43028ae10a62 0x5c26f86dd0b82 0x2ee42fd85de89bf) (w 0x2b042d285410f62 0x5c26f82cf053a 0x1ecc36e85c10f5a 0x2e2430944df95c6)) (q (w 0x2ce43d046058e2e 0xf343d183ad0056 0x17043d686050f66 0x1592302c7af187a) (w 0x1e2c2b186139712 0x29cc1d4463b8e2e 0x257c1d346838a06 0x2c54164853302ae)))) (q (q (q (w 0x1a0c19d88630496 0x8cc452829d109e 0x15dc2b884df1886 0x1eac00b85c10f5a) (w 0x184c2b0855d0f52 0x184e31d86050e2e 0x30da341c55d02d1 0xa3428887b10a0a)) (q (w 0x184c28a829d05de 0x144600b85c10f5a 0x2d34431824b105d 0x5c49982f08d4f) (w 0x14dc1b486a70a12 0x229414e87170056 0x14442b582370a2a 0x137c302863b0c26))) (q (q (w 0x5c2e087ad1712 0x137c34187aa89bf 0x137e38b8b8915c6 0x137c3d485610ac9) (w 0x320a26fc7171712 0x17ec3d88931053a 0x5c26f87b3053b 0xb1a26fc5c10f5a)) (q (w 0x1a0a284c2c914de 0x158441345118b96 0x1ecc14e863e8a2b 0xb9400b85c10f5a) (w 0x137c63c87350ac2 0x22ec36b40178e2e 0xb7c019872c853b 0x279c1bd8aaa89bf))))) (q (q (q (q (w 0x17061bd83a28acb 0x88c1128a551661 0x263c29789e68c0b 0x1a6c27483050c9e) (w 0x16943a3461389ba 0xbc40f78a488c77 0x17fc49741ef85e6 0x193e2498b1a8c7f)) (q (w 0x2c64264838502f5 0x1a0e1a5830882f7 0x132a353c3a70752 0xe9c1d484c90d06) (w 0x132c22e830a8d07 0x2b744d687988ddb 0x16a43a185a50fd6 0x1a3c376843f0f5a))) (q (q (w 0x1df44ca837b08e2 0xc2c26484cb0fb6 0x2fb2376c7cf075a 0x124c3584703859e) (w 0x30c436447178ff2 0x14ea39ac83f0856 0xb5c58444fd89fa 0x52c3af453b82b6)) (q (w 0x82442a476b8f7e 0x11344ad4209866a 0x1d54312867c889b 0x2ae2a580aa8c4b) (w 0x17da3c5c4470969 0x3cc04d47a18aba 0x1e8e079842c8137 0x17ec3fd859b1001)))) (q (q (q (w 0xb9c02a47a78bfa 0x205e119899e8feb 0xbc204dc09b0fd9 0x99c0f7413f827e) (w 0xd644c5482785e2 0x36a1acc12d0262 0x11cc157482f8bca 0x210e4078168855f)) (q (w 0x1b3c3e581a70d15 0x21562248646909f 0x21f634a85c90d21 0xf7656f817f07b9) (w 0x1e3207fc32701fd 0x1b12067c0cf150e 0x1b2c4f086d30d12 0x21141c787ce8d13))) (q (q (w 0x21165e18766871f 0x1cca20ec48f0839 0xac2449c73919b2 0x225e398873302be) (w 0x1fd60c187f5031d 0xf0c57885010c25 0xc4418b8a4706ce 0x57c54c8a388a03)) (q (w 0x17ac06d8ac48c27 0xbfc18083aa9177 0x13162628798918b 0x2e4c467c5fb0e15) (w 0x1e9e3d3880291a7 0xc242cc88b711a5 0x280442c84c915ba 0x16cc06d88bf079a)))))) (q (q (q (q (q (w 0x236e13b85b50b52 0x236a06dc8bf01b5 0x1e7213bc2771996 0x16a401788db8bf6) (w 0x20e213bc2770f3e 0x280241cc2d7119e 0x20e45e248cf879a 0x111c3fb48f991a6)) (q (w 0x24be2768a489257 0x24ee11882a505d9 0x28da1f8c31707e1 0xc5428b494b82b2) (w 0x145617285148a2f 0xba49cc2df1271 0x2e8415749558c06 0x25665008a06855f))) (q (q (w 0x279a4adca01131d 0x2586554895f9786 0x251a48ec2e91239 0x15844b249478306) (w 0xb9e173818892cb 0x15322f4c3110bd1 0xba44d9454d83ee 0xf1602b83c485d3)) (q (w 0x11f2280c3190a01 0xbec05c447d834e 0x1cd620c87348173 0x225a104c00b0411) (w 0x17ec37748978e7a 0x184e00486128ddf 0x259e1e78087074d 0x25524bfc9bd0615)))) (q (q (q (w 0x180441145b98b72 0x2596172896492ab 0x232a2f4c3190bd1 0x22e437748cb8bf6) (w 0xa9415080068ddf 0x26562d185d09317 0x1dea4dbca7d0331 0x7ba2ebc76f0bae)) (q (w 0x2a3c1d349bd9616 0x1cc112480d901a 0xbc414c88d29387 0x19b430086689397) (w 0x1f0c2fd87c48c03 0x19bc2fd866c939b 0x27864dd88d293b3 0xa1e1858287046e))) (q (q (w 0x9dc379807313b1 0x26843004a07850e 0x9dc2f58287140e 0x234c0174287805e) (w 0x8dc4dd8ccb0c03 0x1ae450687f89343 0x1adc4c987f6940f 0x1d92503ca070bf6)) (q (w 0x1ada506c7630bf6 0x27340a082510bf6 0x1c5e38b8a0684a3 0x92503c0df031d) (w 0x281c14540258512 0x36c04f829d004a 0xa642f589a1050e 0x94446989cb04d2))))) (q (q (q (q (w 0xbc66588f9141a 0x27e38b8a0c804b 0x7942b6838d07ed 0x36c2cc80250b6a) (w 0x89c5068bf3013e 0x23e414388d31376 0x1bcc01789cd1996 0x1802012c6bb04ee)) (q (w 0x966658025116e 0xc2a04fc1a10d51 0x962d4802f004a 0x19bc3d982170fe1) (w 0x201c59b402f8bfa 0xb7c1cd40db8cbe 0x1f542e7875484ef 0xa262608bb6850f))) (q (q (w 0x11245a8848f0d09 0xa2e20c84c1097e 0xa6665d872b0d0d 0x25021cdc99d0dad) (w 0x32542b84601804a 0x107c2a583f70aea 0x1aee2e687488aeb 0x1b24365839b0db1)) (q (w 0x52c3a7439b8ce6 0x1a02379c6c50f1a 0x1e34399874f0a86 0x17343ea47178d8a) (w 0x1aec487472b8f6a 0x22e235dc41103b6 0x2c2c39048078b5a 0x259247cc39f116f)))) (q (q (q (w 0x24bc29f494180d6 0x2eac62f49a18a6e 0x272e2cc83cf12ce 0x167a503c1db0031) (w 0x5a2cfc40d08e6 0x840cd4a11804a 0x173c3374a1781fa 0x173c35c4a218caa)) (q (w 0x168c45c4a238d42 0x28de01289c49467 0xf6e15883db07b9 0x77e36a848903bd) (w 0x5fc4cd899118c1 0xf761218a5c82ff 0xefa51cc59b0539 0x5da123c6d3048e))) (q (q (w 0x17f402a86bd0aae 0x1b642d586d50d92 0x77a51dc6d30d7b 0x77e36c85ab0b4a) (w 0x1b141e685b103c9 0x6415081690ac6 0x15417882f315e6 0x8161028576947f)) (q (w 0x28fa2bbc5b1002d 0x169414e81df059e 0x256a0efc71d1476 0xbca465c8cb0a82) (w 0x20ea51dc6d7153e 0x89c465801915fe 0x1b3c24480551476 0x1b5436b86d903be)))))))) (q (q (q (q (q (q (q (w 0x19cc14b89f70d7e 0x23fc14e86d703be 0x208a465c6bf0daa 0x2bcc179482380aa) (w 0x2c1459f49f79612 0x1b4c4fb82d715e6 0x86436088cb1046 0x1a5c36c86c90e3a)) (q (w 0x1b5c0ef86cf15be 0x1b5436686c3053a 0x154c1df4823804a 0x1b6438e80550da6) (w 0xc8a1dfc1df0d9e 0x228c3608931164a 0x12242d386c707da 0x1b0c56f86970d92))) (q (q (w 0xefc41186d50d9a 0xefe46a81688647 0xefa34bc5a30645 0x15ec51c871d00aa) (w 0x256a1dfc1df0646 0xefc1e689750a1e 0x1a5c0ef86c30d9a 0x1c7436c8323048e)) (q (w 0x154c3eb41df80aa 0xefe2ed8634848f 0x2400780130d86 0x176e15082ec8a1f) (w 0xd4e1a9856f0a39 0x1a82241c13d0905 0x2fc43a9813d1812 0x3cc43587328a3b)))) (q (q (q (w 0x8cc0ca46978312 0x1f5e62e8736832b 0xad2019c0250065 0x77427c482385be) (w 0x7ba0eec5e7065a 0xb2616482cb049a 0x902196c2a3012d 0x79c27a424181de)) (q (w 0xc5c05541e783d6 0x7ae2ff85dc8157 0x13463ae84d10eb5 0x14fa435c2030a29) (w 0x2b7c26448a389ba 0x27de2b183649197 0xe644b285271021 0x81a293c3270aba))) (q (q (w 0xeb425842078c36 0x76c2b084f88c37 0x28e616b8c7e89f3 0xe7251dc2d71479) (w 0x90c591439d87da 0x123c25d4a3d8b1e 0x294e1e78974947f 0x4ba52ac4471205)) (q (w 0xd5c42c4407880e 0x1e921abc51b0a3e 0x13843db87dd10fe 0x1b4a28dc8b909ce) (w 0x1b5a3d2c66900de 0x20043e1869315d6 0x245c3f647b18f62 0xe041bd8a428fbb))))) (q (q (q (q (w 0x253e014894e90ff 0x1a52203c40b080d 0x14f2521c6850b9a 0x1fe2318c3690c62) (w 0x155c34e4a598bfe 0x31dc26345858b0a 0x6c400a469d8992 0x28ae084810d1456)) (q (w 0x132a52dc26f0301 0x82c62d4a5f88ba 0x18dc2c9857c8417 0xd8c1b0860d13f2) (w 0xd8e66687ca86c3 0x5a2bec5a50a8d 0x254c3e945938b4e 0x244a31bc7390d0e))) (q (q (w 0x140a531c0250016 0xccc4bb83a30a5e 0x316c18e83a38a26 0x256427f88c88a5f) (w 0x25d4264852f1066 0x29cc41d87ed079a 0x216426486a700d6 0x89c3c087df079a)) (q (w 0x22ec2c448338e8a 0xa6e248829a8b13 0x247a4acc02516b9 0x247e01282590186) (w 0x12d45188a911289 0xbc24a2c7d10132 0x247c16b8a3184ce 0x18f45188258923f)))) (q (q (q (w 0x63441d809a8c7b 0x1bc012874512b2 0x25a4348409b845e 0x205c17a828d1416) (w 0x943a2809b0ff6 0x7c417a409b8072 0x1c9c04d866a92d3 0x92c48f86d50476)) (q (w 0x28e50580a28137 0x38c4ac89a900c5 0x28c01287450d22 0x30c12580bf0136) (w 0x18f448f86d50476 0x111c31f4063804a 0xbc451a88e68137 0xe41eb40a39416))) (q (q (w 0x1c9c4ac80a30cd6 0xb644de82c48147 0x92c4df86b48497 0x18c05181390fbe) (w 0x284c0288a6280c7 0x20f2051c1970332 0x66c01081511416 0x28c0ac86231426)) (q (w 0x18e03186d5115a 0x1fec4ac88b913c9 0x32040f740a38e4e 0x1fec09a80a2858b) (w 0x4d616c86168147 0x200a311c0631289 0x1f043e88623091e 0xccc29989b48c47)))))) (q (q (q (q (q (w 0xb142d881e512ee 0x20ec16b8a7d0fda 0x89c40b883300d6 0x132426582af0d4e) (w 0x1c9c3c087df079a 0x28c03180250e8a 0x18c01c862280c7 0x22e44ac89ea80c7)) (q (w 0x1f42031c72700c6 0x18c04cc0990f4e 0x28e238865080c7 0x1b54037803905c5) (w 0x64a171c66b0f82 0xf3442c89231066 0x155c2b187fb0f36 0x1d8417180250f02))) (q (q (w 0x25640b4872700c6 0x27a2171c0991172 0x278a199c8b912b2 0xe4353806b010e) (w 0x1e6c1e78c5f15d2 0x1c9c3ef82e30666 0x2643e080630ec2 0x7cc12e899e80c7)) (q (w 0x16341bb85c704d6 0xbc416789150bc6 0x1104400846b0552 0x10fc2228a91088e) (w 0x123c3bf86fd097e 0x1f0445c88030fa2 0xe601c80630132 0x1ebc4ac85b10fb9)))) (q (q (q (w 0x26439380391172 0x18e2ab84208073 0x132204cc19310b1 0x1a9c265419393a6) (w 0xb8e1e6868284d7 0x3b61f780ed0721 0x26ca199c2af0a41 0x16b401c4377834a)) (q (w 0xb7c019867c8723 0x11160ed89388843 0x17ec2d6887d02d1 0x14ce21086930d2a) (w 0x14cc2c6c5610031 0x16c42d3868b0842 0x29ec12180388843 0xe2299c4190b5a))) (q (q (w 0x123445345e38b56 0x2dac33b448b8916 0xe2246cc510662 0x180c3d046238b46) (w 0x2244349868d0cf2 0x19f434384dd0b4e 0x180e03f819902b2 0x180a31ec5ff0d29)) (q (w 0x1fc0cc8159196e 0x1a3a301c3310cee 0xe2335c617173a 0x14cc10946839202) (w 0x5060a08617059e 0xed44a6843f00c9 0x1a042b181410d1e 0x1ac04380c90cf2))))) (q (q (q (q (w 0x19f465b819b032e 0x1244301897b0212 0x9446f86711976 0x19634286870c7a) (w 0x1c632980710e65 0x1f4a064c63d0d0d 0x50636b866d0352 0x1f2c32f85250f1d)) (q (w 0x21421dac38f0e36 0x25bc31b4525804a 0x1a3c07487428a67 0x1a1c0748bb68c07) (w 0xbd42bc82f08c6f 0x11c4154859b0af6 0x11c42638a590f9a 0x5a2bcca590f9a))) (q (q (w 0x76c2d38a2701d2 0x15e42d2868d0fd2 0x943a0859b0486 0x15e63f98a590f9a) (w 0x15e44ab85fb19d1 0x2d8404b45798eba 0x17ec3fb893117c2 0x15e63f985790ff2)) (q (w 0x15e62bc85fd0ff1 0x80c3aa85ff19d1 0xa4047463d8af2 0x65c0cc8b3d011f) (w 0x17ec3c24671804a 0x73c46946798f12 0xe1c2a4469183a2 0x1a444c889c7143e)))) (q (q (q (w 0x116c22a830b0cf2 0xb5c1f5445588ba 0x8cc2a682f487d7 0x130c18583eb11a6) (w 0x3a454389dc8d6b 0x166c4988b7317be 0x159426246d5804a 0x1fac01280170726)) (q (w 0x17f43df877d0af2 0x12dc2fe86ed0b4a 0x115435a846d0986 0x257c262439383f6) (w 0xe4c2d287ff005e 0x26e40e782310612 0x5c21f82f50daa 0x11b423884c3004a))) (q (q (w 0xbe0fd84550d6a 0xbc0fd85c50d69 0xbe0fd86b5065a 0xc2c4698233120d) (w 0x3a44ae8c188727 0x17ac5ef847b0b4a 0x1e222e2c471004a 0xf041e984130bfa)) (q (w 0x119c23684c50992 0xe4c15385c48783 0x115400b83eb051a 0x1f12233c1fb004a) (w 0x19bc03983b91096 0x1efa236c5e70bfa 0x19a403985e71096 0x8c41e0846d0dda))))))) (q (q (q (q (q (q (w 0xf0625b89b9039e 0x30644d68aa717d1 0x24c45b98bdf0b4a 0x10fc2bc84710782) (w 0x115400b802f07d6 0x119c17a81fb004a 0xc2c11988d2805f 0xfac23382f5005e)) (q (w 0x236c3cf402f83f6 0x8cc48382f48783 0xfae1f588d288ab 0xa8c23d8c911831) (w 0xd4c2654467804a 0xbc417a83f90b8e 0xd4c06584b086a7 0xb5c65f8c1900e6))) (q (q (w 0x15ec23382f1152a 0xcb45f440cb8b36 0x11541f585a50196 0xbc42c857903f6) (w 0x9441c813e8197 0x4fc11985ee827f 0x273c49485a70b5a 0x7ec01280cb002e)) (q (w 0x7cc2e340cb805e 0xbd4178835307f2 0x4fe18585a512fe 0x943a485fd0e85) (w 0x4fe09f84c683e7 0xbc065830b0b46 0x9140ee81fe805f 0xa0c142828f0526)))) (q (q (q (w 0x1d2c3ab85eb01d2 0x186a065c1db0406 0x19543a784cd00e6 0x11c454a885906a6) (w 0x24c4065867d0552 0x1d6c506859b0af6 0x169426885930406 0x28342fe875f0b36)) (q (w 0x940178c0119d2 0x1c2a017c5790406 0xcb4065c8c10bfe 0x18f440f88bf1262) (w 0x17f43be402f805e 0x17f436941dd8f12 0x38c21041ff8db2 0x1fc2149c27d051f))) (q (q (w 0x1a4a1f5c7cb0bfe 0x32a1fcc6950bf6 0x9c01d446d85ae 0x4ce21e813315ae) (w 0x9439c85ff0e91 0x13362f58284898b 0x234c2d285151831 0x9413384d196e6)) (q (w 0x99e1198227005e 0x15e63a485fb0e8d 0x1a52133c26705e1 0x25fc17845938bfa) (w 0xbd2133c2f304ce 0x17f43f545c592fe 0x168c12b45ef8fe2 0xc2a30dc269004a))))) (q (q (q (q (w 0xa4c266463d8b46 0x4b40cb81db03fe 0x169406180bf0bde 0x186c15f863d04b2) (w 0xc2c0f989b903e2 0x8ec01285c505d6 0xb9a0ffc26704d2 0x2774149819f027a)) (q (w 0x2c4c5ef8911167e 0x30c498846b032e 0x95c12c82d9057e 0x9a4012859b0af6) (w 0x234a173c1ff04ce 0x1336173826704d2 0x2a3419983df02f5 0x2c06380bf039e))) (q (q (w 0x9a4012825505ba 0x942bc40bf8cf2 0xa341498a40818f 0x31c012818305ea) (w 0x16b408a417b960a 0xa740cb81990052 0xafc1298b0502f6 0x99c11d8025017e)) (q (w 0x2fe17381ff099a 0x30c0bd81970539 0x2fc12b8259057e 0x8ec01282e7099a) (w 0x134205fc26704d2 0x9405f82270466 0x7fc1338269005e 0x1d542ff8764817f)))) (q (q (q (w 0x8ec2f2880b02f7 0x2d5423641ff859e 0x2fc40f88bf03fe 0x22fa05fc02f04ce) (w 0x168c45f41ff96aa 0x94c4a8803884a7 0x1314167802f0bca 0x94e0ff846d02f6)) (q (w 0xfaa12ac5e512a1 0xbbc11385a50a2a 0xbc12988bf0546 0x23d400b4253898a) (w 0x94c0ff80ca84af 0x94e113851483ff 0x99e582846b13c1 0x9a601289070555))) (q (q (w 0x166c153825508f5 0x7fc017802504d2 0x1d3a12ac26d059e 0x141400b837d07aa) (w 0x945a485170b4e 0x166c3a6875d09e2 0x99c0ff8255141a 0xabc5b2425585ea)) (q (w 0xa4c17442679742 0xdf2134c025167e 0x2fa40ac836d0b4e 0x89403580730332) (w 0x74c0ed81ab04d2 0x2c4c4888cbf17be 0x17ac2f382a9054e 0xb5c16c84f1004a)))))) (q (q (q (q (q (w 0xbc0ff825505ea 0xd1c4e183c084d3 0x20e44ec81db03ee 0x95417a8269018e) (w 0x7fc01785eb0bce 0x1fc42fd87ee84ab 0xabe41c8cef04d3 0xabc49885a51831)) (q (w 0x99c42c42af85ae 0x1d6c4a8873e84cf 0x942f2859b0b4a 0x95415782cf005e) (w 0xf3404c42bf83fe 0x17941288bec8133 0xb6c46942e7941a 0xafc1348cef05ce))) (q (q (w 0xb3c0178255055e 0x119c52f801684ab 0x99c4fe82f517d2 0x74c4698be10b36) (w 0x26ec0ff83df004a 0x24c41c9425584aa 0xbcc12a89bb05ea 0x99e1e683a684ab)) (q (w 0x105c035879506ba 0xb6c3578bf31326 0x1fc43f4875b05e2 0x89c1198c190546) (w 0x25c0ff85a504aa 0x8cc60c82a3121e 0xabe12a80250b4a 0x1ccc1ae806b04cd)))) (q (q (q (w 0x1a7c4c9841717e6 0xbc416b82db0e5a 0x2dcc3a482a3121e 0x89c15781db0e82) (w 0x940ff85a504aa 0x89c2f585e7043e 0x1fda133c02f04aa 0x1422157c7f90bf6)) (q (w 0x2fc12a82331072 0x12c400b40bf84ce 0x17ac2f389a2857f 0x8dc4ec802f044e) (w 0x1a9a173c26704aa 0xf3442c84c90e4a 0x2fc50682e70782 0x89c1338691055e))) (q (q (w 0x1d9a05fc1ff04aa 0x7fe17f8301136a 0x1efa12ac5051885 0x3a42c942678bfa) (w 0xabe0f980250c06 0x11ec5f084451831 0x14542f742e78dca 0x7cc185802f0b4a)) (q (w 0x25fc17a8227017e 0x5840cc402f817e 0x2cac01740bf905a 0x7ce180800f060a) (w 0x14fc0e982d70589 0xc043ba83051262 0x77601781f303ba 0x4fa0f9c2670f89))))) (q (q (q (q (w 0x5c01c82af18ce 0x168c0f980250b4e 0x24bc0068afc827f 0x273c1a981170546) (w 0x169436e893110b2 0x20920f9c59b0af6 0x7ce5b281f30b86 0x7cc50083cd1735)) (q (w 0x4fe0ee802f027e 0x1ac03982e30781 0x89c11b89d90446 0x7442f585e71376) (w 0x11e20eec13f0616 0x132c4ba89770b62 0x58c00b41f3827e 0x14b44e680390b62))) (q (q (w 0x19e401281f3079a 0x4fc1fc80c7005e 0x7ce296803882c7 0x31c0ed816304d1) (w 0x2a1c4e64163827e 0x5c21f80e904cf 0x19e40128a1f098e 0x4fc1fc80c703a2)) (q (w 0x9a42d581630072 0x58e09f80c703b6 0xa7a157c23718ad 0x15ac0c942e3846e) (w 0xd2c0f242e98ad2 0x16c44dd856d0996 0xb5c16343478a06 0x31c11d8243141a)))) (q (q (q (w 0x266c00b80e90502 0x19e41a5c0250bd6 0x4fc1fc80c703a2 0xd1c2988b1f0072) (w 0x58c2a585ab05d2 0xbc0ea8679052e 0x31c0ed826907f2 0xd2a0b1c13f03ba)) (q (w 0xd2e58f80c703a2 0x131c00b843f04cd 0x172133c025143e 0x223c14e86710272) (w 0xb3c16b81ab141a 0x276458682f10d6e 0x130c4c88ad90a5e 0xbc0e88679081a))) (q (q (w 0x4fc3f0878307f2 0x2c7c265405d8912 0xa3413d826700ba 0x7540e886790696) (w 0x7640eb83f9036e 0x77406381db04d2 0xbc2a5813f02c6 0x17609f867905d2)) (q (w 0x17429882e9068d 0x9a401781d50cf2 0x4fc0ee80c703b6 0x31c0ed82690bc6) (w 0x79202ec13f03ba 0x144c2d889bb0ade 0x4fc06381db04d2 0x17ac2f3885e83ab))))))))) (q (q (q (q (q (q (q (q (w 0xe5429e4267844e 0xf341e081e304ce 0x7542b98571075a 0x179c0b1805d055e) (w 0xc2c0ee802f027e 0x17609f88d3027e 0x17ac14e80e306ed 0xa7c4ec83f9018e)) (q (w 0x19e4185805d0466 0xf1416e4163827e 0x16b44518333047e 0x64c1e68025143e) (w 0x942f5825683ab 0xbd414683f9018e 0x4fc185805d0466 0x72416085be83bb))) (q (q (w 0xb7419a897b03aa 0x8ec0ee8a1f0666 0xbc0e781cd0cf2 0x17409f830b0466) (w 0x31c2f5827f02c6 0x17411982f5051a 0xa020eac13f0616 0x1f820eec0c70bd6)) (q (w 0x7720f1c7e50bf6 0xae419089f9048a 0x3a40f183ed072e 0x4e44e680c707f2) (w 0xa3401280170ce2 0x271c1ff82f5075a 0xf341e08073039e 0xa7c4ec81630326)))) (q (q (q (w 0x19e4185805d0466 0x16ac01c81d9036e 0x31c0ea81db04d2 0x76c13485b1027e) (w 0xbcc09f80c703aa 0x4fc185805d0466 0x20e458488d280bb 0x9444548682827f)) (q (w 0x31c5848b0b059e 0xc2c560813f141a 0x2b04469805d005e 0x15b44f040c78616) (w 0x1a4450288fd0ca2 0x58e1198b04827f 0x19e4063854b027d 0x31e185805d005e))) (q (q (w 0x4c409b80230e51 0xabc20a88d30542 0x4fc4c38a05063a 0xfc43b681630d22) (w 0xbc33c876d0a3e 0x1741858163018e 0x8c4618130818f 0x2941aa803b000a)) (q (w 0x194426384cb119a 0xaa42388b5f08d6 0x2aea02ec05d018e 0x17fc3da40a58546) (w 0x17fc3c440c78f8a 0x24c4065413f8ee2 0x32a0eac05d04ea 0x32a0eec2a70546))))) (q (q (q (q (w 0x7741778233014a 0x5ea052c1d500ba 0x13140ed85eb126a 0x14041fb857082f7) (w 0x11b417841d58a96 0x77434d89fb11ba 0x31a0f1c02f00ba 0x118406480e9150e)) (q (w 0xe40ea81e309da 0x169c2d1869b002e 0xbc01285c7087e 0x131405281dd027e) (w 0x31e2e180a580ba 0x3a413981310191 0x32626280df05e2 0xcfa09fc05d02f5))) (q (q (w 0x286c113856b1052 0xe400b80c9027e 0x32c06385a30b4e 0xfac0ed80a50a32) (w 0x17ac2f381dd0b4a 0x174262802f004a 0x90c0798a26805f 0x174017881e814b)) (q (w 0x2ffa017c05d117e 0xbc00c405d851e 0x31e0b4802f8bd6 0x943998b750129) (w 0xc6418d84a0812b 0x1f0a064c9cb15d2 0x2422065c8050b9a 0x151209fc02f0aaa)))) (q (q (q (w 0xbc4844169852a 0x7564158b3e82f7 0x16a0eec4b10821 0xe14033405b805e) (w 0x78e137826d0302 0x2fa211dc2190d61 0x1c74063423f9376 0xfb44cc42458c02)) (q (w 0x3b60a280ec84a3 0x277212bc02f0bed 0x2fa438585631212 0x256017809505ca) (w 0x99e3a8807317d5 0x1e7a134c02f1155 0x29d445542758b9a 0x16bc01c427b805e))) (q (q (w 0x936126803884ff 0xe2140c59d0071 0x212401c428f8b16 0xa762c38038852b) (w 0xfea12cc57b04b1 0xbc260429f8af6 0xa9e01784b48547 0x1772157c57b07f9)) (q (w 0xbc2ef42b9805e 0xba601784be85cb 0x1b72177c57b0b6d 0xbc53f430b8af6) (w 0xc861dd80388633 0x2e6200ec01d0071 0x15ec5974333805e 0xade15b8038867f)))))) (q (q (q (q (q (w 0x2dea1a3c02f0c59 0x15ec5e9434b8af6 0xdb62bd8bcc86a7 0x12921bbc9790071) (w 0xbc23e437d805e 0xe4e0178916870b 0x32921cac57b0ddd 0xbc4a643978af6)) (q (w 0xeee017849e874f 0xe21e0c02f0979 0x15ec44643c58fce 0x5de017817687ab) (w 0x18921f5c57b15c1 0x15ec10443f1805e 0xfde01785108413 0x10721fcc02f0f15))) (q (q (w 0xbc14543fb805e 0xff62bd88b88517 0x17421ffc57b1225 0xb2401c44178af6) (w 0x81601782048593 0xc8a20ec02f0f41 0x28e401c43238af6 0xe651d8038888b)) (q (w 0x210a230c02f13c9 0x15ec28d4467805e 0x11f62bd87b088db 0xa2224fc02f0b11) (w 0x18da017c02f0af6 0x91c18e42898af6 0x17844d083670826 0x165415342478e46)))) (q (q (q (w 0xd9e540829e863b 0x31a209c5e1018d 0x31a252c723082e 0x22ec06344b187fa) (w 0x12f64d787b4896b 0x12fe2fa855d0031 0x249a260c8bb0031 0x68c36844c380d6)) (q (w 0x23a406344c58d62 0x137c0bb8736899b 0x1a9a281c30709a3 0xc1c06341918322) (w 0x1446532873e8a0b 0x2d9a289c3b70545 0x137c0634495892a 0x331458782f28a2b))) (q (q (w 0x2dac62888948a2f 0x178c39f451b8662 0x5ce0b987428a5b 0x273c1838cb1018d) (w 0x5ec3a4452f89be 0x2a54475453189be 0x14c639b8531127a 0x6b433d81af0ca6)) (q (w 0x14be34f852f0e72 0x1ccc02dc05b0e85 0x137c0bd87368a8b 0x15ae18385698e92) (w 0x19ec0d68739098e 0x1ce22b6c69f0a62 0x6ac0d7867b13fe 0x1cc439e856d0ca6))))) (q (q (q (q (w 0x1274297c52f0d3e 0x16e1ef805a893b 0x140c1c8862313a1 0x15b6298849d139e) (w 0x12842e6805b12e9 0x14bc3a484df0e6e 0x324399856d093a 0x284418405b893a)) (q (w 0x132c46683550076 0x28e05184710552 0x194401d893d1199 0x3f4398873d08e6) (w 0x6ac33d819b085e 0x14bc24e805b0ca6 0x7cc3a0456d8d3e 0x1ccc4d8864f0e7e))) (q (q (w 0x6441c3843f0a06 0x1cdc2b688fd0996 0x66400b80df0272 0x1cc439e885b0336) (w 0x194c0d5867b0e92 0x1a7c297849d00b6 0x10a4458842a8323 0x224070873301be)) (q (w 0x1b7c39d8003007e 0x17a40f68742807f 0x2c6c3a0801d0e7e 0x3861c3837b0912) (w 0x2bdc257801d13cd 0x384399870d130a 0xfc59d81970272 0x140c22f8737002e)))) (q (q (q (w 0xdbc1bd8387087e 0x1cf447e84cb10ae 0x19ec05187490e62 0x127402d86530356) (w 0x644035869f0a5e 0x1ccc2b180c6807f 0x31d459d80890e1a 0x1d2426f85cd170e)) (q (w 0x11cc0c886510142 0x19ec39e8731007e 0x127402d86530356 0xfe39b869f0a5e) (w 0x1ccc3a1813f0e6d 0x1d2426f83cf07be 0x127426581a10ca6 0x141401f86bf0d3e))) (q (q (w 0x137c3a487370b9a 0xc5c20a8358807f 0x7c459d812c80b7 0x1512050cb0514ce) (w 0x6a439c81070d3a 0x32e458780a10d7e 0x1cc439e8a4f05e2 0x14c4329803f09be)) (q (w 0x4fc39940a1927a 0x4da070c3c70e6e 0xf8c09fc355127a 0x1cf439884730a62) (w 0xf820c8c0a10702 0xfc0c88107027e 0x1cf439884730a62 0x2c1209fc0a10702))))))) (q (q (q (q (q (q (w 0xfc585847b16e6 0xe0424d83e48323 0x1cf409f8b430322 0x284298803f0e62) (w 0x64624c88fc827f 0x2614286889d1129 0x6a435f8c4703e7 0x28409f81910e72)) (q (w 0x14c4329873d0e62 0x7b4232436f807e 0x8cc25d87430e8e 0x1240bc8b0f160a) (w 0x53c211886100d6 0xedc0d486bf0912 0x64439c836f0e66 0x1cc401f80a1027e))) (q (q (w 0x12629886530e7a 0xaa4281839108e9 0x126c096812f18ea 0x2cec44a819b0042) (w 0x6a435f8c470092 0x28409f81910e72 0x194c01f87310e7a 0x5cc3a340498a62)) (q (w 0xbc417982a916e6 0x5ac38680d709be 0x1d240cb83f50092 0x1cda050c03f1676) (w 0x2334263873913ea 0x65c0918127024a 0x2840a7870d0ac6 0x12401f874909be)))) (q (q (q (w 0x194423d40a18e66 0x6a439c804901ae 0x194c01f80a10d7e 0x7b429641238a62) (w 0x48c281845f002e 0x1ce4083874300e2 0x194c05086bf0352 0x1cf4398803f0a62)) (q (w 0x1cc457640718e66 0xfc02480d90e7a 0x1cf40af819100e2 0xfc02480d90e62) (w 0x7cc35f40a180e2 0x1c405087390352 0x14c4329804901a6 0x1cf44654049807e))) (q (q (w 0x38456f40718e62 0x1cc439e84c70996 0x15ac01f874909be 0x1cf429084c68143) (w 0x1d0a06cc03f0e62 0x2862b580d90142 0x32e426f84610e19 0x2dd428b89c505b2)) (q (w 0x28439c81b10ca6 0x36601f80490cf6 0xb64070ccb90a29 0x194c5ba8517138a) (w 0x28439c803f0362 0x14b2091c0490cf6 0x310c39981230abe 0xbd40fb80d90e86))))) (q (q (q (q (w 0x2dd428b89c5161e 0x1ce401f81b10ca6 0x366024867b0142 0xb3c06c8a770791) (w 0x2dd428b89c50e8e 0x28439c81b10ca6 0x12433d803f0e92 0xfc16d82f28143)) (q (w 0x28fc39b40d98142 0x146c00b8749075a 0x69c35f8c730e8e 0x6c432980a1007e) (w 0x2c72091c0490cf6 0x1cfc0cc819b11ee 0x129c4aa8b170e66 0x1d2426f85cd147e))) (q (q (w 0x31cc3a3851b002e 0xfc05081a70d7e 0x6c432982370e86 0x48c06c80490cf6) (w 0x318a06cc7370e72 0x137c398873d0a0a 0x21a2091c0d9007e 0x19c56f85250a0a)) (q (w 0x2c341378b6d0246 0x1cc439e82db18e6 0x284024803f09be 0x1d2439b85cd01b2) (w 0x1cc42b58c62807f 0x2ddc26340498e7a 0x12641e3899a8143 0x2d12050c0a115be)))) (q (q (q (w 0x36618387310e7a 0x15a406c8307098d 0xc5c1c8847881b3 0x264415f41238a06) (w 0x275c2648123075a 0x36439987310e7a 0x9c41cc41238e7e 0x39c0cd842700d6)) (q (w 0xc9c4d880df04fa 0x2b7c5e08341002e 0x1cc439e86df0e76 0x1cdc183843f0cf6) (w 0x140c2f1873f0246 0x1c32073c0d90e66 0x1ccc073812380e6 0x39e024865301b2))) (q (q (w 0x1452093c39104f9 0x1d2439b85550b9a 0x1ccc24b89c70e86 0x1cc42638adf078e) (w 0x241209fc4cb0e7a 0x1cdc0f6873f003a 0xde41c187330246 0x1d0c00b869d075a)) (q (w 0x41c22f849900e2 0x140c0738a0508de 0x1cc439e813f060e 0x188c00ec0490ca6) (w 0x1cfc10b870c80e3 0x222c2d288970e86 0x140c263849709b6 0x124329801d00e2)))))) (q (q (q (q (q (w 0x131a00ec7310e7a 0x157c0634049968a 0xac41e9804880e3 0x48e16c82c881cf) (w 0xa2209fc8ed018d 0x286463a416b854e 0x420b9c4150262 0x4c1ac82a1054a)) (q (w 0xa84152800c8323 0x21e40d4801483db 0x9c620e801883e7 0x95a144c4610da5) (w 0x59c3aa42b18aae 0xafe45d84b082cf 0x1b2a164c109164d 0x7d417a43079976))) (q (q (w 0x19ac0634341814e 0x1aaa1acc02511be 0x301c32f86870356 0x32fc0d7891086df) (w 0x1a840d786548707 0xf1e15083828733 0x56419a89b707fd 0x1aa40d187b4866b)) (q (w 0x7e1f6801e87a7 0x1d2439c803f0c39 0xf962aa875e87c3 0xfd63cf8c410f39) (w 0x1f4c211c58f0631 0x119654182a6884f 0x2a1c3e283650f85 0x27dc349447581d2)))) (q (q (q (w 0xc6223cc6810d2a 0x158c23dc79d07aa 0xf8623c83e108ea 0x197a01bc0370259) (w 0x108c343447590aa 0x91c429879288f3 0xc6c18a84e90abe 0x30643ba84ed09d6)) (q (w 0x1ee224bc1d1039e 0x33b4063449b82ee 0x7440198758893b 0x126c3114033839e) (w 0x16a401985a5092e 0x89c04a8b2c8067 0x7ec0e781d11742 0x6204ac7930032))) (q (q (w 0x233c3c984978ac6 0x27604e849a895f 0x32bc01989550fc5 0x1c2c04e85e31832) (w 0x14e2019c1d1039e 0x13a42e587d9012a 0x7440e7870b09da 0x25601987db119e)) (q (w 0xcc3ed84af018d 0x3062019c8bb012a 0x2560e881cf0b1a 0x27631185a50936) (w 0xf240f5826102d1 0x29e425c844f1312 0x1dcc37c8ced06da 0x1f8c0e881cf0e16))))) (q (q (q (q (w 0xeb450087db077a 0x1ee20b4c0330f92 0x5a41c8854f0dfa 0x7440e7870b1832) (w 0x5a601987c9013a 0x73c0b4849d0bc5 0x5a6012873d03a2 0x126c1c88a551149)) (q (w 0x73c01987c902d2 0x5a604e87e303a2 0x153c1b9848f0f71 0x1f6c12385e30b62) (w 0x1dd418d831509d2 0x73c38580330f92 0x240a123c7e303a2 0xeb40e781d10a9e))) (q (q (w 0x13b427582470ae2 0x98601987c90fc6 0x98218ac09502d1 0x2740b483150b62) (w 0x1b3461d8b9e813b 0xe0c25f81a90fb2 0x73c0e882370cc6 0x2e8401987c90eea)) (q (w 0x2542d2809d048e 0xcc0bd870a8067 0x22ec3dc81d1039e 0x25609c88bc8067) (w 0x6204ec14b1201 0xb64179416994ea 0xcc47e810a839f 0x91e157827e83a3)))) (q (q (q (w 0x187a130c4471499 0xc562b08bef06d2 0x91e21c80c5048d 0x48a08fc11f1009) (w 0x154c3dd41238066 0x262c09b431b8f7e 0x115c20580230226 0x91c062811903c2)) (q (w 0x25c459841138066 0x7cc2d041e197ca 0x44e21c811286d3 0xdce36481a70d09) (w 0xef633289db0f95 0x57a205c2e90f69 0xc0c34e84cb0812 0x1c1c0af44398066))) (q (q (w 0x132a0afc0330606 0x132a181c0c508ae 0x57e0af83030862 0x194c39b829b0d3d) (w 0x27d214dc7390e86 0x10b400b43039572 0xf9c06f831f086e 0x21bc0bd88768863)) (q (w 0x22ec06280190ac2 0x16c415785e2886f 0x10de06284370c3e 0x4340af86231505) (w 0x37c214811301fa 0xabc123801707ce 0x10dc0628113021a 0x3142188a56818b)))))))) (q (q (q (q (q (q (q (w 0x190a062c2470226 0x32089c61f068e 0x91e019815f9616 0xcc16c89bd0595) (w 0x16c445d84a4855f 0xb9c0f68866868f 0x1bdc02782af068e 0x2c2c26e83ab00d6)) (q (w 0x22ec00c80250722 0x1992173c0330b62 0x1f2c3dd875b1966 0x326c3aa43478d9e) (w 0xfc0ed82850486 0x1b021dec3bd123a 0xef436786bf126e 0x1fac158875a877b))) (q (q (w 0x12a439642b187fa 0x1afc01f87390e6e 0x44421d82e687cf 0xb9e01280030232) (w 0xe441de8b07048d 0x3c05080df0ba6 0x44400c805900ae 0x4642d882e71176)) (q (w 0x15e01980250006 0x9400184350231 0x444094896880b3 0x1352123c0250006) (w 0x91c17882e78066 0x9400181110252 0x91c0f68136848f 0x16401280030222)))) (q (q (q (w 0x20ec00e41378066 0xb2c2d882b1077a 0x37c012822103f6 0x6453a88f30722) (w 0x89c006893b158a 0x49402b811905da 0xc088813701ae 0x275206bc033004a)) (q (w 0xd1c41d81db03c2 0x23cc26383e70b62 0x234406f80250032 0x16402b811905b2) (w 0x35c0ba80250006 0x35c1738a35026e 0xc0888137024a 0x12c41c84059804a))) (q (q (w 0x46402c815511a2 0x23440b480250006 0x15e02b805902aa 0x57a02cc03302fd) (w 0xc088805702c6 0x1c6202bc033004a 0x152206bc8e30a96 0x185c0f181810716)) (q (w 0xc4415582db04de 0x44601985a7004a 0x8cc483854b13f5 0x1b84138411983ee) (w 0xbac5f085090dca 0x292451480d7083e 0x46408882a119da 0x169c1c884dd0b62))))) (q (q (q (q (w 0x2e0c1c941118066 0x1c60c8ced148a 0x2c340198011001a 0x15d2092c3910b62) (w 0x49209bca470066 0x2772088c11110ce 0x1c38588c10606 0x257c55b85190022)) (q (w 0x9418882ef12c2 0x49601988bb0786 0x277438584bf13e9 0x65445d88c117c2) (w 0x257a092c3c3024a 0xc442f186231106 0x2fa2092c1250786 0x57e5f089dd093e))) (q (q (w 0x2d540af416999de 0x5d6012816905de 0x2f845f480730a4d 0x2dcc5228cbf1832) (w 0x5c22a80d7046e 0x188a06bc125004a 0x5a409280d702ea 0x2b045e740d7824a)) (q (w 0x238c08c82f4824b 0x256c1bc853d10ea 0x152c09b869b024a 0x35e019831101ae) (w 0x4660e682d311c5 0x242c10f82670441 0x7ec14e83211176 0xbbc1bc853d0a6e)))) (q (q (q (w 0x4641138c7312b6 0x35c16d8617004a 0xc34280854b0622 0x49645d83e08233) (w 0x5a654181378982 0x140408c85a50bc6 0x2c2c0128017061a 0x4dc00b411981ae)) (q (w 0x169454185e3004a 0xcca09bc0d71616 0x6341cd4175991e 0x5fe45d827d073e) (w 0x2bc41bf8a5b1619 0x35c16d830d062e 0x72a0f0c033026e 0x1ac0bf883501aa))) (q (q (w 0x13fc2b88ab7101a 0xc5c01281e10676 0xb6c30b8b0b061a 0xf0c2d2811901ae) (w 0x8e209bc033026e 0x147c586826f03c6 0x185c08c813718e6 0x44406b81cd05b6)) (q (w 0x31cc0af40d78622 0x8cc186856512b6 0xc441c085490b7a 0x5a2088c033070e) (w 0x13fc578815f1616 0xc5c08885a50bc6 0x8cc2b8837b061a 0xe042a480170b7a)))))) (q (q (q (q (q (w 0xcc01283870622 0x1a6c27d898e8223 0xdec2b881110a6e 0xc4406b83870702) (w 0x116206bc9cf0066 0xcc46441118066 0x4de019896a8233 0x271a0afc0331321)) (q (w 0xcc50241698066 0x46019801082ff 0x1a006c0330019 0xcc50f40078066) (w 0x78e0198a4a83c3 0x28a20fbc03308e5 0xcc184421f8066 0x91e0198a488473))) (q (q (w 0x2b7a133c0331781 0xcc0ad42718066 0x41e019810682b7 0x1a9a14ec0330a75) (w 0xcc4cd42b18066 0x7be01981ee85cf 0x26f2175c0330795 0xcc30943038066)) (q (w 0xc86019898a8613 0xf6a19dc0330b3d 0xcc05543478066 0x9ae019826a8157) (w 0x1a72125c0330495 0xcc41343798066 0xb1601982c486f7 0x261a1bfc03316c9)))) (q (q (q (w 0xcc03643818066 0xe1e01984da80db 0x16a1c5c03311f9 0xcc050405b8066) (w 0x12601980488143 0x642073c03301cd 0xcc0f641918066 0xc4413881e28067)) (q (w 0x4fa0f1c30d062e 0x4fe3aa82df0bb2 0x15400c856117ed 0xbec17e89988033) (w 0x1e0c02ac7870b92 0x1c420f6c5e30b4a 0x1ddc17e82f709f2 0x9fc39741ed83da))) (q (q (w 0x16a43c1805503da 0x1b2a02ac1ed0e5e 0x21da0f6c6870e26 0x54c15688710b9a) (w 0x21c02642df82aa 0x16c438f825685ef 0x10a217dc39107fa 0xe143ea40b98172)) (q (w 0x5a17ec5cd1486 0xc5e18f83370dfe 0x11321c2c9f302bd 0x201440387b31746) (w 0x1f5402c866e8727 0x1b6435681a7034a 0x188c1c9439b8f12 0x1ae40d58ca70192))))) (q (q (q (q (w 0x178c43687891876 0x30ec35c43bd87fa 0x1e241de87d5035a 0x21418443bd90da) (w 0x48c1c982df14a6 0x6942f18ca7068e 0xef436c86ad05fa 0x21b43b488070f66)) (q (w 0x17c43c487c507fa 0x3cc2bb40858236 0x6340a481888247 0x163c32d414980aa) (w 0x1c645d807085bf 0x5ea17ec5590969 0xd8c3d4417b9176 0x1fc467886ce8613))) (q (q (w 0xe4e2b084b4868f 0x125a1dec8bb0999 0x22ec20943cb9176 0xa941508c8c87b7) (w 0xf9e14b896c87c3 0x9c2209c5e3101d 0x203c0bb441f88de 0x22ec3df827f0b66)) (q (w 0x22ec4f780c68863 0x203c1ee85e2886b 0x1ffc3af87bf086a 0x53435980051236) (w 0xf7621887430c32 0x203a218c8bb08cd 0x1ffc21187fd0b4a 0x104c3d680250e86)))) (q (q (q (w 0x203a1eec3dd0d1e 0x30821eec3dd0b62 0x322406344359176 0xde2063c8bb07ba) (w 0x62220fc049083e 0x22ec11141899176 0x88645d82208447 0x632112c8bb0449)) (q (w 0x22ec0c5418d9176 0x63e45d818e8317 0xa12141c8bb0505 0x22ec4fa42859176) (w 0xd9645d8364886f 0x183221dc8bb094d 0x154307444f80aa 0x115e02a860688ab))) (q (q (w 0x2822000c0550001 0x22ec4f844599176 0x11be02a8ab088cf 0x10a239c8bb12a5) (w 0x2d2021c8bb00aa 0x15462a40b580aa 0x126e02a893e892f 0x2da24ec05514a1)) (q (w 0x22ec4aa40b780aa 0xe9e45d83a6893f 0xad2252c8bb1135 0x22ec0bb42b59176) (w 0x129e45d860482ef 0xfda1ebc8bb07ad 0x22ec1fd43f79176 0x36e45d80da87f7))))))) (q (q (q (w 0x902254c8bb0d2d 0x22ec50342419176 0x118645d8460895f 0xd82258c8bb0b09) (w 0x22ec426436180aa 0x15602a848a8973 0x3b2245c8bb0a65 0x22ec08940ed9176)) (q (w 0xa2645d82888227 0x5220f6c8bb03d9 0x60c14c41499176 0x13360c1851c8533) (w 0xc1a005c00b00ad 0x60c14940578532 0xc1e1c3837e8527 0x9da06dc55501b5))) (q (q (w 0x10640b54277855a 0xe1e5f784b482d7 0xa1a26ac4170969 0x136e5108a030352) (w 0x195226fcbef09a9 0x2ff41eb8667083a 0x28cc25a44e98982 0x13b62b184b489d7)) (q (w 0x82a27cc86d0969 0x82e1e1854b0c62 0x12d21e1c26b0991 0x16c450844fb9856) (w 0xb2a284c6450a0b 0x54445a82d906f6 0x19940d8868a8597 0x6f7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769933346462318598),(3,12080971911),(5,86871955923083),(6,12080971915),(8,12080971923),(10,657604719695413264),(11,14362787926),(12,86869069914142),(14,123707273224246),(15,807171665994927526810191773768),(18,183),(21,14362001441),(23,67707741622845122499837974),(25,12416393355),(27,6789163011584847675527),(28,102816485294194),(30,53198934853679317580349574),(31,12214255649),(33,149740858032515981467977709750960246636550),(36,1013428677307285661),(38,586846450401634976841080094856),(42,14315123814493904920648),(43,1008893188419813409),(44,1013428126678753425),(45,8154420253965228908694),(46,83566574952471),(47,6789163014883785252999),(49,68727060521007),(50,67707778701016043375304728),(51,8117486230120816607376),(54,1121520016233693378),(56,8188125263),(64,1085496716705276043),(66,558513977450307609),(71,927824546031067274),(74,5719040165232593559639),(75,12550865077),(76,1085491219147538608),(77,4612231007314452414493),(78,4243160997508596293663),(79,702611022107893777),(80,1013428127551471773),(81,9187491980130221498512),(82,4243142982560062423071),(84,62871522033746114272919691),(85,75264524660117768198791362),(90,14942074387581001416719),(91,34456525915544701768908806),(92,136128400828893854692802060166774313271302),(95,837756952335466634),(96,355810211166109718),(98,14161666199),(99,131952066846832),(100,1013423726283423889),(101,16644006008),(103,8486430078657456955414),(104,1008910232930467870),(106,815238954265763984),(107,132505648341149),(108,1013423727826935862),(109,67705159069672001887395878),(112,102266796097590),(114,925807),(115,1121520016166502557),(118,4501415429385278971923),(124,74962034905761082764812440),(127,4243215057748434214934),(129,711652313672663073),(131,1085491218274820249),(133,711654513233231905),(135,963857741969039446),(136,977399330331181209),(137,8634112134683976319091),(139,1062978719843991756),(140,8301989710653403234502),(143,1117015867252506713),(145,1040431573171953687),(146,5030592241109609125108677085945903),(147,819742003801505815),(149,102815679881369),(153,4381532852081048213366829793575056),(154,132503701790865),(155,7933045819780329840787),(157,1053956125546889354),(159,128657894359136),(160,9150593953747551846433),(164,122407096755090495409217558),(173,842272097640366236),(174,4501523518525920698442),(175,1013429227600052418),(177,16174620825),(179,8264979098125117898785),(180,1085491219483205826),(181,554643081024161235566711988256),(182,68010047157495888950247560),(184,9150418326558371807384),(185,547234787217611050929297162374),(186,8633553661388993003552),(187,7718420571),(189,8389509211),(191,1013429226861772953),(196,17594266632214),(197,17594266632206),(198,17594266599438),(199,17044175241230),(200,8154379699026312462483),(201,1085491219214647472),(202,132506654998697),(206,932332544376094855),(217,37783433386475137605541914),(218,80273610948643),(223,100066833784966),(224,873792345753075846),(225,873796744135131270),(226,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873797843311214726),(231,12550799517),(232,557135889348186451694786314273),(233,13087703208),(234,54407860700319942699655201),(238,8486056264494685478926),(239,1013431425616298014),(240,1085491220020125890),(241,132506252320925),(242,9150598488137800417432),(243,495452590436720681),(245,4612235521360850067548),(246,67705675754146449611554842),(247,12617941163),(249,67705232996282978609143839),(251,121510599205058),(255,132506252238926),(258,8892267489015641309240),(259,14905446625006609326090),(260,71031291804385585078034547),(261,1085496716705767610),(262,15704875146),(263,128655344099466),(265,549472143847866394),(267,4169428079254035619857),(268,4612231017210325721117),(271,12081062056),(272,495422350444281870),(273,495422350444249102),(274,495421800352890894),(277,132506252443793),(282,1085494517682217105),(284,121510599155912),(285,579403091104753956401936293947),(287,113261510197326),(288,391845606865551379),(290,10604101662),(291,12080996520),(292,684600475714789463),(293,842270997390508185),(294,102816485367922),(295,129207784521837),(296,37783433413509930248003671),(297,797193762584780842),(298,132505043869801),(299,8188182587),(300,819754100241612915),(301,9150269675880737071126),(304,896282852810481686),(307,8302030247998388715677),(308,7718420539),(309,1013431426153570446),(312,1013431425616593053),(314,113257952796750),(315,7600707109152417374230),(316,70730646787499302584705038),(317,1080977167984582703),(318,963870386419859479),(319,1499250),(320,134704470073458),(321,30790016876566),(322,30239925518358),(323,123157785567328),(324,1080950780175179806),(325,684600475513389088),(327,1099002567986659442),(329,819738698756382743),(330,7158178972145177116786),(332,1008892088638775327),(333,72543814137963676114010144),(334,842265499899494553),(335,116562393710707),(337,53332220182560),(339,53332488683552),(343,102814874550425),(344,995414828620832910),(346,837755294745616406),(347,9003029042994028437618),(348,563017031416119388),(349,549471593488007194),(350,8006404891980710993951),(351,942190),(353,614090803336724210853124178064),(354,16711647403),(356,8265109706363072757856),(357,12550660253),(361,136901815607472),(367,37783396492990288788643865),(368,8154023897061214609437),(369,132506252230801),(370,563017031416119356),(371,1013428127618662594),(372,53332488618016),(373,954878033860771985),(375,1117019165787865203),(379,586846450401634978491085758600),(380,262473514573395310948597170186),(381,1008924527856189499),(382,128658297176186),(385,103365569912985),(387,1121528813467484317),(388,8486511197880870289497),(389,15436898419),(394,69520872494198690998509615),(395,69823103931107737904537631),(396,544999332425162777),(397,131956831281242),(398,1008892084948238368),(400,12416393351),(401,8302030238648714027038),(402,6789199049178161004692),(405,102816686669981),(406,16711639221),(407,12027736546106405347334),(408,118208171483271),(409,436899747497443360),(410,56523997483554898839691379),(413,8892375600152152965314),(414,1035941177416278150),(415,121510196109427),(416,792726452881703052),(419,8486213928416270835762),(421,648584874647511056),(424,8855274888140710928435),(425,1080930438875078768),(427,9150634525732053311656),(428,846760302561148952),(429,8597178146578054185105),(431,4612194978517701885969),(432,11419342043651627885522162543153642677603502538758),(433,8486511163792654278743),(434,68727597850734),(435,72543851162083700652507251),(436,67705675727151245697269793),(437,113263389532298),(438,1116991674909630579),(439,1008892088639684641),(441,711652310518546465),(443,927828392308236318),(444,1013430876330541209),(445,8486186900221437157409),(446,74961001577306090384318496),(447,1121528813467697346),(448,1085491220019953817),(449,6641584557044408262689),(450,8302025744398761345169),(451,128658296487983),(453,1013424279059447961),(455,1080987069696835665),(456,1761394),(457,8188125231),(458,5755947167478973300796),(459,12483256435),(460,6862891436133170233377),(461,968360789625020441),(462,4243165518152532975647),(463,1008893188151312417),(465,72846451641941928290361510),(467,594273484292761450571537023064),(471,222108463186019),(473,873801694353547418),(474,72544035688071232769228887),(477,37783212025555049519997010),(478,16108044410),(479,47153494062834282639138847),(480,9150593950445527056416),(481,123709018464398),(482,70729318626414208002080882),(483,55919017965831029913296929),(484,563016481593065532),(485,909391),(489,1008892084478025759),(490,1117005965138223182),(491,211686776753045521),(492,67706487482974628923842591),(493,131956832059514),(494,1080951331609247855),(496,131953811726448),(498,1080966172600033338),(499,4464630012234143309846),(500,102265051635847),(501,6936818044912748806259),(504,67706708771809631222054944),(505,12470404365078758055954),(506,74961001311564574640160800),(507,8389484591),(508,544988887400505376),(509,37782510941182860168790047),(510,1007731),(511,6899902032168378056819),(515,959382729375531144),(517,1008856900106321952),(519,3579064714900315496473),(520,15436046438),(521,16107061359),(523,15704481907),(526,67077390426159),(527,1013423728632242329),(528,14429650968),(529,4612231017210057252889),(531,614085963943651020750681727001),(532,48384350765078),(533,48384350666774),(534,47834259308566),(535,14832705692),(536,16108011642),(537,8855495607955443761286),(538,4464575984431777832985),(539,68726859505755),(540,1013428677575827609),(541,67077793390671),(546,102816485163122),(550,544983388365709337),(551,1823976541990764550),(552,1058460275534192779),(554,1841990940500246534),(555,1751918947952836614),(556,355801964828901393),(560,8188207151),(562,74961665921305920362217504),(563,409875396927135769),(565,16711549081),(566,14362239077),(567,15089702383366206349318),(569,544983387358937113),(570,8264825971336050040848),(571,1117015867454570648),(572,554643081393226736274107981879),(573,74961001392627168305405977),(574,74961296734222868582129752),(576,549489738181656650),(577,4501419935184130924573),(578,549489738181591066),(579,549489187821797402),(581,614087780985137541250898649135),(582,7932816110357723619352),(586,4612231017210728374301),(587,14351814606019314769930),(589,247605841542286926641138581510),(590,14351832620417824284678),(591,67078330392679),(593,4243188036150737166358),(594,508933149326360590),(595,594281947880267362000888446990),(596,62266394973562410019053594),(597,4501523517975896342554),(598,129207784169611),(599,6912663591),(600,702630269064978460),(601,8486213928416270622745),(602,999534),(604,355810211233259546),(605,544988887400505424),(606,1117015858930720855),(607,909419),(608,46),(609,113812741693455),(610,8633787881006215995425),(614,102265050619931),(616,100063276548150),(617,194620672491619),(618,15704416366),(619,194621209395299),(620,851243555451494426),(621,8264979101423653314593),(622,1859799),(623,128658296430639),(628,70729023284832797081198618),(629,2039918),(630,8187928623),(631,136355885326525),(633,1085497266461343889),(635,3837386685927263756335),(636,1523822),(637,128656685875247),(638,71335294376443485124878506),(640,1085496716705767618),(641,119309226369078),(642,1892438),(643,118211392823431),(644,1040361752640086042),(645,1049465171377447046),(647,878288799226003489),(648,569507428439228404984684601398),(649,436897547668422673),(655,1117020816129196200),(658,1117024661600927888),(660,16107626607),(661,47153715432770366409023521),(673,3357573164031870754841),(675,9150593984536695742522),(678,8892384607350803603625),(684,128658297176175),(691,1058459725644046478),(692,12214714422),(699,15503638614),(702,8523404686030570987578),(712,126454441304094),(714,15033663581),(716,15101141148),(732,12281913441),(733,1040418383730794526),(736,995409880751382726),(745,102815746990234),(747,15705071739),(749,103366241157273),(753,1892466),(756,1117025214175879373),(761,123709555286161),(764,70728027219216661935603818),(772,8486466158039661658246),(773,14315123789751604543522),(776,4464630033127280664598),(778,3187015),(779,16174776465),(780,87421510426771),(783,1035908187906162790),(784,8892019777293851410572),(785,2039922),(787,16711549097),(788,1080944184179867760),(791,1058460275534569670),(794,702641815480746012),(797,127005807804470),(799,563003285641101341),(800,1116972981198831736),(801,1053922586415644778),(802,391843406298734618),(805,9150666047630171045977),(807,4612167953620597448730),(808,123709555024025),(824,7896134292492436832400),(827,684627416971264024),(836,8855446074957416890398),(845,2040035),(861,1035927978108117031),(862,127004197134366),(877,8855401009271242760281),(883,7896134291942814933070),(884,414381198463688735),(885,927821796849270862),(889,927843788423544859),(893,7969961800084342595720),(894,563003285842886688),(896,123708951339206),(897,851247403742085146),(898,4243165518152532975642),(900,8855148809893817745441),(901,12080971900),(903,1080987065535692849),(906,828754701017391134),(907,62266542718690826251780128),(910,10604208158),(912,1008893188419747873),(916,557138306461838821665126088838),(917,15033393248),(922,6715326474799226216518),(936,8486322008206566809616),(948,1917051),(949,1080966172666748955),(950,132506252288153),(956,7379494858986439647366),(977,391858252256043039),(978,8855148803294063091727),(1003,837769589873172507),(1018,247715023680618510),(1028,968376734893449369),(1031,16108011631),(1032,3800470679781707800623),(1033,9150621011627119288416),(1034,9150621011629736509529),(1036,8671005660219488985293),(1037,8264979067335235330075),(1038,8855473083357954695207),(1040,1035930175721955355),(1041,6862891389399563755542),(1047,1499259),(1050,113810125070475),(1051,15704998011),(1053,463901001410535438),(1054,56524071171448703609356424),(1055,517963990832963654),(1056,6862837357200896417807),(1058,13960241230),(1059,7637848342013284106256),(1063,8486511167094544711713),(1068,132506252411087),(1069,118208171548814),(1070,118208171557017),(1073,963850593868234838),(1074,7969961829221803409543),(1076,132506252411081),(1077,3948067134974747607087),(1078,1523835),(1079,80273610948698),(1081,517946396499173414),(1083,80273610948732),(1084,1008886590141939808),(1085,837749804301860922),(1087,121509928083591),(1088,1040449725382910154),(1090,67705712620638843091812430),(1091,102816283861146),(1092,55616786497414924738887814),(1095,265729972281516054),(1097,554659403994738371469517439008),(1098,819735405792378934),(1100,9150593984536427307062),(1103,113812004135051),(1104,12416393340),(1105,129207046324394),(1110,102815008759955),(1111,8053899350),(1113,842260551895662682),(1115,8264956583426120613921),(1118,4501523518525920698394),(1120,123157383282784),(1122,13893132430),(1123,1035945575462789254),(1126,995414277253963912),(1130,1035941174596984862),(1131,1035891143059628115),(1132,102816686415900),(1136,1008892084880662555),(1138,680106771759169623),(1140,16108044399),(1142,128657893744736),(1143,1008910231655391328),(1144,16108069073),(1145,927828394320977935),(1148,1008905832937685025),(1149,222109000089699),(1151,1116979576859156510),(1157,126457662529583),(1158,118761685803158),(1159,1035927975893524519),(1160,98967322066972),(1164,968387732895285383),(1168,103916332589212),(1169,12483649695),(1170,579403090403642558215566393375),(1173,9150638961153368858711),(1174,7651246166),(1176,16712081577),(1177,102816753819802),(1181,103365435662481),(1184,644071375254183978),(1185,355810211233259542),(1187,7600896253739697168406),(1188,7651115062),(1189,842260551895662620),(1191,114363102060679),(1201,113810125013127),(1202,463901001343385614),(1203,1013423729169129617),(1206,517946396499173398),(1207,8486511180284925698087),(1209,1049453076279795854),(1210,15101239504),(1213,118210050646163),(1214,1058449279075721355),(1216,1085491220020134095),(1217,113810125045905),(1218,113810125037703),(1222,102815008792726),(1226,16712024187),(1227,131957167767722),(1230,4612231007314720849945),(1232,1058470170803470504),(1234,4058747614811778531342),(1235,4280162589091381600311),(1237,562999986703556637),(1240,463919145969901590),(1245,1482928),(1248,995412079573180603),(1252,87421510361227),(1255,15101264077),(1256,1117016417008984216),(1262,12080971866),(1263,1121528812259319953),(1270,1053956675907190982),(1273,123709823754385),(1276,2028466290842674116885172300431366),(1278,1121528813870252208),(1281,102265185591326),(1287,896316391606640786),(1288,1753174),(1290,114363102093451),(1291,87421443186823),(1294,936862535235395729),(1297,102265051373596),(1298,4169428084752130891790),(1301,64985629549024475609833505),(1302,391843406298734606),(1303,111611101716619),(1305,2039931),(1307,136352059785368),(1310,309521584070639497802768932919),(1313,10201554968),(1315,1085496717980852429),(1319,12550865053),(1323,113812742332555),(1326,562999985160208413),(1328,4501442453732627988506),(1330,4243215057748501389391),(1332,837749804301860987),(1334,7896026202252887867535),(1336,1053945129088532618),(1338,131955220668463),(1345,1117015867252736089),(1346,16174776489),(1347,517963990832963606),(1349,62871669684262096637902986),(1354,16174743697),(1357,3357699267022003896351),(1358,9150427321111833264248),(1361,67077927485475),(1362,851272699154243614),(1367,544983389170819097),(1370,12617908281),(1376,132506990731433),(1380,698105774689484831),(1381,29922832695026112912244742),(1390,8486479672687237652682),(1395,544999333096521784),(1396,123709823770769),(1404,37783433386478436409335834),(1405,113810125013137),(1406,1058470171071824010),(1408,126456051916854),(1410,11812544665),(1411,11342651537),(1412,12617949337),(1413,12147990681),(1420,66498447057536491931697290),(1424,711654512695975969),(1426,136901614092318),(1428,4612231017210728341529),(1429,1058470170803519626),(1433,72543814313632103021019278),(1438,963870386017198219),(1439,98967322083358),(1445,127004197142558),(1446,1040445877024710791),(1448,963853891463290969),(1451,684626314707836961),(1452,10469777501),(1453,8264857502583775559738),(1461,118208171581587),(1463,136901748301977),(1471,1085495068377850032),(1475,123709555376284),(1477,562982392370028573),(1479,87421443252359),(1481,136351522816120),(1492,8671005660219421343883),(1511,15235186856),(1516,842270998262947987),(1520,128654941421674),(1524,113261778632782),(1525,8486430115490425069607),(1526,549472143847800858),(1527,128658296397871),(1532,4243188036150669549590),(1537,8264843986837359870045),(1538,47153494062834282639663137),(1539,702645114417979425),(1548,126455918166118),(1549,9150620988537844391975),(1550,1085495067438088337),(1557,128656685785135),(1565,106665178554525),(1567,386280816944244037240253308944),(1568,4612231007314721300512),(1569,132506722099345),(1571,87421711753363),(1576,87421711687819),(1583,123709555335313),(1587,977344347165614102),(1589,12483690652),(1594,995412625906122888),(1604,16107135088),(1606,131953476305008),(1607,128649974784093),(1609,3579078225698190778397),(1617,62266542610543404178956303),(1619,9664684048),(1628,102266796204086),(1629,711654513232846881),(1631,98967321968656),(1632,6641584557044945133601),(1634,16711491729),(1639,7600761203479598972961),(1641,8855139800492855271457),(1644,4612194978517702271008),(1645,103915124400218),(1647,70729023113682817101586454),(1648,102262903136283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1302286c5e31215 0x145e521851589da 0x23fc36b82970409 0xf4411b803f13fa) (w 0x1b14369884f004a 0x158c08d8019073e 0x6626085610aae 0x15043cf83d505c9)) (q (w 0xaac56082350bc6 0xb3c2d280250236 0x8dc30b8a951376 0x1b6c54385e2840b) (w 0x37c08687bf002e 0x31c41a8afb0c52 0x46c2f682050f32 0x9426085570ac6))) (q (q (w 0xf440b780ac840b 0x8dc30b80871306 0x158c102880f0f2a 0x2a2a102c4c10ac2) (w 0xf4411b80810ace 0x333c66986b1010e 0x12fc0d6811b040a 0x6426085570ac6)) (q (w 0x5a040c4b7034e 0x197406f8a2b17f2 0x20d401281b10336 0xc62102c11b180e) (w 0x8cc313866d0696 0x2dac06a8017197e 0x178c102808b002a 0xdec012803f106a)))) (q (q (q (w 0x20460386590cd2 0x158c2ab85610032 0x46c0d881a70982 0x28f40b34015896e) (w 0x73c34986950d0a 0x442f182330c4e 0x1a2c5b580d5002e 0x5425b86770d1e)) (q (w 0x155c41a8025007e 0x28f432040198ac2 0x28f45c9408188d6 0x21dc04082330b4a) (w 0x2c2c157887b10de 0x43c2ab86290bc6 0x20d4623861f0b62 0x21da040c4c10ac2))) (q (q (w 0x20409c886f15f2 0x187c2d885e3021e 0xfc2f68019188e 0x13042b08835004a) (w 0x2d5c38281668033 0x5c2f1813902a2 0x43434581990d0a 0x644c2808b12c6)) (q (w 0x5425b84c10ac2 0xf2c3404019804a 0x2c2c0b18be88103 0x13042b18a75021f) (w 0x6600a80190102 0xe7c585816303a9 0x6a43694081896e 0x20407281678cd2))))) (q (q (q (q (w 0x86432e40198032 0x301c0b183c6834f 0x98452b41b18032 0x3dc0808c05002e) (w 0x169444486b701be 0x2c8435286af130a 0x69c33641d5980e 0x199433785a50bc6)) (q (w 0x9cc1cc81d5035e 0x158c2b0838305ae 0x58c0d882f10982 0x69e00c8c07004a) (w 0x6c60d380e50cd1 0x6c40d780e50d65 0x268200cc019034e 0x2cac10740e5979e))) (q (q (w 0x69e0e08301038a 0x1baa0d8c1ff0ef9 0x156c0d841d589da 0x3cc30842058aa2) (w 0x16942f188630f0a 0x22540e088790b62 0xc0a107c86f0b66 0x10fc2638b871382)) (q (w 0x69c186830f150e 0x21bc211867f01e6 0x16c443185a50f0a 0x7042d9889510ee) (w 0x2632107c5e3041e 0x218c249863511ca 0x1dea130c43f0b62 0xc041dd82b9049e)))) (q (q (q (w 0x714130824f8b9a 0xfb42d287850b1e 0x93a130c5b110c6 0x71413084c70912) (w 0xfb42d287850b1e 0x21dc2d8886310de 0x21e4247824e84c3 0x1e141f6858f04c2)) (q (w 0x7142d885a510c6 0x83c361887710de 0x69e0d381c10bc6 0x12d2107c5d70969) (w 0x20bc25a424f8b92 0x13042b082be84c3 0xabe0d3861f052f 0x7042608561041d))) (q (q (w 0x10b2107c1a70c3e 0x113c43780ef07de 0x23ec0da807700f6 0xe4443183271022) (w 0x9fc44a820f0a46 0x69c30f84c1055e 0xabc13f889512ca 0x7ec0d3861f0982)) (q (w 0x7ec4a088c480ef 0x187c157827f112a 0x1dc3b384c1034e 0x29a412b40778382) (w 0x11044fc407b90f6 0x69e2af89a481df 0x1efa0dac3510e85 0x622107c78d0aaa)))))) (q (q (q (q (q (w 0x27433e4145828a 0x12d204ec2cf05b2 0xafc1c8427f802a 0x1ea15cc015055f) (w 0x474142407b8662 0x1c5208ec24310e6 0x1302172cb25198a 0x2741ac430d88c2)) (q (w 0x32ec339839107fa 0x1a14012803f073e 0x301a04ec4b70572 0xafa032c4b700ca) (w 0xae4032848d0032 0xe42032c391013a 0x13042d8896f023a 0x9401f81510eaa))) (q (q (w 0x4fa04ec0650842 0x66402980511146 0x19404e81970592 0x66416480510ba6) (w 0x14e032809d032e 0x25ec5ad89c910f1 0x1ed204ec331055a 0x1f3c3ea855702f6)) (q (w 0xd0401e411d846e 0x66402584c1023a 0x6ac32f833100fe 0x19421080530d56) (w 0xb2457d82fa807b 0x197c04e8755007a 0x108402986ab0356 0x139c305403d80ca)))) (q (q (q (w 0x7f4100857f08ae 0x1d92029c1b90486 0x14a04ec76306ca 0x2740fe82011596) (w 0x88411181d903ae 0x29d4008825d0722 0x21b411382370462 0x21c05985a718d6)) (q (w 0x14e05f816100d6 0x29a4180896703a9 0xfc0298b6b00b2 0x14e198803d004a) (w 0x1bac2b1810900f5 0x65c0cc8109010e 0x13b2029c33100a6 0x21dc03dc6eb0b9a))) (q (q (w 0x25ec4378199010e 0x32403d409d8662 0x5444bd886f10ee 0xf40298331013a) (w 0x1ee53a84b480a7 0x21b42cc80a907be 0x27244b381590096 0xf40298a2f18a2)) (q (w 0x2762d8890a80a7 0xf3419b862f05cd 0x1a9435986b10d5e 0x28404e40a98d46) (w 0x2762b185570362 0x211c1e6870105cd 0x2a40d586590cd2 0x12fc2b081b1013a))))) (q (q (q (q (w 0x27620c85630aae 0x8e4119888106ad 0x64c22d845d0676 0x2a61e6885903c2) (w 0x2fb40fe82010935 0x27415740bf8426 0xf6029803d0842 0x14e1e484930961)) (q (w 0xe3405483cd1089 0xf601e84c0813b 0x47636181a50cad 0xa0a0b0c5b10f95) (w 0x23bc176417b92de 0x7564b782848357 0x12d42ab8a950f9d 0x1304032832b050e))) (q (q (w 0x5862b0816084bb 0x9415f85e302f5 0x38c12e828d02c2 0x1084012803f0d96) (w 0x5ee260803d00ca 0xafc2b185570361 0x13040bd80590722 0xe442ab82be82f7)) (q (w 0x97602c877d0363 0x8dc12e81b10f9d 0x196260806502f6 0x116c0af81df13e5) (w 0xc8c1c8415f8d86 0x57e0af84c70be6 0x131a0bdc1b10981 0xd6c5bf41b1870a)))) (q (q (q (w 0x1c2411b83df05ce 0x67c35181b102f6 0x1084032805702be 0xf2460d4057807a) (w 0x45c16782d9094e 0xe6c2d388f10a4a 0xc2c17388691216 0x9c424c82670b62)) (q (w 0x23cc01284890722 0x42c210811d0142 0xf42608057073e 0x6000862a80cb) (w 0x1ec1cd85cd0205 0x474050806503c2 0x130402b810b073e 0x187a01ec421007a))) (q (q (w 0x4140058283095e 0xd9c146843d01be 0xd241aa86fb119a 0x41c13883910b62) (w 0x117c26384cb0142 0x2c2c32881d280af 0x1aca02bc45f00ae 0xa72032c6b90962)) (q (w 0x19bc10c86550ca2 0x1940d0866d0cba 0x131c21781df0b4e 0xfc01e805708be) (w 0xcc3944117804a 0x4dc1df411d8006 0x4140994137867a 0x16c408e81370642))))))) (q (q (q (q (q (q (w 0x1db40ef89cf0ca2 0x5a420a8409013a 0xfc02b850f022e 0x117c26384cb004a) (w 0xf6a02bc391007a 0x132c1ef85b118be 0x45e22f839107fa 0x1fd202bc03d00ae)) (q (w 0x2c1c01e411d892e 0x2c1c14b8c188267 0xf42d883911616 0x2cfc0d188c0826f) (w 0x4dc099815f9222 0xa8454a413380ae 0x1aca0b4c03d0266 0x5ee3e786d30346))) (q (q (w 0x15c09b8169061a 0xa1c0d18a0282d3 0x15c09b81691446 0xf409982a1012e) (w 0x182c24e811c812f 0x8040fe81d703b2 0x22da08ec2210446 0x4ce01e8057012e)) (q (w 0x3c00981f30d85 0xdc00341378012 0xda201bc1050642 0x1c8401e80fb0016) (w 0x2a92005c057012e 0x3ee39082a507b2 0xa9409681f105d9 0xdc00583690022)))) (q (q (q (w 0xf40be81810096 0x4cc02b80970e42 0x12d400c8160820b 0xb640b0c86d0982) (w 0x15c04b8721020a 0xe440c8829e820b 0xc4c231834f087a 0xcac0b041698622)) (q (w 0x5a401d82a503e2 0x15c04b8721007a 0x23201dc00b020a 0x23020b0cb33142a) (w 0x2302040c7210102 0x2c01d812d054a 0x5a602b8133007a 0xff41b2843b0f3d))) (q (q (w 0x640b381610722 0xe240bc808102d2 0x4440fb82390282 0xa9415480fb08c6) (w 0x2c01d812d025e 0x25c09b8721007a 0xdc082813300ae 0x202005c03d0266)) (q (w 0x341b440378466 0x6425a403b800e 0xdc582803a8103 0x1c8401e800b01a6) (w 0x3ee0998057012e 0x1f5433781a90db1 0x165c1688264820b 0x155c08e8291047a))))) (q (q (q (q (w 0x1f1c36587cf0eaa 0x1b2c32f806f0dea 0x136c012803f0102 0x293c26d80808223) (w 0x1c3c02b80970e42 0x293c26081410222 0x33407d85a70e42 0x33602b80970016)) (q (w 0x4cc06982a50075 0x33402b80970e42 0x25c082803d0016 0xa94192400b80ae) (w 0xee05e8011160a 0x4b42318a170ef1 0x26ec17882730262 0x734005810110b6))) (q (q (w 0x130202bc03d0542 0x16c430f80979076 0x40417a82270076 0x217442d804f00d6) (w 0x13042b083648077 0x21dc30f82a90c82 0x216c02785b10022 0x15c01d82a510ba)) (q (w 0x9401f800b0722 0xc8417a403b807a 0x248c57e8279044e 0x13c03580251012) (w 0x1304080896310ba 0x13e26e85b110b6 0x13c1f483211079 0x84002810110ba)))) (q (q (q (w 0xf4005803b10b6 0x2e203829e800b 0x88a01dc00315f9 0x1ac04b403d83b6) (w 0x15e09c84d8809f 0x17e204bcc2b057d 0x190a05ec19701ee 0x2e3c05e814f029a)) (q (w 0xb6c5838be0817b 0x24ec5858be0819b 0x1da413f40cd819a 0x1da404080cd0d1a) (w 0x18843b483bc8103 0x1fc0cc819b0096 0x1a340d78667098a 0x12e04086b1035a))) (q (q (w 0x2bec03fc4fb0981 0x2e3c025864301ee 0x199c0d6868d0ed2 0x20435884c5035e) (w 0x2bec09482f68097 0x8dc54a83d109e6 0x20626088e91856 0x1ef4248804b05d1)) (q (w 0x2043b484b4819b 0x323c1534081817a 0x144c3cb40bd8096 0x3ee5f784c081a7) (w 0x16c42d2892b0f55 0x20dc25a80bd01f6 0x17c3214105855a 0x188c12c833517c2)))))) (q (q (q (q (q (w 0x22b401282a9065a 0x10f202fc77b1876 0x190c01680210016 0x40442e839102b2) (w 0x1fdc22387ab10b6 0x2e21f88ad00be 0x65c0a880cd0d61 0xedc07e81050eba)) (q (w 0x20433389850f2e 0x190c44f80d2805b 0x1d74005802d115a 0x204333804b020a) (w 0x13542d880fa8017 0x17e1c984c0805b 0x5d2016c02d0721 0x2dbc49240818096))) (q (q (w 0x12c05e84470fee 0x943a0802d0f56 0x337c3de800b0da2 0xb43d580f30096) (w 0x2c36880250e82 0x38c0c6400b8f7a 0x12d42d28bee805b 0x20205ec4c1132a)) (q (w 0x1a3405e87f708a6 0xe72005c7bd0016 0x144439b40818912 0x20dc25a40bd8e66) (w 0x34e035818c819b 0x6c02083750171 0x6240c682a70686 0x1edc01787b50856)))) (q (q (q (w 0x1d4a00dca870de2 0x185402a402f8946 0xa8c41f8343003e 0x18fc34f401f854e) (w 0x2f407480ce80ab 0x2f6193840e8173 0x14fa067c81b0f69 0x4e009830100ee)) (q (w 0x1a6426683610955 0xff41f689ab01da 0x6e40db822480ef 0x1c62e7807081db) (w 0x3ee26b84550c71 0x178a080c2750f19 0xe445084105857e 0x4760c4811181e6))) (q (q (w 0x4a63aa85470df9 0x63a097c5c113d9 0x16c42a3413180d6 0x4de0a585088267) (w 0x269a0a0c3ed0f45 0x155c0bb414f87aa 0x59e20e84c082c3 0xa120b4c3970969)) (q (w 0x41c34541758566 0x117c50841798d5e 0x5e60bc87ca82fb 0xea20c0cc411421) (w 0x64618f84250262 0xc9c0d3847f0859 0x1ccc3eb84588347 0x1dbc02c41a78ca6))))) (q (q (q (q (w 0xa8a02cc54304ee 0x6c618b818d0986 0x1cdc39683fb0e91 0x87414241b7804a) (w 0x1d3a0e9ca2d0373 0x1bf43a441d787ca 0x2984247874883b3 0x9439b87d707da)) (q (w 0x3cc0e941f19422 0x17b40f884c10486 0xba0e9ca11020a 0x7c407981d30266) (w 0x12dc08285ed1422 0x1a1459487c4805f 0x16c401741338f86 0x43c340402f8bc6))) (q (q (w 0xaec10d828483a7 0xf3408380f883e3 0x1a7c10c874881f3 0x1ce439b80d903e7) (w 0x366012872d0e8e 0x1aa420f83e70d09 0x7de3b780f3111e 0x141454d87c30f6a)) (q (w 0xad2100c02f01b2 0x108c3b24221883e 0x284407982210cfa 0x1d343b187550b62) (w 0x178c01780d90402 0x1f5410c86aa81b3 0x1ce409b87b48403 0x7ca017c02f004a)))) (q (q (q (w 0x1d1c39b8025003a 0x1302017c02f004a 0xbc06c80f3128e 0xf2c3a7402f8a0a) (w 0x178c06c8105005e 0x192c543402f8b4a 0x19a40d2868e81b3 0x122406c8ae906f2)) (q (w 0x1d7c3be87bf073a 0xfc07982bf0aae 0xbc002802b004a 0x63a06cc4eb0982) (w 0x1dac09bc0f30372 0xac06c8557036a 0x94017803f000a 0xf3c13540d98982))) (q (q (w 0xaf4015418f95d2 0x131a0dcc03f000a 0xac040c1b90102 0x1a820f9c025000a) (w 0x6940d0867d083e 0x39a110c74d0caa 0x88e266814b0ede 0x10ea112c0d904f5)) (q (w 0x1d3c3af875507fa 0x89626080d9044a 0x140158081041d 0x3641128269004a) (w 0x75c15f4081805e 0x23b2040c0d90102 0xbb2025c4bf0096 0x294146821b0e06)))))))) (q (q (q (q (q (q (q (w 0x176c1b940d992da 0x52c06789dd19b6 0x3cc06c41d78306 0xfc2ea80050056) (w 0x75c26640d9804a 0x130411a823701b2 0x75e017808104d2 0xac00c80cf026d)) (q (w 0x9401f8243000a 0x4de260802f04d2 0x8dc0eb86f301b1 0x60c2608563026e) (w 0x366017808104d2 0xfc0798a870ea5 0x3642be802b004a 0x1aa206cc02f000a))) (q (q (w 0x1f140818b8b083e 0x26421f8237150e 0xac079818310b2 0x9401f8243000a) (w 0x29410d82ba826f 0x1b9a052c2430baa 0x6e443484c704e2 0xf2c0ff81370f1a)) (q (w 0x14012818304d2 0x6e606c8081005e 0x9c43b2832900ed 0x216443484c70e9e) (w 0x2a1c216843f068a 0x9401f80f309e2 0x1d4c1f687570e9a 0xac0dc808101b2)))) (q (q (q (w 0x262017c02f000a 0x1de3a68221046e 0x317a017c02f0bc5 0x2c3e64081887e) (w 0x8b4114849a81b3 0x89c55a82828373 0xfca0ebc86b03b6 0x83e2c1857f080a)) (q (w 0x3ea10dc02f0861 0x5d44b240fb837a 0xac079818503b6 0x8540214175800a) (w 0x856436821a837b 0x20820b3c16701b1 0x896260821b8ac2 0xfcc2008403054d))) (q (q (w 0x7a40e382630b02 0x259441d887303fa 0x83c27084d303b6 0x11bc22786390c66) (w 0x90c078818701da 0x3b60a181470296 0x7a6260890f0509 0x8940f480f301d9)) (q (w 0x90c26085230296 0x2c2c0b18c1881db 0x95c2b0868b068e 0x130407182430306) (w 0x3b40c4802f042a 0x38e0178167004a 0x243c32e825509e9 0x1bc07d88210de6))))) (q (q (q (q (w 0x60c012818d00f2 0x86c4a18523005e 0x13040a581470286 0x59c0718111005e) (w 0x38c0888189042a 0x1cfc2b0826881c7 0xbc07183910982 0x6dc50840ed804a)) (q (w 0x12d2071c0e301da 0x6aa076c02f044a 0x197c14682371276 0xb541eb88730d56) (w 0x1f5410981ed059e 0x90c07684c112de 0x9439c82150306 0x33a0a1c02f01c6))) (q (q (w 0x47439c414781c6 0x50c0a380e3004a 0xbc112826881c7 0x13040528256823b) (w 0xfc002802b023a 0x2fa052c0e3004a 0xa340f382ed059e 0x8dc120828301f6)) (q (w 0x23cc3ca879117d6 0xd4463411d804a 0x310c1d480af069a 0x213c332823707a2) (w 0x6f405f4035800a 0x13d405a84e3038e 0x3ec0dd823d03ce 0x76c12082850506)))) (q (q (q (w 0x1e403a811d006a 0x60c3fa806b00fa 0xfc002802b01e6 0x4c401a40b5804a) (w 0x3b405a890b0ac2 0x2940b385230982 0x85401781830352 0xfc002802b01e6)) (q (w 0x75a01ac02501c6 0x130410181750e06 0x1401580f301b2 0x2963e58025007e) (w 0x2d2067c035019d 0x7543fa824300de 0x148c06784c10ac2 0x3cc01a87cb014a))) (q (q (w 0x38c002802b007e 0x21b410a802f004a 0x29612f80b6806b 0xa0a05ac49f0ec5) (w 0x76c03c8285014a 0x113c10340418082 0x259441d80450422 0x12e407580f1030e)) (q (w 0x17c3ad40458982 0xd64368035005e 0x1060c480410319 0x10f42cc833902e5) (w 0x45c22f8b870872 0x174508841f06f2 0x1d3401a80df01e6 0x2d2052c0250e5a)))))) (q (q (q (q (q (w 0xd405282b501ce 0x2d6017875b0e9a 0x1d6c37185230089 0x116012872d005e) (w 0x1d3c02289430981 0x1d7c43680b5008b 0x13343b780a0816b 0x2d205bc0350296)) (q (w 0x21b4017880f04ae 0x7fc05082b4816b 0x33e0528035071a 0x39c3b1842319c1) (w 0xd41c681ff099a 0x28440c480250e5a 0x291c1c5867d019e 0xd41c681ff079a))) (q (q (w 0x294017830b016a 0x17402f873e814b 0xf341c5802f004a 0xd405a838d03fe) (w 0x1f0c0fb8a10819f 0x52c3eb8223016e 0x62205bc035004a 0x291c05280b7019e)) (q (w 0x29605a802f0616 0x1324113804f04d5 0xe340ff83cd0326 0x943eb8821009f) (w 0x49c0c48035005e 0x29410583cd0716 0xd405a838d03fe 0x114052c0250306)))) (q (q (q (w 0x16c1908172808b 0xe0422f8117170e 0x37c02e876d020e 0x114083882280b7) (w 0x2de01a80b500b6 0x2dc21080590569 0x2d4052803500b6 0x328c2604059808a)) (q (w 0x28440798189031a 0x166052818300b2 0x1cfc39980710e91 0xbc012804500b2) (w 0x3c0094045814a 0x114004c3050012 0x204543400f90da 0x1401587530442))) (q (q (w 0x12d40f9831a8027 0x3cc01a802f0026 0x3c01f80050056 0x4e01783db004a) (w 0x3c01a813700ed 0x16648584c0808b 0x4c022805b896a 0x11cc3b14013805e)) (q (w 0xe2c03681db0cfa 0x8841e784c11032 0xfc01580350eb6 0xbc012800f000a) (w 0x197420f809e808b 0x1eea038c1830206 0x10a4374819102ea 0x10fc244835d0856))))) (q (q (q (q (w 0xf3c62f8ae915ba 0xfc002802b01e6 0x10c05f4081804a 0x3ec12f81b903ce) (w 0x1d441208283050a 0x1e9433286610c9a 0x1fd403a807900de 0x130404080710296)) (q (w 0xac07985230306 0x203c0028025007e 0xd40078013008a 0x1ba40814013805e) (w 0xe2c11b848906ba 0x26403b84c915ba 0x4c1e6820b10b2 0x1401a802f0306))) (q (q (w 0xbc1ed4013801e 0x5d43a940438026 0x1fd441086f30346 0x10c17184c111e6) (w 0xbc01a81830026 0xfc002802b01e6 0x21b40048025001e 0x174079817c801f)) (q (w 0x62427481108027 0x9b41554043801e 0x8ac17a82f30a9a 0x41c01283df046e) (w 0x28407c4045860e 0x9dc4204071860e 0x1de0c18717031a 0x61441081a30de5)))) (q (q (q (w 0x206002802b0306 0x1fd404fc8f30981 0x1c403b81030102 0x74083805d008a) (w 0x94007802f0306 0xd2022c215006a 0x2b7203bc21505c6 0x1324097826b0742)) (q (w 0x2061e6809d10b2 0x31d40b980270879 0x131c4348b870812 0x37c009805d1422) (w 0x133401281890952 0xd410a8081008a 0x69c03b802f001e 0x854040802500ee))) (q (q (w 0x176017800f006a 0x3cc3fa82e3013d 0x174002802b007e 0x3c01781830102) (w 0x133410a8035004a 0x4c069400f808a 0xbe1e78c5f074a 0x10a022c14b0edd)) (q (w 0x1cc418082ff005e 0x3c3a68045004a 0x1ac462402f806a 0x1401580f30fea) (w 0x1140128731005e 0x2842017c00f0e9a 0x191406f8013121a 0x4e3a680450312))))))) (q (q (q (q (q (q (w 0x1d9a021c0c10981 0xac0798043005e 0x1cc40228013000a 0x9401a800f0e9a) (w 0x20741af87f0801f 0x65a009c1db0ea2 0xa3406f82f100ae 0xbe1218873050a)) (q (w 0x261441a8c4710f1 0x1b242d88180806b 0x169436b4043801e 0x1b642c88043008b) (w 0xfe436b4043801e 0x21b402184b480af 0x18a2021c00f0d96 0x17619b850714ae))) (q (q (w 0x1acc4c288350c51 0x1741998a5d0db6 0x1d7c3df81b5091e 0x155c1ee87cf0ffe) (w 0x178c40780250982 0x2dac30f405d901e 0x29743574077906a 0x1da04ec7bb0eb6)) (q (w 0x311c30f40778a0e 0xccc1848985013f 0x90c04e883500ee 0x1eec3e5848f0eb6) (w 0x24b41fc87ee80ef 0x1eec24780770c46 0x13042b087f10f96 0x2ec06b8b1880ef)))) (q (q (q (w 0x311c4c1819708ee 0x2d6441a8877029a 0x1f1408f83330912 0x21ba04ec5b10b4a) (w 0x4ca050c6411882 0x65c54180df0946 0x20d4050814d188e 0x125435440a59422)) (q (w 0x1ada05ac7530f86 0x4a41218a5d1882 0x27450880a5016a 0x1a1a04ec0430b62) (w 0x86421186ab006a 0x1d543da87d50fa6 0x16c450885a5013a 0x10c02e80770bc6))) (q (q (w 0x7c202ec86d096a 0xeb409c83f10486 0x253c50880df0332 0x141c4c289630116) (w 0x1dc2f184c100ba 0x176021886d096a 0x284400f85a51131 0x1ce439d838d0b62)) (q (w 0x1cfa00fc4f1004a 0x76203bc025052e 0x1dc1c886231132 0x17401287370e72) (w 0x1dc00f873680ef 0x1dc2f1805d004a 0x1d4c487802e803f 0x16415f402f804a))))) (q (q (q (q (w 0x130202ec01f00b3 0x17203bc2bf14ea 0x12b457e409d8b62 0x2d61fa878c814b) (w 0x5a404e8a110796 0xf2c1b2409d803e 0x2743c787d50fa6 0x17602e801f0b4a)) (q (w 0x27606c84bf09a9 0x29205bca030969 0x13044918811099e 0x1fbc62087ba814b) (w 0x2ee05a80a50fe2 0x2ec3e580a50f1d 0x178c31183911422 0x10e021805d003e))) (q (q (w 0x284425a855b0169 0x4fc41b80d90722 0x12d42d28558814b 0x7c0218837014a) (w 0x1454399404380ba 0x10c00f8cb9004a 0x16c440a401f804a 0x1cc117803c8087)) (q (w 0x1a9435986490d5e 0x176193844c807b 0x2a0a052c3650dad 0x203c15f40438086) (w 0x2ee1b580e4816b 0x2fe23880a3098d 0x3064e783e30995 0x22c60c80d50c3d)))) (q (q (q (w 0xac4119804f0942 0x11444ba84c91032 0xf3405488590132 0x21b402f40cf85c6) (w 0x35e04082fc81a7 0xc1c1bf859903bd 0x1b2071c00f01bf 0xba036c3cd0156)) (q (w 0x28440368671012a 0x130424480a30b4e 0x38c1bf82e30c46 0xbe51980d71466) (w 0x864347841f00c9 0xd4c3df87ff0632 0xafc2ab875f0ffa 0x178c2d88a110982))) (q (q (w 0x25403b85e2812b 0xae002802a812b 0x28e0078591016d 0x9e05780270a15) (w 0x2ea2055c80f09f1 0x5bc16e40898112 0x8dc30b89bb015a 0x2b6043898307a2)) (q (w 0x6bc4c2809f0d5d 0x34c3e5866506f6 0x7c0028089015a 0x21b402d80ab0146) (w 0x13042ae80cc8113 0x1a02044c08901b2 0x2a94490409f8a2e 0x8dc30b823505ea)))))) (q (q (q (q (q (w 0x9a42b180190d8a 0x7c36c80630da6 0x2d2c36586c10982 0x222031c00f0112) (w 0x239457d40a3820a 0x1efc3e7864b0032 0x7c015800514ea 0x155c03180890bc6)) (q (w 0x62055c4c10146 0x2be3aa874f015a 0x6400a80ad03a5 0x1e3c01a8478816f) (w 0xac05b87d30faa 0x53c3c64035803e 0x8043da40ad815a 0xd405680190fa6))) (q (q (w 0x28c2b180ab015e 0x178c260801f0056 0x2242d280630112 0x65c5368198806b) (w 0x2a0c1d34063800a 0x9401f801e8113 0x94580401f806a 0xbe2d2802e806b)) (q (w 0x169400f80950169 0x25627c880f0bc6 0x2354027c04f0d9d 0x25427c801f001e) (w 0x77c3b686728147 0xf3400b84c90632 0x7c00780250b62 0xf2c36240ab812a)))) (q (q (q (w 0x28c00784f90156 0x28e00786d711fe 0x28c5a5804f06ed 0x25427c801f001e) (w 0x1304067890a801f 0x3c04a84f9003e 0x4642a584fc809f 0x1db40bf833b0472)) (q (w 0xf344ba84c910b2 0x28c1d181e48147 0x2d340ca8923037e 0x7c01285b1079a) (w 0x5c18c86808157 0x86435285b1021e 0x1e741ea879f0f1a 0x2ac26085630e9e))) (q (q (w 0x25427c8025009e 0x2042ac400f801e 0x1fdc11d87f88157 0x157403887bd0eba) (w 0x13e404a800f0982 0x30ac26040ad803e 0x3e27c800f015a 0x13e00785e3009d)) (q (w 0x3c02785e30155 0xbc04a84f9003e 0x1dea007c01f012a 0x3c102802f8012) (w 0x1d22007c01f09f2 0x13e28184c705c2 0x1cfc260856101c1 0x178a04ac025001e))))) (q (q (q (q (w 0x7434f872d009e 0x943a38095003e 0x3e04a85a5001e 0x128200fc81309ed) (w 0xf3426489750bd2 0xf440138a1c809f 0x37a013c087183a 0xf341e140958d86)) (q (w 0x2b61c9873e8157 0x31a057c3930d9d 0xff403d40b788c2 0x1a1407f868a818f) (w 0xab400740cd8d02 0x34e126800e819f 0x3a06bc2d7001d 0x56400740df852a))) (q (q (w 0x38e0aa800e81c3 0x3a072c151001d 0xb6400740e782ae 0x3b60a9800e81d7) (w 0x3a078c2c7001d 0xb0400740f9859a 0x416456800e81f7 0x3a087c8b3001d)) (q (w 0xecc007411192fa 0x4660678b5a822f 0x3a08ec97b001d 0x2dbc00741279266) (w 0x4be5ec800e8253 0x3a068c0d1001d 0x2a74007413191b2 0x4de4a5800e8267)))) (q (q (q (w 0x3a09fc2cb001d 0xf14007414394e2 0x52e0ad800e828f 0x3a0a6c3eb001d) (w 0x221c007412b8256 0x546104800e829f 0x3a0a9c3ff001d 0x11140074135826a)) (q (w 0xe601c800e82ab 0x3a0abc24b001d 0x227c0074159865a 0x3e0e7800e82b7) (w 0x1a7a020c0cf0081 0x26e3a387490136 0x33e27384e503d5 0x4dc087864f0dd5))) (q (q (w 0x4de07380e10272 0x3340b3c4490171 0x5a606b8b08819b 0x1cd425e81411131) (w 0x26c39c4141802e 0x5be27f83a88137 0x1cda0b9c21f01e1 0x5d63a187491126)) (q (w 0x25ba0bec3ed0905 0x132009c90f0026 0xf44279814b03f2 0x1e543328135183a) (w 0x1304035807d00de 0x1a2a026cc190466 0x30640268163005a 0x2b426084b50ac2))))))))) (q (q (q (q (q (q (q (q (w 0x130405780b50982 0x1e544ef8664805b 0xbba026c07d00de 0x2d402f8c191262) (w 0xb61fe802d000a 0xb406b812705e1 0x17e0fd8252805b 0x2b611b80d705a5)) (q (w 0xa34150881515cd 0x163c05482f10f96 0x2b2400b88af0b4e 0x1b3c3f884b90f2a) (w 0x35c01681390982 0x147a05ac4c10726 0x310c05683d112e6 0xf5c0c5865300d6))) (q (q (w 0x2d435f84b90e66 0x73401681390982 0x1340c540ad87fa 0x15041ca404d8272) (w 0xb3c07d80eb0a72 0x1fc402687ef150a 0xb426086cf1832 0x13041c9830b015a)) (q (w 0x137c1fe843107fa 0x19142bb402d8982 0x2b620b83bc809b 0xb205ac1230319) (w 0x16c401641238b4a 0x5fe2308742824f 0xb20c0c5bb0969 0x60436c4183816a)))) (q (q (q (w 0x60c3628563005a 0x1db419141818982 0x172403d41858702 0x604260807d0f3e) (w 0x1f4127879e80f7 0x8fa0c4c1810982 0x8dc2398681160e 0x62410e85b1002e)) (q (w 0x1f4091879d00f6 0x13040c088f3005a 0x1b142dd84ec80f7 0xb4260807b0db2) (w 0x48e20b807e80f7 0xff426084610ffd 0xcbc55180008303 0x12f41a2841b028a))) (q (q (w 0x600b801b0282 0x19741288149075d 0x40c7866d0c9a 0x1340c385b1002e) (w 0x6041fe838d09e2 0x1bc03c807500d6 0x148c260807b016a 0xff41de802d0b4a)) (q (w 0x6e61f865c8003 0x1363e2811f150d 0x1d61e8816f1885 0x19740268c410cbd) (w 0xe2c323404d8cda 0xd2c0268319079a 0x1ac03780750cda 0x140400b80f30306))))) (q (q (q (q (w 0xb426085a50b62 0x1f52026c00100f6 0x5c079811f0362 0x16c42d280d907ee) (w 0x1bc0c7801a80f3 0x1e40388a2d00d6 0x402685b1002e 0x6016807b0982)) (q (w 0x1b4c00086bd0059 0x3104022401b8002 0x1b1c01686d90d96 0x11600086c9024e) (w 0x19cc3b6832306f1 0x169447f86d70632 0x6c09386c7008a 0x6000802d00f6))) (q (q (w 0x1304399856309a1 0x17240bf401b8002 0x11600084c10e92 0x1ce439b8c410c75) (w 0x1362d880170e92 0x1a7c39b848902f9 0x1724026801d1302 0x140c2d880170e92)) (q (w 0x435f801b008a 0x6e2d98001805a 0x2016c5b50001 0x98400040458b52) (w 0x1342948000809b 0x26ac557817880e3 0x16e43dd88d70fe2 0x11400d87ef0f52)))) (q (q (q (w 0x1c4260804d0ac2 0x2ba016c001005a 0xb441784c10036 0x26ec0af40018002) (w 0x1c8414c8237160e 0x3c47c80368037 0x52a00dc01b026a 0x42c0b1802d82d2)) (q (w 0x9c46338868806f 0xaac081826f00ce 0x41c0f182f10466 0xb8c01b80eb001e) (w 0xfc07985a50036 0x16403b80010056 0xd741d5400f804a 0xde3fa848700d6))) (q (q (w 0x1161e9816102f5 0x6434783e10261 0xafc2ab87cf002a 0x4260804502ca) (w 0x5a458389dc802b 0xda022c6850cba 0xfb409e842d063e 0xff40cf81a1008a)) (q (w 0xac012803f01e6 0x96c1b2847c806f 0x194024841f087e 0x3c00285a5006e) (w 0x9401f80f3002a 0x19a201bc0010056 0x2a1c0d0843f18be 0x108c347841f00ca)))))) (q (q (q (q (q (w 0x1ffc3df85a50ffa 0xfc07980370aae 0xac2608015004a 0xff4218800f0002) (w 0x5a4006808c802b 0x13240e8810b10fe 0x41c5438102806f 0x3cc119843f006e)) (q (w 0xf34055885905c6 0x9400d803f0132 0x4015800f002a 0x3c14484c0801f) (w 0x33140af401587fa 0xe7a00dc1590e42 0x6e00d82e50252 0xde36c85c908c1))) (q (q (w 0x185a024c0d705e1 0x1b4c052801901a2 0x1b64365801b006e 0x172404a82888037) (w 0x4007801b0db2 0x61400d40378982 0x542608001001e 0x5418c8672802b)) (q (w 0xfc01b86d711fe 0x4015800f004a 0x3e0e081528003 0x560cc808f032d) (w 0x21e200dc20d02a5 0x21dc375862919b2 0x3bc240403790de 0xec453283ed091e)))) (q (q (q (w 0x1a2c342869501ea 0xa2c33a867b0d02 0x1361fe8167019a 0x1a1c3e580e901fd) (w 0x1343c787390f6a 0x544007404d8b4a 0x2a0c092400f8002 0x4740074065802e)) (q (w 0x28443140678002 0x187c38585b10b4a 0x38408c81c90396 0x54a038c00101ce) (w 0x94033405180a2 0x4142d2806480cf 0x13040008025001e 0x33c3e3407780ce))) (q (q (w 0x1341fe85950fca 0x19c00b807705de 0x3c09f80b3020a 0xbd2026c0250002) (w 0x19e012823702e2 0x4c3e780db0f1d 0xe3c2ca829b05d2 0x13602681228027)) (q (w 0xc00a80830331 0x2a001c001009a 0x714385813715fa 0x4640e081c90396) (w 0x400180e701c2 0x1362d880588017 0x29d41c781770815 0x1c190804880b3))))) (q (q (q (q (w 0x1265c7805902c6 0x5dc3da81670d09 0x16603285a51216 0x13400b85950092) (w 0x130400180e50016 0x1a2a001c0250002 0x1fc43f7881505be 0xafc2b080350f96)) (q (w 0x217426085a70b62 0x15040f5400b8002 0x71429c836d0e16 0x7040e481cb1806) (w 0x39c07280e10232 0xd62d3800107fa 0xd742ca84850781 0xd4045885b1232))) (q (q (w 0x39409c80030b4e 0xd6000800b07fa 0x16c407380e10225 0x22c19c813a8093) (w 0x2c07080350092 0x1ce2005c0030002 0xd62ca831d02d6 0x5c27885a50086)) (q (w 0x1864005813f004a 0x10dc34240438002 0x24a024cb510892 0x1824030837100d6) (w 0xa0c1ae82f90242 0x112c2218481008e 0x1a1c1f688bd01d2 0x1ce4355896f0f6a)))) (q (q (q (w 0xd423a846d0092 0xff42918017071a 0xd8c19940478b2a 0x11c2b087bb0f96) (w 0x3c2ca86190086 0x9400580170982 0x409f80031306 0xba40ae87b48087)) (q (w 0xeac1d6835d07fa 0x674018894f0b2a 0x409f80430116 0x9400580170006) (w 0x15840384031813a 0xc4260810f02ee 0x9243da40438002 0x1eea01ac177006a))) (q (q (w 0x11942d283090666 0x1a1c2d28426808f 0x11c3ea87390f96 0x9400b80350ac2) (w 0x39402189850b2a 0x1304001800b0062 0x331403240038002 0x5408280d70022)) (q (w 0x13040a8800f022e 0x6640148005004a 0x2e0018001032e 0x540ac8cc50021) (w 0x940318b3d00ca 0x6a00ac197000a 0x5407b801b80a2 0x66401284c10016))))))) (q (q (q (q (q (q (w 0x2e0018001032e 0x3ac06a81ef025d 0x56012806306de 0x3dc0ab8c051109) (w 0x56c4c181c3002a 0x664014800b071a 0x2e0018001032e 0x5da00ac02500b1)) (q (w 0x43c37580318ac6 0x197201ac0e701c2 0x640bb86a9035e 0x1e3c01887b48033) (w 0x5401a8b8f0032 0x5600280e50056 0x394070852b0231 0x6b4342403181ce))) (q (q (w 0x334c2ab81770d52 0x1ed201acc0707a2 0xd43ea86ab0366 0xac0188963129e) (w 0x5407283fd0272 0x130400080030016 0xc540438074806b 0x10cc0bb8c050a7e)) (q (w 0x43c08c81c50382 0x130400a8035130a 0x2c07280e701c2 0x1a1200ac0030002) (w 0x1aa400c81ad171e 0x12c0bb810f0f6a 0xc00580e5002a 0x70407c40038002)))) (q (q (q (w 0x56007801a8017 0x2c400cc3df018d 0xbd44e881f500d2 0x13044c18231198a) (w 0x35c008813f02a2 0xa4007811d022e 0x400181970332 0x1b42184011804a)) (q (w 0x2da01ac0030b4a 0x166401a81e5079a 0x474008867107fa 0x94260800f027e) (w 0x40cb81990052 0x42400d400f8006 0x40cb8199004a 0x30c0a14011801e))) (q (q (w 0x3c0088115167a 0x65c0cc8029004a 0x41400a400f8002 0x65c0cc8029001e) (w 0x2bf2007c001004a 0x3840e280118382 0x400780e7002b 0x190c09b88768037)) (q (w 0x2bf2014c0e701c2 0x3c0708cc5048e 0x1694185800102b2 0x39c0708010806b) (w 0x16941858001001e 0x1a140d986948023 0x10fc28180b9007a 0x942d380c1002e))))) (q (q (q (q (w 0xf61fe890b0b32 0xf4021c931000d 0x13042d280350022 0x56400780e50272) (w 0x1a008c0010006 0xf201ac159198a 0x39409c84c10b4a 0x3c0088029006a)) (q (w 0xa402180010006 0x400781590022 0x323416780528023 0x21dc099814d00ce) (w 0x43c0e081c90396 0x3c07380e501c2 0xd60008011004a 0xd4198801903c9))) (q (q (w 0x39400185990982 0x660088001001e 0x3ec2d8830b0075 0x219201ac5250586) (w 0xcfc2f484a1081a 0x3942d881e1021a 0xee0018001001e 0x158c399847b0d01)) (q (w 0xd401d8017057e 0x9426080190036 0x3c07280030b32 0x130404b80110002) (w 0x374190812c8023 0x66c010816d08d2 0x39400d801981fa 0x5a4000800f01ce)))) (q (q (q (w 0xa200dc0030022 0x440b4801b0032 0x3c07380e50006 0x3ec16240118002) (w 0x2b434d89968033 0x20200cc00f0032 0x6405485a500da 0x1d0a00cc0110006)) (q (w 0x1ff434787ff0846 0x137400b82bf0aae 0x130429280fb132e 0x9407280c90032) (w 0xc0088001001e 0x2a41e681e48037 0xc2cc80190022 0x66000800f01ca))) (q (q (w 0x6600c801b0159 0x187c32180a30c51 0x5dc2b0855d0aae 0x644c2810f0382) (w 0x3c07080e70022 0x626080010006 0x41c840038c46 0x4600085e2801f)) (q (w 0x1cda00cc0410f29 0x10d43e5401b933a 0x1f0a010c6870fa6 0x10442e6878d00ba) (w 0x104201ac02b010a 0xee00084c10082 0x104452184350195 0x250c00c403d802e)))))) (q (q (q (q (q (w 0xea00cc4c10002 0x3c012827d0022 0x874239403b8e3a 0x1a2c3f784b5031a) (w 0xec00880030982 0x41c880170526 0x104260403b804a 0xa4c01d80418002)) (q (w 0xe44363403b804a 0x19cc36786d7086a 0xc00084c10076 0x119c39b403b8022) (w 0x1ce400e869f1292 0x19ec3a387490036 0x4001803b0d7e 0x3c01e401b804a))) (q (q (w 0xc01284c10022 0x4418e8020803b 0xc00780171506 0x6c09f80250982) (w 0xf6008805a8077 0x4fc01e804f0861 0xec01ec0030022 0x15a200dc01b003a)) (q (w 0x6c39f8561004a 0x6e00880250982 0xa0a01dc4b30d15 0x10e11882f5051a) (w 0x44dd805f0071 0x1304012801b007e 0x11c021814a808f 0x1304085803b03b6)))) (q (q (q (w 0x6c002827d007e 0xee00085e3004a 0x4d4021c4130969 0x1a2c20881a50cca) (w 0x3ac51b80470d9e 0x6c00085e30076 0x441c3403b8006 0xd404f40478ed2)) (q (w 0x142ca803f0112 0xa0429a828e806b 0x8c466080d30072 0x8c1d582eb014e) (w 0xc4507894f00d2 0x260c062856701ce 0xd40ad8afb010e 0xac260848b180e))) (q (q (w 0x9400d803b027e 0x8e00180110002 0x40452180bd0821 0x9c28684b50e56) (w 0xfc01584c1046e 0x401d80250022 0x6c00280031506 0x301c01040238046)) (q (w 0xac26080030046 0x6c01d813f007e 0xf2010c011004a 0x6c01f8021003a) (w 0x1304023803b004a 0x5c07980188037 0x66344800f02ea 0x1ce43e580f30081))))) (q (q (q (q (w 0xa44e48146803b 0x8600d8001171e 0x2a011c15b0865 0x2e00a89c901be) (w 0x6c0828b8f0002 0x1ff410b879c802b 0x2c01040278fde 0x6c0828001171e)) (q (w 0x2c1c0b4815e8017 0x5640a540298036 0xc600d8129198a 0xb600d8b070059) (w 0x6601280110031 0x4e451281551831 0xd607980010fea 0x26c201dc1010969))) (q (q (w 0x1f2a01ec7eb0c96 0x1f401e8035003e 0xac00284c101e6 0xec1228025007e) (w 0x6401480eb1276 0xc4260890b0036 0x4d401640058022 0x4a002c0050033)) (q (w 0x1292009c4c1004a 0x130465386bb045e 0x2f3c57e401f804a 0x2c2c181812b0222) (w 0x12e2014c01b01d6 0xdf4365878f11c2 0x5c2608623000a 0xa401280010722)))) (q (q (q (w 0x1600280290e42 0x16002876900fd 0x2e3c01b80e11391 0xa6002801b020a) (w 0x4fc01480110025 0x1cc0ee4013800a 0x19b2014c4c1194e 0xed400184bb004e)) (q (w 0x1654005838f0022 0x4fc26080130056 0x4dc0a3400b800a 0x5401988a101b2) (w 0x2c0008b8f152a 0xe2009c0050036 0x2304039896503f6 0xdf432f87cb0f1e))) (q (q (w 0x5c260813f0136 0xc00085e3004a 0x2c0b18013001e 0x6a001c01b000a) (w 0xe0c460400f82d2 0x58c0098003001e 0x6c002813f0016 0x2c1c00780068007)) (q (w 0x87c0a740058036 0x1e00080e302aa 0x2e012801d0d95 0x53c07880ed0381) (w 0x14075800101be 0xb4075893b000e 0x1bc00f40058036 0x130438e8ca71912)))))))) (q (q (q (q (w 0x10c4002c011000a 0x226402a40078022 0xe4401286230e92 0x324c357400f8002) (w 0x3c07980410f76 0x941c880170016 0x5ca007c0010bc6 0x3ac58583030256)) (q (w 0x3c02b40138036 0x5c31185e30016 0x165401280010722 0x6400987210026) (w 0xe4c30f4007800e 0x21dc4ee85cd0022 0x4140ad81c90396 0x13040018007130a))) (q (q (w 0x58c0a540038036 0x6c0018169020e 0x10a002c005000f 0x160008005000e) (w 0x2c1c02285cd0e15 0x6c0b4811b0122 0x178c1dc8028800f 0x32246538025002e)) (q (w 0x2e00080070722 0x2c08089850045 0x6c3b48005020a 0x17a400680ba8017) (w 0x2c1c08163009e 0x1da42f18007017e 0x4fc00d800302d2 0x82003c001000a)))) (q (q (w 0x341238bcf15fa 0xc0b480c9160e 0x2e002813f0036 0x130428680070969) (w 0x13bc15b40078002 0x7040e280f101f2 0xde44c2815b01be 0x41400580bf000e)) (w 0x400d8003000a 0x42eb80090003 0x42ae802e8007 0x2608003096a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h80 h86 h87 h95 h96 h109 h123 h126 h128 h184
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4165,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1037,(R u34 Z2119 34),(R u63 Z3269 63)⟩,⟨Z330,(R (R Z1364 u59 59) u155 155),(R Z2297 u173 173),Z3928⟩,⟨Z545,(R u98 (R u65 Z1692 65) 98),(R u123 Z2634 123),Z4010⟩,⟨(R Z723 u80 80),(R u98 Z1942 98),(R (R Z2935 u59 59) u185 185),Z4098⟩⟩,⟨⟨(R u65 Z115 65),(R Z1153 u151 151),Z2181,Z3632⟩,⟨Z386,(R u96 Z1432 96),(R (R Z2380 u109 109) u126 126),Z3945⟩,⟨Z585,Z1751,Z2699,(R Z4028 u87 87)⟩,⟨Z779,Z1997,(R Z3017 u126 126),(R Z4114 u109 109)⟩⟩,⟨⟨(R u1 Z205 1),Z1247,Z2224,Z3854⟩,⟨(R u65 Z443 65),Z1481,(R Z2460 u176 176),Z3965⟩,⟨Z628,Z1799,Z2753,Z4045⟩,⟨(R u82 (R u65 Z862 65) 82),Z2039,(R (R Z3096 u59 59) u188 188),(R Z4130 u109 109)⟩⟩,⟨⟨Z262,(R u18 Z1299 18),Z2257,Z3910⟩,⟨Z516,(R u63 Z1568 63),(R u34 (R u18 Z2551 18) 34),Z3984⟩,⟨(R Z669 u109 109),Z1866,(R u63 Z2824 63),Z4062⟩,⟨(R Z964 u87 87),Z2059,(R Z3200 u190 190),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1069,(R u98 Z2148 98),Z3318⟩,⟨Z341,(R u123 Z1387 123),Z2329,Z3933⟩,⟨Z551,(R u34 (R Z1729 u2 2) 34),Z2655,(R Z4015 u126 126)⟩,⟨(R Z747 u143 143),(R u98 Z1949 98),(R u123 Z2953 123),(R Z4102 u126 126)⟩⟩,⟨⟨(R u65 Z125 65),Z1186,(R (R Z2193 u59 59) u171 171),Z3642⟩,⟨(R Z401 u80 80),(R u96 Z1439 96),(R u63 Z2392 63),(R Z3951 u109 109)⟩,⟨Z599,Z1764,(R Z2722 u181 181),(R Z4032 u87 87)⟩,⟨Z786,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3051 123) 127),Z4118⟩⟩,⟨⟨(R u65 Z221 65),Z1262,Z2230,Z3896⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3971 u109 109)⟩,⟨Z633,(R u98 Z1826 98),Z2776,(R Z4049 u126 126)⟩,⟨(R u82 Z901 82),Z2043,(R u63 Z3125 63),Z4134⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u82 Z1319 82),Z2262,Z3914⟩,⟨Z522,(R u63 Z1573 63),(R u98 (R u82 Z2577 82) 98),Z3992⟩,⟨(R Z695 u142 142),Z1894,Z2897,Z4081⟩,⟨(R u18 Z981 18),Z2065,(R u63 Z3235 63),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1077 18),(R u98 Z2158 98),Z3328⟩,⟨Z353,Z1398,Z2333,Z3937⟩,⟨Z559,(R u98 Z1735 98),Z2678,(R Z4020 u87 87)⟩,⟨Z761,Z1971,Z2969,Z4106⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1225 96),Z2200,Z3670⟩,⟨(R Z405 u80 80),Z1455,(R u63 Z2399 63),Z3956⟩,⟨(R Z614 u80 80),Z1777,Z2733,Z4037⟩,⟨Z795,Z2016,(R u127 (R u123 Z3061 123) 127),Z4122⟩⟩,⟨⟨(R u65 Z232 65),Z1274,Z2240,(R Z3900 u87 87)⟩,⟨Z471,Z1507,Z2499,Z3976⟩,⟨Z647,(R u98 Z1836 98),(R u63 Z2808 63),Z4054⟩,⟨(R u82 Z914 82),Z2047,(R u63 Z3135 63),Z4138⟩⟩,⟨⟨Z309,(R u82 Z1329 82),Z2268,Z3918⟩,⟨Z529,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2594,(R Z3997 u109 109)⟩,⟨Z707,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),Z4086⟩,⟨(R u82 Z1008 82),Z2083,(R u63 Z3240 63),(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1140,Z2170,Z3496⟩,⟨(R Z379 u136 136),(R u96 Z1421 96),Z2370,Z3941⟩,⟨Z564,(R u98 Z1740 98),Z2691,(R (R Z4024 u87 87) u109 109)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z1984 u167 167),Z2984,Z4110⟩⟩,⟨⟨Z184,(R (R Z1231 u86 86) u87 87),(R u123 Z2212 123),Z3774⟩,⟨(R u1 Z424 1),(R Z1471 u157 157),Z2446,(R Z3960 u126 126)⟩,⟨Z618,Z1790,(R (R Z2748 u119 119) u125 125),Z4041⟩,⟨(R u18 (R u1 Z836 1) 18),Z2021,Z3071,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1285,Z2253,Z3906⟩,⟨Z498,(R u96 Z1529 96),Z2525,(R Z3980 u126 126)⟩,⟨Z658,(R u98 Z1840 98),(R u63 Z2817 63),Z4058⟩,⟨Z934,Z2054,(R u63 Z3139 63),Z4144⟩⟩,⟨⟨Z317,Z1343,Z2273,(R Z3922 u87 87)⟩,⟨Z541,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u59 59) u179 179),Z4002⟩,⟨(R Z718 u80 80),(R u98 Z1932 98),(R Z2911 u128 128),Z4092⟩,⟨(R u82 Z1012 82),(R Z2112 u109 109),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R Z4161 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4166 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R u34 Z2122 34),(R u63 Z3270 63)⟩,⟨Z331,(R (R Z1366 u59 59) u155 155),(R Z2299 u173 173),Z3929⟩,⟨Z546,(R u98 (R u65 Z1694 65) 98),(R Z2643 u119 119),Z4011⟩,⟨Z724,(R u98 Z1943 98),(R (R Z2938 u59 59) u185 185),Z4099⟩⟩,⟨⟨(R u65 Z116 65),(R Z1154 u151 151),Z2183,Z3635⟩,⟨Z391,(R u96 Z1433 96),(R u63 Z2385 63),Z3948⟩,⟨Z593,Z1752,Z2700,(R Z4029 u87 87)⟩,⟨Z781,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3045 123) 127),Z4115⟩⟩,⟨⟨(R u1 Z206 1),Z1248,Z2227,Z3866⟩,⟨(R u65 Z446 65),Z1490,Z2472,Z3968⟩,⟨Z630,(R u34 Z1800 34),Z2755,Z4046⟩,⟨(R u82 (R u65 Z864 65) 82),Z2040,(R u123 Z3105 123),(R Z4131 u109 109)⟩⟩,⟨⟨Z275,(R u18 Z1303 18),Z2258,Z3911⟩,⟨Z518,(R u63 Z1569 63),(R u34 (R u18 Z2557 18) 34),Z3985⟩,⟨(R Z670 u109 109),Z1867,(R u63 Z2826 63),Z4063⟩,⟨(R Z966 u87 87),Z2060,(R Z3201 u190 190),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1070 u86 86) u87 87),(R u98 Z2152 98),Z3319⟩,⟨Z344,(R Z1388 u95 95),Z2330,Z3934⟩,⟨Z555,(R u98 Z1730 98),Z2664,(R Z4016 u126 126)⟩,⟨(R Z748 u143 143),(R u98 Z1950 98),(R Z2963 u125 125),Z4103⟩⟩,⟨⟨(R u65 Z126 65),Z1188,(R (R Z2195 u59 59) u171 171),Z3644⟩,⟨Z402,Z1444,(R u63 Z2394 63),Z3952⟩,⟨Z607,Z1765,(R Z2724 u181 181),(R (R Z4033 u87 87) u126 126)⟩,⟨Z788,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z4119⟩⟩,⟨⟨(R u65 Z225 65),Z1267,Z2232,Z3897⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3972⟩,⟨Z634,(R u98 Z1827 98),Z2782,Z4051⟩,⟨(R u82 Z903 82),Z2044,(R u63 Z3126 63),Z4135⟩⟩,⟨⟨Z300,(R u82 Z1323 82),Z2265,Z3915⟩,⟨Z524,(R u96 Z1643 96),(R u98 (R u82 Z2583 82) 98),Z3994⟩,⟨Z703,(R Z1900 u109 109),Z2898,Z4082⟩,⟨(R u18 Z985 18),Z2070,(R u63 Z3236 63),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1081 18),(R u98 Z2160 98),Z3473⟩,⟨(R Z375 u136 136),Z1402,Z2339,Z3938⟩,⟨Z561,(R u98 Z1736 98),Z2679,(R Z4021 u87 87)⟩,⟨(R (R Z771 u80 80) u95 95),(R Z1979 u167 167),Z2971,Z4107⟩⟩,⟨⟨Z159,(R u96 Z1226 96),(R u123 Z2204 123),Z3706⟩,⟨Z406,Z1464,(R u63 Z2401 63),Z3957⟩,⟨Z615,Z1778,Z2736,Z4038⟩,⟨(R Z802 u32 32),Z2018,(R u127 (R u123 Z3062 123) 127),(R Z4123 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z1280,Z2242,Z3901⟩,⟨Z486,Z1509,Z2511,Z3977⟩,⟨Z650,(R u98 Z1837 98),(R u63 Z2811 63),(R Z4055 u109 109)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2051,(R u63 Z3136 63),Z4139⟩⟩,⟨⟨Z310,(R u82 Z1331 82),Z2269,Z3919⟩,⟨Z531,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2615 u59 59) u179 179),(R Z3998 u109 109)⟩,⟨Z714,(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),Z4088⟩,⟨(R u82 Z1009 82),Z2086,(R u63 Z3244 63),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1142,Z2172,Z3524⟩,⟨Z382,(R u96 Z1425 96),(R (R Z2376 u109 109) u126 126),Z3942⟩,⟨Z565,(R u98 Z1742 98),Z2695,(R Z4025 u87 87)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1985,Z2989,Z4111⟩⟩,⟨⟨(R Z190 u66 66),Z1235,(R u123 Z2216 123),Z3800⟩,⟨(R u65 Z434 65),(R Z1473 u157 157),(R Z2456 u176 176),Z3962⟩,⟨Z621,Z1791,(R Z2749 u119 119),Z4042⟩,⟨(R u18 (R u1 Z838 1) 18),Z2025,(R (R Z3092 u59 59) u188 188),(R Z4127 u109 109)⟩⟩,⟨⟨Z244,Z1286,Z2254,Z3907⟩,⟨(R Z509 u66 66),(R u96 Z1538 96),Z2537,(R Z3981 u87 87)⟩,⟨(R Z666 u109 109),(R u98 Z1841 98),(R u63 Z2820 63),Z4059⟩,⟨Z935,Z2055,(R u63 Z3140 63),Z4146⟩⟩,⟨⟨Z319,Z1349,Z2274,Z3923⟩,⟨Z542,(R u34 (R u1 Z1668 1) 34),(R u123 Z2622 123),Z4004⟩,⟨(R Z719 u80 80),(R u98 Z1936 98),Z2912,Z4094⟩,⟨Z1023,(R Z2115 u109 109),(R u63 Z3265 63),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4167 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u34 Z2125 34),(R u63 Z3272 63)⟩,⟨Z333,(R (R Z1367 u59 59) u155 155),(R Z2300 u173 173),(R Z3930 u109 109)⟩,⟨Z547,(R u98 (R u65 Z1695 65) 98),Z2647,Z4012⟩,⟨Z726,(R u98 Z1944 98),(R u123 Z2940 123),Z4100⟩⟩,⟨⟨(R u65 Z117 65),(R Z1155 u151 151),Z2185,Z3639⟩,⟨Z398,(R u96 Z1437 96),(R u63 Z2388 63),Z3949⟩,⟨Z594,Z1754,Z2706,(R Z4030 u87 87)⟩,⟨Z782,(R Z2006 u111 111),(R u127 (R u123 Z3049 123) 127),Z4116⟩⟩,⟨⟨(R u1 Z211 1),Z1251,Z2228,Z3868⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),(R (R Z2482 u111 111) u128 128),Z3969⟩,⟨Z631,(R u34 Z1801 34),Z2767,Z4047⟩,⟨(R u82 (R u65 Z866 65) 82),Z2041,(R u123 Z3107 123),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨Z288,(R Z1311 u154 154),Z2259,Z3912⟩,⟨Z519,(R u63 Z1571 63),(R u34 (R u18 Z2560 18) 34),Z3986⟩,⟨Z671,Z1875,Z2859,(R Z4064 u126 126)⟩,⟨Z970,Z2063,(R u63 Z3232 63),(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1072 u86 86) u87 87),(R u98 Z2154 98),Z3325⟩,⟨(R Z347 u87 87),Z1394,Z2331,Z3935⟩,⟨Z556,(R u98 Z1731 98),Z2665,(R Z4017 u87 87)⟩,⟨(R Z749 u143 143),Z1958,Z2965,(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),Z1189,(R (R Z2196 u59 59) u171 171),Z3651⟩,⟨(R Z403 u80 80),Z1447,(R u63 Z2396 63),Z3954⟩,⟨(R Z612 u80 80),Z1766,(R Z2726 u181 181),Z4034⟩,⟨Z790,Z2011,(R u127 (R u123 Z3056 123) 127),Z4120⟩⟩,⟨⟨(R u65 Z227 65),Z1268,Z2233,Z3898⟩,⟨Z459,(R (R Z1499 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3974⟩,⟨Z645,(R u98 Z1828 98),(R (R Z2804 u86 86) u126 126),Z4052⟩,⟨(R u82 Z907 82),Z2045,(R u63 Z3127 63),Z4136⟩⟩,⟨⟨Z306,(R u82 Z1325 82),Z2266,Z3916⟩,⟨Z525,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u98 (R u82 Z2586 82) 98),Z3995⟩,⟨Z704,(R Z1903 u109 109),Z2901,(R Z4083 u109 109)⟩,⟨(R u82 Z997 82),Z2076,(R u63 Z3238 63),Z4155⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1087 18),(R u98 Z2161 98),Z3488⟩,⟨(R Z377 u136 136),Z1403,Z2345,(R Z3939 u126 126)⟩,⟨Z562,(R u98 Z1737 98),Z2680,(R Z4022 u87 87)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z1982 u167 167),Z2977,Z4108⟩⟩,⟨⟨Z172,Z1227,(R u123 Z2206 123),Z3756⟩,⟨(R u1 Z417 1),(R Z1469 u157 157),(R u63 Z2402 63),Z3958⟩,⟨(R Z616 u80 80),Z1779,Z2745,Z4039⟩,⟨Z830,Z2019,(R u127 (R u123 Z3063 123) 127),(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1282,Z2250,Z3902⟩,⟨Z491,Z1510,Z2512,Z3978⟩,⟨Z652,(R u98 Z1838 98),(R u63 Z2814 63),Z4056⟩,⟨Z917,Z2052,(R u63 Z3137 63),(R Z4140 u126 126)⟩⟩,⟨⟨Z314,(R u82 Z1332 82),Z2270,Z3920⟩,⟨Z532,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2616 u59 59) u179 179),Z3999⟩,⟨Z716,(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),Z4090⟩,⟨(R u82 Z1010 82),Z2100,(R u63 Z3245 63),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1148,Z2174,Z3560⟩,⟨Z383,(R u96 Z1426 96),(R (R Z2378 u109 109) u126 126),(R Z3943 u87 87)⟩,⟨Z571,(R u98 (R Z1745 u66 66) 98),Z2696,(R Z4026 u87 87)⟩,⟨(R (R Z776 u95 95) u111 111),Z1988,Z3001,Z4112⟩⟩,⟨⟨(R Z191 u66 66),Z1236,(R Z2218 u111 111),Z3813⟩,⟨(R u65 Z437 65),Z1478,(R Z2458 u176 176),(R Z3963 u87 87)⟩,⟨Z622,Z1795,(R (R Z2750 u119 119) u125 125),Z4043⟩,⟨(R u18 (R u1 Z840 1) 18),Z2028,(R (R Z3093 u59 59) u188 188),(R Z4128 u109 109)⟩⟩,⟨⟨Z249,Z1288,Z2255,(R Z3908 u109 109)⟩,⟨(R Z510 u66 66),(R (R Z1551 u86 86) u126 126),Z2538,(R Z3982 u87 87)⟩,⟨(R Z667 u109 109),Z1852,(R u63 Z2821 63),Z4060⟩,⟨Z937,Z2056,(R Z3198 u190 190),Z4147⟩⟩,⟨⟨Z320,Z1355,Z2283,Z3924⟩,⟨Z543,(R u34 (R u1 Z1669 1) 34),Z2623,Z4006⟩,⟨(R Z720 u80 80),(R u98 Z1937 98),(R (R Z2933 u59 59) u185 185),Z4096⟩,⟨Z1025,(R Z2116 u109 109),(R u63 Z3266 63),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1048,(R u98 Z2145 98),Z3317⟩,⟨Z335,Z1370,(R Z2302 u173 173),Z3931⟩,⟨Z550,(R u34 Z1719 34),Z2652,Z4014⟩,⟨Z735,(R u98 Z1948 98),(R u123 Z2952 123),(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R (R Z2191 u59 59) u171 171),Z3641⟩,⟨(R Z400 u80 80),(R u96 Z1438 96),(R u63 Z2390 63),Z3950⟩,⟨Z595,Z1763,Z2719,(R Z4031 u87 87)⟩,⟨Z784,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),Z4117⟩⟩,⟨⟨(R u1 Z212 1),Z1260,Z2229,Z3895⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3970⟩,⟨Z632,(R u34 Z1802 34),Z2768,Z4048⟩,⟨(R u18 (R Z900 u2 2) 18),Z2042,(R Z3123 u128 128),Z4133⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u82 Z1316 82),Z2261,Z3913⟩,⟨Z521,(R u63 Z1572 63),(R u34 (R u18 Z2561 18) 34),Z3990⟩,⟨(R Z694 u142 142),Z1881,Z2862,Z4080⟩,⟨(R u18 Z972 18),Z2064,(R u63 Z3234 63),(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1075 u87 87),(R u98 Z2157 98),Z3327⟩,⟨(R Z349 u87 87),Z1397,Z2332,Z3936⟩,⟨Z557,(R u98 Z1732 98),Z2673,(R Z4018 u87 87)⟩,⟨(R Z750 u143 143),Z1959,Z2966,Z4105⟩⟩,⟨⟨(R u65 Z128 65),Z1192,(R u123 Z2199 123),Z3661⟩,⟨(R Z404 u80 80),Z1452,(R u63 Z2398 63),Z3955⟩,⟨(R Z613 u80 80),Z1769,Z2732,Z4036⟩,⟨Z792,Z2013,(R u127 (R u123 Z3057 123) 127),Z4121⟩⟩,⟨⟨(R u65 Z231 65),Z1271,Z2235,Z3899⟩,⟨Z460,Z1500,Z2488,Z3975⟩,⟨Z646,(R u98 Z1829 98),(R (R Z2805 u86 86) u126 126),Z4053⟩,⟨(R u82 Z909 82),Z2046,(R u63 Z3128 63),Z4137⟩⟩,⟨⟨Z308,(R u82 Z1328 82),Z2267,(R Z3917 u126 126)⟩,⟨Z528,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u98 (R u82 Z2587 82) 98),Z3996⟩,⟨Z705,Z1905,Z2904,(R Z4084 u109 109)⟩,⟨(R u82 Z1007 82),Z2077,(R u63 Z3239 63),Z4156⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1094 18),Z2166,Z3495⟩,⟨(R Z378 u136 136),Z1404,Z2368,Z3940⟩,⟨Z563,(R u98 Z1739 98),Z2690,(R Z4023 u87 87)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1983 u167 167),Z2978,Z4109⟩⟩,⟨⟨Z175,(R u96 Z1228 96),Z2211,Z3773⟩,⟨(R u1 Z423 1),(R Z1470 u157 157),Z2435,Z3959⟩,⟨(R Z617 u80 80),Z1789,(R (R Z2747 u119 119) u125 125),(R Z4040 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2020,(R u123 Z3068 123),(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1283,Z2252,Z3905⟩,⟨Z497,(R u96 Z1527 96),Z2513,Z3979⟩,⟨Z656,(R u98 Z1839 98),(R u63 Z2815 63),Z4057⟩,⟨Z922,Z2053,(R u63 Z3138 63),Z4142⟩⟩,⟨⟨Z316,Z1341,Z2272,Z3921⟩,⟨Z539,(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u59 59) u179 179),Z4000⟩,⟨Z717,(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),Z4091⟩,⟨(R u82 Z1011 82),(R Z2111 u109 109),(R u63 Z3246 63),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1151 u151 151),Z2175,Z3613⟩,⟨Z385,(R u96 Z1427 96),(R (R Z2379 u109 109) u126 126),Z3944⟩,⟨Z573,Z1746,Z2697,(R Z4027 u87 87)⟩,⟨Z778,Z1991,(R Z3016 u126 126),(R Z4113 u126 126)⟩⟩,⟨⟨Z194,Z1239,Z2223,Z3848⟩,⟨(R u65 Z440 65),Z1479,(R Z2459 u176 176),Z3964⟩,⟨Z625,Z1796,(R (R Z2752 u119 119) u125 125),Z4044⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,(R (R Z3094 u59 59) u188 188),(R Z4129 u109 109)⟩⟩,⟨⟨Z261,(R u18 Z1290 18),Z2256,Z3909⟩,⟨Z512,(R u63 Z1566 63),Z2539,Z3983⟩,⟨(R Z668 u109 109),Z1854,(R u63 Z2823 63),Z4061⟩,⟨Z951,Z2057,(R Z3199 u190 190),Z4148⟩⟩,⟨⟨Z328,(R (R Z1363 u59 59) u155 155),Z2294,Z3927⟩,⟨Z544,(R u98 (R u65 Z1689 65) 98),(R u123 Z2628 123),Z4008⟩,⟨(R Z721 u80 80),(R u98 Z1938 98),(R (R Z2934 u59 59) u185 185),Z4097⟩,⟨Z1027,Z2117,(R u63 Z3267 63),(R Z4164 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
