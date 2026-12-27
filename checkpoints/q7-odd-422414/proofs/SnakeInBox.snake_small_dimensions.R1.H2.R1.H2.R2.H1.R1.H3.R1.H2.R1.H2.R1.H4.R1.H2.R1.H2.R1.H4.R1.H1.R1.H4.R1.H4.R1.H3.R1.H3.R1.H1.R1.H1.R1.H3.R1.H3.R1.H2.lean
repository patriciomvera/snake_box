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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094042157) (lf 1777753) (lf 9663963152)) (node (lf 43433863667727) (lf 136901614280857) (lf 4722803383716721393744) (lf 136350046027806)) (node (lf 118207768879251) (lf 1630279) (lf 15906726093) (lf 136351925076026)) (node (lf 3468267126628559273998) (lf 113813011087502) (lf 16712016057) (lf 131957099724906))) (node (node (lf 2617434119) (lf 131953274978448) (lf 136903762043081) (lf 136349106503696)) (node (lf 97316511015049) (lf 103916399583387) (lf 8634112179769926238370) (lf 15436374118)) (node (lf 31338296188951) (lf 8486466154191170060422) (lf 132507057856689) (lf 16241942642)) (node (lf 53328528777241) (lf 132505178595529) (lf 16376496316) (lf 53328528777241))) (node (node (lf 110512261177481) (lf 3825639475) (lf 50033349713947) (lf 133051108442136)) (node (lf 5570224147) (lf 4228341815) (lf 128108608643271) (lf 827438)) (node (lf 32437673615379) (lf 50033081294923) (lf 1099011914909499570) (lf 15369683030)) (node (lf 1876149) (lf 1728595) (lf 3162371) (lf 1876149))) (node (node (lf 11476885643) (lf 279253966913847318) (lf 14832803997) (lf 133051376877596)) (node (lf 99516339658901) (lf 811075) (lf 1925227) (lf 126456051843126)) (node (lf 121506572230805) (lf 14832738445) (lf 2039991) (lf 131956428636256)) (node (lf 11879653513) (lf 16443449557) (lf 3342661) (lf 11879653513)))) (node (node (node (lf 1597575) (lf 4058562945784431853606) (lf 66526963769431) (lf 102264245534736)) (node (lf 113809185431687) (lf 9150418326558640242840) (lf 4722803383716452892704) (lf 12215148598)) (node (lf 118207768879239) (lf 56630687883271) (lf 7584211047) (lf 14362894422)) (node (lf 87421510402190) (lf 44535523123217) (lf 1121530463204868280) (lf 136355548954736))) (node (node (lf 10134560903) (lf 63225878470707) (lf 123709622493337) (lf 10200924184)) (node (lf 114908697043081) (lf 103366643761306) (lf 860261) (lf 16107462768)) (node (lf 101715094462601) (lf 5436416009) (lf 132506990739632) (lf 13825163342)) (node (lf 319523) (lf 132505178595473) (lf 1056879) (lf 319523))) (node (node (lf 900812294652559497) (lf 12685058227) (lf 4501428942933745811482) (lf 10469359644)) (node (lf 10403094675) (lf 4228309023) (lf 66528037642343) (lf 16107044910)) (node (lf 87421711769747) (lf 129206509461643) (lf 13724918087123332661300) (lf 133055269191766)) (node (lf 56628540153895) (lf 50033618214931) (lf 3350935) (lf 56628540153895))) (node (node (lf 112159850864778) (lf 12416639127) (lf 6510338135) (lf 100066161770526)) (node (lf 1237015) (lf 1859779) (lf 4501501008774590709802) (lf 136351656640566)) (node (lf 121508719730837) (lf 44535523139599) (lf 1892567) (lf 15704342629)) (node (lf 15637749897) (lf 9003002018649834406036) (lf 3342675) (lf 15637749897)))) (node (node (node (lf 1335443) (lf 1450033) (lf 66526963769417) (lf 9664413712)) (node (lf 711647915559436422) (lf 67623924949019) (lf 15101296848) (lf 1597603)) (node (lf 118208171532423) (lf 127007486189767) (lf 7449960527) (lf 1876163)) (node (lf 87421510402190) (lf 62128917192781) (lf 8255266907) (lf 87421510402190))) (node (node (lf 11208417415) (lf 133603213615283) (lf 136904298930329) (lf 113259898847256)) (node (lf 936828446616682632) (lf 12685107357) (lf 1941733) (lf 12214255662)) (node (lf 972878684850667668) (lf 13490512009) (lf 1990771) (lf 126457662455886)) (node (lf 1368227) (lf 132506252353737) (lf 1007679) (lf 1368227))) (node (node (lf 5033287691) (lf 16443187381) (lf 53332555817037) (lf 113260167282716)) (node (lf 14161207443) (lf 12617973936) (lf 132506789404841) (lf 12214362166)) (node (lf 102814874558603) (lf 6241787981) (lf 134706483601589) (lf 15435874394)) (node (lf 819747502366670982) (lf 1089987672217763986) (lf 3326245) (lf 819747502366670982))) (node (node (lf 25840603766799) (lf 66524279136297) (lf 6376087631) (lf 117658348077086)) (node (lf 47830433718279) (lf 1745091) (lf 129758144512202) (lf 117660227125306)) (node (lf 990895282651873428) (lf 4058707078016750108686) (lf 2039929) (lf 16241279077)) (node (lf 58827831894059) (lf 423386749323591750) (lf 3342691) (lf 58827831894059)))) (node (node (node (lf 1006706695) (lf 11879653521) (lf 119311441764505) (lf 126453501706256)) (node (lf 1771031555610981269512) (lf 4501284810151336165402) (lf 106993846205060452603936802) (lf 14362632278)) (node (lf 7896026202252887867526) (lf 118211393151111) (lf 7449731119) (lf 15705071722)) (node (lf 18144022437905) (lf 123709085573325) (lf 16443613373) (lf 18144022437905))) (node (node (lf 84122371432583) (lf 6863008549520194945170) (lf 9150562459341049888920) (lf 15369175064)) (node (lf 936845489248239752) (lf 12685058205) (lf 495453140528414758) (lf 13825065006)) (node (lf 32437673631771) (lf 15638143177) (lf 549502383035138098) (lf 136353267253326)) (node (lf 10773348927599370633250) (lf 8855446076609906966728) (lf 576527829895462974) (lf 10773348927599370633250))) (node (node (lf 13624254603) (lf 1499191) (lf 123709890928797) (lf 15369207836)) (node (lf 7748434236364146507923) (lf 1597507) (lf 9150666052579048063144) (lf 12214550582)) (node (lf 837755303000948874) (lf 14832771277) (lf 9150688575524852891828) (lf 16643981402)) (node (lf 7046897705) (lf 14564368595) (lf 3350935) (lf 7046897705))) (node (node (lf 43433863536651) (lf 12416639129) (lf 6375989279) (lf 126454441230366)) (node (lf 30238650327047) (lf 1745101) (lf 129207784521898) (lf 126456320278586)) (node (lf 18144022454287) (lf 114363102478534) (lf 576527279736946744) (lf 128658296356966)) (node (lf 128654337392778) (lf 14564384967) (lf 3219847) (lf 128654337392778))))) (node (node (node (node (lf 1138823) (lf 61026049810471) (lf 53332287348821) (lf 10939924496)) (node (lf 87420906365067) (lf 12416524441) (lf 3579091739248066953248) (lf 376867)) (node (lf 87421443301511) (lf 47834058006599) (lf 16175177933) (lf 13825065027)) (node (lf 3468267126078467915790) (lf 1712209) (lf 136905641238745) (lf 133056611369066))) (node (node (lf 4764917767) (lf 1466419) (lf 119311441666201) (lf 85772107743256)) (node (lf 114908697059465) (lf 846779546229620890) (lf 8929260084949279064226) (lf 15704342563)) (node (lf 3246879176145877778452) (lf 1646665) (lf 132507057660081) (lf 16643981379)) (node (lf 53328528777233) (lf 114912858284177) (lf 16376365244) (lf 53328528777233))) (node (node (lf 110512261243017) (lf 7852171315) (lf 67626072694811) (lf 136349643374616)) (node (lf 3422773267) (lf 4228341807) (lf 15638257863) (lf 1876014)) (node (lf 32437673615371) (lf 58829979639883) (lf 2007157) (lf 126458199326806)) (node (lf 125356406538402) (lf 50033618231379) (lf 3187075) (lf 125356406538402))) (node (node (lf 13624369291) (lf 279253416822489110) (lf 14832738461) (lf 136349911810076)) (node (lf 117108525703317) (lf 1630403) (lf 4501501009324950700106) (lf 128655075131446)) (node (lf 103914386186381) (lf 15906480269) (lf 1990887) (lf 133055940280416)) (node (lf 15637815465) (lf 14564368533) (lf 3162439) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 4058562945784431853582) (lf 53332287348761) (lf 13087408144)) (node (lf 113810124972175) (lf 1531963) (lf 123709890961617) (lf 12482723875)) (node (lf 100615985488019) (lf 98531217785703672605851654) (lf 7584211023) (lf 1597530)) (node (lf 10671571094) (lf 62128917192783) (lf 8255332459) (lf 136355683172466))) (node (node (lf 10134610055) (lf 92487031319405306755432466) (lf 136903762026649) (lf 100065759117336)) (node (lf 114910844559501) (lf 102816283967642) (lf 958565) (lf 16241279011)) (node (lf 119309428007061) (lf 14027399367) (lf 132506990543024) (lf 123159127523406)) (node (lf 352291) (lf 132506252353741) (lf 1056863) (lf 352291))) (node (node (lf 2885787659) (lf 16443154611) (lf 4501428942383386017818) (lf 100066027552796)) (node (lf 12013707411) (lf 4228243487) (lf 66527500754985) (lf 16241279022)) (node (lf 87421711769739) (lf 927853687049044106) (lf 16712114419) (lf 136353804124246)) (node (lf 30239724199943) (lf 63228026183699) (lf 3326217) (lf 30239724199943))) (node (node (lf 112160656171146) (lf 828762948696850582) (lf 6510338127) (lf 102265185058846)) (node (lf 30238247673875) (lf 11953940565911115726914) (lf 130307900334283) (lf 12482797626)) (node (lf 121508719730829) (lf 4058707078566841499718) (lf 1892535) (lf 15705350250)) (node (lf 1400875) (lf 1761367) (lf 3318163) (lf 1400875)))) (node (node (node (lf 1597587) (lf 62125695688749) (lf 66526963769369) (lf 123154966773776)) (node (lf 927820697673220230) (lf 67623924883483) (lf 15101264080) (lf 13825064995)) (node (lf 118209782210711) (lf 113812943986823) (lf 7449960495) (lf 15435874371)) (node (lf 18144022470681) (lf 62128917192777) (lf 8255266875) (lf 18144022470681))) (node (node (lf 13355901063) (lf 102816619585683) (lf 136903761928345) (lf 117657945423896)) (node (lf 7674638247921714299016) (lf 1548475) (lf 2007269) (lf 12482723886)) (node (lf 972878684850667656) (lf 14564335817) (lf 67627683438675) (lf 128656685744206)) (node (lf 1400995) (lf 123709085524113) (lf 909407) (lf 1400995))) (node (node (lf 2885902347) (lf 12685058197) (lf 53332555816989) (lf 117658213859356)) (node (lf 12013756563) (lf 1540280) (lf 136905372803273) (lf 13087719478)) (node (lf 102815008776339) (lf 14027432139) (lf 16712114389) (lf 15704342618)) (node (lf 1035927981128999074) (lf 1744981) (lf 3309863) (lf 1035927981128999074))) (node (node (lf 43432789811215) (lf 66524279136281) (lf 6376087583) (lf 10603937822)) (node (lf 47832447000599) (lf 1679561) (lf 129758144512170) (lf 12482986042)) (node (lf 990895282651873420) (lf 114912858300615) (lf 66528306077785) (lf 16242221170)) (node (lf 90068884532266470469812234) (lf 423386749323591702) (lf 3178869) (lf 90068884532266470469812234)))) (node (node (node (lf 1543626759) (lf 16174686377) (lf 123709622509769) (lf 128652524994576)) (node (lf 79724190736521) (lf 4501284809600976371738) (lf 106994141352965631956762658) (lf 737315)) (node (lf 7896026205551489900678) (lf 127007486173319) (lf 1974385) (lf 16107044931)) (node (lf 53328528793625) (lf 132505178595533) (lf 16443482301) (lf 53328528793625))) (node (node (lf 92919001325703) (lf 8929061901273753084066) (lf 51133398278219) (lf 126454038577176)) (node (lf 1204243) (lf 1548469) (lf 495453140528185382) (lf 14362001454)) (node (lf 50029859676187) (lf 14564270217) (lf 16443662563) (lf 14362034262)) (node (lf 1384611) (lf 8265082710607389065360) (lf 8658034801) (lf 1384611))) (node (node (lf 10403045515) (lf 31339772796967) (lf 15101305037) (lf 126454307012636)) (node (lf 86321931657363) (lf 581699) (lf 8855486620552901755048) (lf 123157516910646)) (node (lf 837756402512576650) (lf 15906513101) (lf 2040051) (lf 15369764960)) (node (lf 11879653543) (lf 14832804051) (lf 3178821) (lf 11879653543))) (node (node (lf 25840603750407) (lf 16711622839) (lf 1843297) (lf 128653464518686)) (node (lf 47832447049751) (lf 1876173) (lf 1941613) (lf 128655343566906)) (node (lf 17044242358287) (lf 936862535504150670) (lf 16712114393) (lf 131956831289446)) (node (lf 1053944578863022218) (lf 14564384919) (lf 83572547584016) (lf 1053944578863022218))))) (node (node (node (node (lf 1204359) (lf 34637770711055) (lf 66526426882133) (lf 9664053264)) (node (lf 113809185431691) (lf 16711622825) (lf 4722803383716721393696) (lf 1335342)) (node (lf 100615985504407) (lf 56630687948871) (lf 1080994218402152652) (lf 13826023502)) (node (lf 87421577519247) (lf 53331750412365) (lf 136905641107641) (lf 136355146301546))) (node (node (lf 2582715319200744800263) (lf 32439284441139) (lf 136903762043033) (lf 86871619387416)) (node (lf 114910844559503) (lf 103366643826858) (lf 8929278099347788546210) (lf 15704809578)) (node (lf 3246879176145877778440) (lf 5436416071) (lf 132506789224625) (lf 16644595832)) (node (lf 53328528744465) (lf 132506252353743) (lf 15839494332) (lf 53328528744465))) (node (node (lf 900812294115631238) (lf 7852204085) (lf 4501428942933745877066) (lf 86871887822876)) (node (lf 5570256915) (lf 4228341791) (lf 1044962122311188646) (lf 15435874350)) (node (lf 50029859659787) (lf 50033081278475) (lf 66528306159669) (lf 128657222615126)) (node (lf 1368103) (lf 63228026200147) (lf 3293443) (lf 1368103))) (node (node (lf 13624500363) (lf 101717107957911) (lf 1008927826794610844) (lf 10940039198)) (node (lf 954862087250813074) (lf 1663171) (lf 4501501009324950700074) (lf 131953610063926)) (node (lf 121506572230797) (lf 1695823) (lf 1990871) (lf 136354475212896)) (node (lf 12416524425) (lf 16443482325) (lf 3211591) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 4058562945784431820814) (lf 66526426882073) (lf 113259361976336)) (node (lf 113810124955787) (lf 33539064487979) (lf 123709823844560) (lf 12483584058)) (node (lf 118208171532435) (lf 98531217821732469624815622) (lf 7584210991) (lf 15033172035)) (node (lf 10671571086) (lf 53331750412305) (lf 8255332443) (lf 10671571086))) (node (node (lf 11208351879) (lf 102816619602099) (lf 136904298930377) (lf 102264782405656)) (node (lf 114910844559497) (lf 1548349) (lf 1876195) (lf 16241680498)) (node (lf 828746454143238280) (lf 14564270279) (lf 132506722107568) (lf 13825253454)) (node (lf 417827) (lf 123709085556881) (lf 1056831) (lf 417827))) (node (node (lf 1812062219) (lf 12685090997) (lf 1810525) (lf 102265050841116)) (node (lf 10403111059) (lf 12685090993) (lf 136905372803303) (lf 16643981358)) (node (lf 102815008792731) (lf 1053954476615417994) (lf 16443662549) (lf 15033172058)) (node (lf 56628540203047) (lf 102158438020455122562727954) (lf 3178789) (lf 56628540203047))) (node (node (lf 1171471) (lf 1515577) (lf 6510338079) (lf 13087522846)) (node (lf 30238650343447) (lf 1646787) (lf 130307900334251) (lf 13087752250)) (node (lf 846763051944411276) (lf 4058707078566841499662) (lf 1761463) (lf 16107044965)) (node (lf 32438747504683) (lf 48934106488855) (lf 3162467) (lf 32438747504683)))) (node (node (node (lf 873787397950750854) (lf 62125695688745) (lf 123709622509781) (lf 9664503824)) (node (lf 44532435656719) (lf 4501284810151336230954) (lf 1859683) (lf 13825761358)) (node (lf 6715326495144419672198) (lf 127007083520135) (lf 7449927759) (lf 15436636262)) (node (lf 18144022470673) (lf 62128917192721) (lf 8255135803) (lf 18144022470673))) (node (node (lf 7305658333200028598407) (lf 133603213631667) (lf 9150593986187843240136) (lf 10201284632)) (node (lf 936845489248256140) (lf 12685107381) (lf 1892455) (lf 548910)) (node (lf 972878684850651272) (lf 15638077641) (lf 549502933931933778) (lf 131955220676686)) (node (lf 1466531) (lf 132505178546321) (lf 909375) (lf 1466531))) (node (node (lf 9597722763) (lf 16443220149) (lf 51133398294557) (lf 10469720092)) (node (lf 14161240211) (lf 1540272) (lf 136905372803241) (lf 113261912113206)) (node (lf 102815008776331) (lf 14832738507) (lf 16712114357) (lf 16107044954)) (node (lf 1384489) (lf 5973385299) (lf 3309867) (lf 1384489))) (node (node (lf 43433863553039) (lf 12416639157) (lf 6376054863) (lf 123155906297886)) (node (lf 30238650327059) (lf 1745097) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 990895282651824268) (lf 114912858300559) (lf 576527280542384216) (lf 16643981413)) (node (lf 129205167022219) (lf 423386749323493398) (lf 3309941) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 136904298930391) (lf 131951059927056)) (node (lf 97316511015053) (lf 103916399648939) (lf 106994141370980030466244642) (lf 1335386)) (node (lf 7896026205551422750854) (lf 7896134315035445444742) (lf 70926084153393) (lf 16107724912)) (node (lf 53328528793617) (lf 114912858316945) (lf 15906611389) (lf 53328528793617))) (node (node (lf 92919001391241) (lf 8929043885775664726162) (lf 67626206978131) (lf 128653061865496)) (node (lf 1812111379) (lf 1548445) (lf 495452590436827174) (lf 737326)) (node (lf 50029725442067) (lf 15638012041) (lf 16443662547) (lf 123159664394326)) (node (lf 1482921) (lf 8855378520966094717072) (lf 8658034785) (lf 1482921))) (node (node (lf 11476787339) (lf 279253966913945638) (lf 123709890863261) (lf 128653330300956)) (node (lf 117108257235091) (lf 614467) (lf 9150634525732254580904) (lf 12214640694)) (node (lf 1286173) (lf 14027432077) (lf 2040039) (lf 126458870415456)) (node (lf 12416524455) (lf 14295916693) (lf 3195205) (lf 12416524455))) (node (node (lf 43432789794823) (lf 12416622745) (lf 53332555800657) (lf 131951999451166)) (node (lf 47832446984199) (lf 1876181) (lf 16175177963) (lf 131953878499386)) (node (lf 3468267126628559306774) (lf 114363102478478) (lf 16712114361) (lf 133056342933606)) (node (lf 3288703019) (lf 14430036119) (lf 85771570872336) (lf 3288703019))))) (node (node (node (node (lf 1335431) (lf 61026049777679) (lf 53332287348809) (lf 100065222246416)) (node (lf 87420906365063) (lf 16711622809) (lf 4722803383716721328160) (lf 12214255651)) (node (lf 118208171548823) (lf 47834057990151) (lf 7584211051) (lf 14362001475)) (node (lf 87421510402190) (lf 53331750412361) (lf 136904835801273) (lf 133057014022256))) (node (node (lf 9597689991) (lf 32439284424723) (lf 136904298930389) (lf 10939990040)) (node (lf 97316510998665) (lf 103366643826842) (lf 827491) (lf 16107044899)) (node (lf 101715094462613) (lf 5973352521) (lf 132506990739664) (lf 117661569302606)) (node (lf 1335331) (lf 123709085573265) (lf 1056891) (lf 1335331))) (node (node (lf 900812294652502150) (lf 12416622771) (lf 4501428942933745877018) (lf 10940022812)) (node (lf 10134659219) (lf 4228309039) (lf 1908841) (lf 15704342574)) (node (lf 50031738740763) (lf 129206509478091) (lf 13724904574675183108148) (lf 131955757547606)) (node (lf 30239724216359) (lf 63228026216531) (lf 3326211) (lf 30239724216359))) (node (node (lf 86321394720907) (lf 12416639155) (lf 6510338139) (lf 10603577374)) (node (lf 954862087519248530) (lf 1728707) (lf 4501501009324950503466) (lf 133053121708086)) (node (lf 103914386137229) (lf 44535523139655) (lf 1990839) (lf 15436914790)) (node (lf 15637881001) (lf 14832803989) (lf 3211601) (lf 15637881001)))) (node (node (node (lf 1597579) (lf 4058562945234340462606) (lf 66526963769429) (lf 117657408552976)) (node (lf 113810124955783) (lf 32439015923739) (lf 15101296856) (lf 1597475)) (node (lf 100615985488007) (lf 118211393167559) (lf 7449960551) (lf 15033983072)) (node (lf 10671538318) (lf 62127843434513) (lf 8255332411) (lf 10671538318))) (node (node (lf 13355835527) (lf 102816485367955) (lf 123709622395033) (lf 13087473688)) (node (lf 792713258540826760) (lf 12685107381) (lf 1908965) (lf 16644333688)) (node (lf 972861642219094152) (lf 15638012103) (lf 1085497268139327664) (lf 15369617486)) (node (lf 811043) (lf 132505178579089) (lf 1007727) (lf 811043))) (node (node (lf 2885804043) (lf 12416622741) (lf 53332555817045) (lf 13087506460)) (node (lf 12013723795) (lf 12617973936) (lf 132506789404873) (lf 102266795671606)) (node (lf 102814874558611) (lf 5436448843) (lf 16443662517) (lf 1876058)) (node (lf 88859811084653856798556166) (lf 963886882651390098) (lf 3309861) (lf 88859811084653856798556166))) (node (node (lf 25839664226311) (lf 66524279136309) (lf 6376087639) (lf 113260301500446)) (node (lf 47830836387863) (lf 1679555) (lf 130307900137643) (lf 113262180548666)) (node (lf 990878240020267148) (lf 4058707078566841466894) (lf 1117025763931635894) (lf 16108003440)) (node (lf 32438747488267) (lf 47834326425623) (lf 3309923) (lf 32438747488267)))) (node (node (node (lf 1105927) (lf 62125695688721) (lf 136903762043093) (lf 15369109520)) (node (lf 44533509398537) (lf 4501284810151336230938) (lf 63229100089443) (lf 14362001443)) (node (lf 7896026205551489900690) (lf 127008023109831) (lf 7449927727) (lf 15704342595)) (node (lf 53328528793629) (lf 101553901283135817486237712) (lf 16443613405) (lf 53328528793629))) (node (node (lf 9740205152083657170950) (lf 133603213598867) (lf 8265118743802991411352) (lf 123155503644696)) (node (lf 936845489248256136) (lf 12685107357) (lf 495453140528414790) (lf 1597486)) (node (lf 1269787) (lf 14027399305) (lf 549502933931933746) (lf 133054732320846)) (node (lf 1859747) (lf 132506252353681) (lf 778303) (lf 1859747))) (node (node (lf 10403029131) (lf 9002857885867424759956) (lf 15101305045) (lf 123155772080156)) (node (lf 14161436819) (lf 1507504) (lf 132506789159081) (lf 117659958689846)) (node (lf 711654513434574986) (lf 15906480331) (lf 16443416757) (lf 16241279066)) (node (lf 3825541159) (lf 6241820693) (lf 3309875) (lf 3825541159))) (node (node (lf 25840603750411) (lf 12416639145) (lf 6376054815) (lf 15369224222)) (node (lf 47832446984211) (lf 1876169) (lf 129758144315562) (lf 15369453626)) (node (lf 1302559) (lf 113813078204559) (lf 576527280542253112) (lf 16644874360)) (node (lf 102266058326154) (lf 423386199232135190) (lf 3187075) (lf 102266058326154)))) (node (node (node (lf 4764852231) (lf 16174686353) (lf 123709622509721) (lf 133050571571216)) (node (lf 114908697059469) (lf 103916399648923) (lf 133606435250403) (lf 15033720928)) (node (lf 1253401) (lf 8486430125394151096454) (lf 132507057856721) (lf 16241279043)) (node (lf 18143888220177) (lf 123709085573321) (lf 16376496348) (lf 18143888220177))) (node (node (lf 110511187435657) (lf 8929061900174174208146) (lf 51133398278171) (lf 131951596797976)) (node (lf 1812127763) (lf 12685058205) (lf 15638257891) (lf 15033172014)) (node (lf 50031738724379) (lf 1663051) (lf 16309313715) (lf 14362124374)) (node (lf 1876137) (lf 8855446076609772716176) (lf 8657969249) (lf 1876137))) (node (node (lf 13624270987) (lf 279253966913945622) (lf 15101304989) (lf 131951865233436)) (node (lf 99516339626131) (lf 680003) (lf 9150666052578913616040) (lf 15369420854)) (node (lf 103914386186389) (lf 15906611405) (lf 2040023) (lf 128657893703776)) (node (lf 12416589993) (lf 14832836821) (lf 3293509) (lf 12416589993))) (node (node (lf 43433863536647) (lf 16711622837) (lf 53332555800609) (lf 133051511095326)) (node (lf 87421443301523) (lf 1026937276964864194) (lf 132507057873101) (lf 133053390143546)) (node (lf 3468267126628559306766) (lf 114363102445710) (lf 16712016089) (lf 136354877866086)) (node (lf 4094009387) (lf 972895731106496662) (lf 86871082516496) (lf 4094009387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c285846b06d5 0x142428587308f1b 0xb6c17084b68f1f 0x1e4e19982fe8f23) (w 0x1e563bd850d0d89 0x1e5428485170d91 0x1e5e038820a8f2b 0x5f23ccc1cd0979)) (q (w 0xe741be479b828e 0x1e7e0a386f48f3b 0x15d23d0c42305fd 0x51c37c47a38992) (w 0x14242dc47a58ea2 0xb9417484f08f4f 0x1eae1a987928f53 0xe8c17f47ad86fe))) (q (q (w 0xc041f8439d873a 0x1ebe0e682088747 0x197a3d8c3830911 0xdfa3d9c75508a6) (w 0x3340c647b58602 0x40c0c747b7831e 0x16442c986f28f73 0x141c287877a8f77)) (q (w 0x119c234873a8f7b 0x1cf4237874c8f7f 0x51c0bf47bf8f7e 0x1eb63d683808f83) (w 0x1f0e233846d0ce5 0x1f0c3a684730ce9 0x1f160f8820a8f87 0x1f1e30783170c31)))) (q (q (q (w 0x1f260da82370029 0x15e23e5c4c90975 0xe6c17f47cd8992 0x6023e7c32b063e) (w 0x1f46164819b01da 0x149a3e9c2470471 0x13f427847d589fa 0x1f6613e81c28faf)) (q (w 0x124a3edc42f0925 0x41c0c747dd874a 0x1f86083818a8fbf 0x523f1c6670d76) (w 0xb5a3f2c7090d32 0xec424947e78436 0x1fae23786728fd3 0x523f6c2c10cd5))) (q (q (w 0x523f7c70b0d3a 0x523f8c69f0e1e 0xbfa3f9c6ed0d1a 0x1fd622d8457073e) (w 0xde23fbc48f0926 0xe6424847f9862e 0x10a417f845b0ff7 0xbfa3fec7f7085e)) (q (w 0x200622d87ff88ae 0x1e823ecc2830fb1 0x11d439d44198832 0x1ff439347a188e2) (w 0x11c43a087091007 0x234394480588de 0x23439548078fde 0x23400a48098fe2))))) (q (q (q (q (w 0x11a438486990e4e 0x11d439e480b9012 0x3fc083880b08d6 0x982405c18d0316) (w 0xe6417f480d84da 0x19bc23b8726901f 0x11e423a86709023 0x11bc36c48119022)) (q (w 0x11bc3a748138dae 0x119c3a748158e82 0x12cc2cf48178eb6 0xd6c2cf48198962) (w 0x5240dc2ff0ab2 0x4b240ec6d30d12 0x1ba240fc279020a 0x208636d86d70812))) (q (q (w 0x554411c08d0319 0x1b7c3fe86d4904b 0x1a243ec48278da6 0x1a640e146898dbe) (w 0x176c17546998e82 0x6cc0da82a49053 0x12c425985a09057 0x1f6641587d9105b)) (q (w 0x1a3634686f70385 0x554333482b8506 0x1ac435b82c90f92 0x1b4c0aa87c8905f) (w 0x20bc16582c70cd2 0x19f4285866e905f 0x6e42e485d09063 0x174607f818a8b93)))) (q (q (q (w 0xacc153483382a6 0x5540a987ee906b 0x5540a98014906f 0x20ee1d888009073) (w 0x200241ec3c7088d 0xe941d887050e5e 0x1b7c41d86e4907f 0x16fc3b2483b8da6)) (q (w 0x16f437448418b76 0x1d6c0e148438db6 0x5a407348458d3e 0xc82423c25307ce) (w 0xd5417f484985c6 0x212e248837905ca 0x1eec37d85950ea5 0x1c54284871c8f77))) (q (q (w 0x213e1cc884a909b 0x123c428c0c7108d 0x1aca429c1350266 0x19aa42ac667058a) (w 0x215642a82cb0586 0x215e064815f01cd 0x214c0c583e304a6 0x9e41698105103e)) (q (w 0x1fae3f5867090a7 0x1fac23b84730e75 0x1a1435b80148fd7 0xf9c0b080e690b3) (w 0x1a5400a41618192 0x125c33d46958e0a 0x16f43bf485b8cfe 0xb2c106485d8eba)))))) (q (q (q (q (q (w 0x1f3e3e7852c90bf 0x14ac294833509b9 0x143c284878090c3 0x1d842de878890c7) (w 0xce429648419082 0x144c36448658666 0x141c36348678f02 0x1b32433c8670a1a)) (q (w 0x1d7a434c6bb0812 0xefa435c6bf0a26 0xb52436c2f505f2 0x9442be828903be) (w 0xc6e18d837e90df 0x562438c229052d 0xc6401a4873800a 0xb8c17383fe90eb))) (q (q (w 0x1b640e6875090ef 0x21ee20c83fe90f3 0x201a43ec3190701 0x54c0c5487f88ce) (w 0xb54108820a9103 0x44408680149107 0x15a42b2877c910b 0x1d0c2b18748910f)) (q (w 0x16ac3e64889910e 0x22362b682889117 0x223e123824d054d 0x22460e6822904c5) (w 0x16cc449c1f1041d 0x11c43a648958b6e 0x17dc2e048978e56 0x6e400085cd1133)))) (q (q (q (w 0x226e10882d68b9b 0x227635f84670d79 0x18da44fc56d0db1 0x202e3b2880b04e6) (w 0xabc450c3e301cd 0x228e169812d0266 0x22963bf85690e95 0x22942ae855f0e85)) (q (w 0x156c2af8748914b 0x1e2c2b2874a914f 0x15943ab48a7914e 0x159c3a448a98f7e) (w 0x159437348ab8dae 0x1efa455c8ab0ada 0x1704000489f913e 0xcac42445c18b86))) (q (q (w 0x22b6019837e8b87 0xdf2457c27304c1 0x74a2e1c3810b86 0xcdc02441d38362) (w 0x1b32024c1d310ea 0x1ca20e9c70103e2 0x21d644b846708d6 0x15da44bc1cd04c1)) (q (w 0xe8417f457784e6 0x22ce0e6820e9163 0x22d60db84ad0945 0x1bd245bc08f031d) (w 0x22e611182290556 0x221440483490701 0x1c3c1fe8111021a 0x13e245dc3650d3e))))) (q (q (q (q (w 0x1b6a45ec06100c6 0x15943b1856d1172 0x17402f84f89173 0x23060e6820c917f) (w 0x972461c4fd09e5 0x23162db86bf039a 0x62a463c5430a6d 0x232643a87bf1176)) (q (w 0x88c11488350de5 0x1a74442818a9197 0x21d41a488c908ce 0x1bd2464c7bf05ca) (w 0x23c46288390452 0x1d742b686db031e 0x22142b287630ad2 0x1efc46480630d3e))) (q (q (w 0x231643a87c305ca 0x70c20c81e10265 0xb5c16982bb0c6e 0xd1c462826d04e6) (w 0x1b6c3b2888510ea 0x15b4172869f0eb6 0x232403187bf0abe 0x21ec31a44198f86)) (q (w 0x1d643f7827301aa 0x23c1bb8817113e 0x1efc2af82e5068e 0x119c3e188c900c6) (w 0x22140c788750832 0x232403187bf05ca 0x8a412e469f8f86 0x20dc0e686f310f7)))) (q (q (q (w 0x227c45487510d7a 0x1a7c2b485b7011e 0x119c34e8885031e 0x1efc46480630832) (w 0x106643a87c305ca 0x167a34ec2ad0b45 0x157c36b469f89fa 0x1740c648a98ac2)) (q (w 0x156c25148c580c2 0x15ac25148c98aba 0xba425148cd8ace 0x20dc0fb48cf836e) (w 0x184442818f011e 0x23444248d18366 0x6cc468818d0316 0x21d43e184670e16))) (q (q (w 0x15a42b288cf09f2 0x234620c88170f7e 0x184047883903ed 0x22ec469c18b031e) (w 0x21d43e188d10e1e 0x159446784f90366 0x106440b87bf0ad2 0x22ee0d988d28833)) (q (w 0x233e387846b0e09 0x97a468c3e10ab1 0x235613988d381da 0x225246bc22904bd) (w 0x92c2d14895839a 0x169412a859e91b3 0x1f0c1fe818e91b7 0x167c12a855891bb))))))) (q (q (q (q (q (q (w 0xbe41aa83570b4a 0x157c20c8817069a 0x227a40bc0630aca 0x63244fc6db08ce) (w 0x14e240bc7c3102e 0xe0443a48df8782 0x233a40bc8dd102e 0x237440b82e50702)) (q (w 0x15041248238902f 0x2ba467c5670b46 0x148c28248dd8432 0x40c07f801491c3) (w 0x205e40b87be91c7 0x1d42472c4cf0a4d 0x15a4473c75d08ce 0x23ae086818a91d3))) (q (q (w 0x1bca476c7c30f7e 0x1f0c23388ed106e 0x202c12e48ed800a 0x23b437a88391172) (w 0x142af85b7039a 0x23a43e180130022 0x1efc2b6889f0f7e 0x23c43f88089017)) (q (w 0x205c3e1887506ca 0x1d4a404c80b0f87 0x2252405c75f08ce 0x227c405881700da) (w 0x15a42b6841911ce 0x16923dfc8090f7e 0x7e43df480987ca 0x1f0c20c800b0022)))) (q (q (q (w 0xe942464419913a 0x1f0e04788588f7f 0x168a3dcc08f0f71 0xf7c17f480b8566) (w 0x14ac0f184dc902f 0xf8417f48398a4e 0x105420d82fe90eb 0x22562db88ae90ff)) (q (w 0xbfa44ec3a50a55 0xcb417f489f885a 0x239e43f84929173 0x97a474c1cd0971) (w 0x73444a48ed84da 0x203e1cf880e912b 0x23be2db85b30f89 0x23c61d3808b06f5))) (q (q (w 0x1c52479c3a506f1 0x15b42b486d3039a 0x85c1c0806d041a 0x182c42c88f30e3a) (w 0x1c2c237870911e2 0x24007801305c6 0x1f92478c5b70b66 0x5247ac7ef08de)) (q (w 0x23c2313c62f0c4e 0x11c43a748f185ca 0x93416a48f78e5e 0x6f411088f985ae) (w 0x444c85da91f7 0x92416945db85d6 0x173244cc7d30472 0x23a247ec225044e))))) (q (q (q (q (w 0x11c43ac48ff8992 0x16cc47f49018e72 0x6ee0dd801491ff 0x240e3f784710d29) (w 0xb5416981df0511 0x241e1d882fe920b 0x1b52484c0830319 0x18d2485c6d908e2)) (q (w 0x123a486c63108e2 0x10e4487c49306b2 0x1c9a488c2f305f2 0x244e3d0872908de) (w 0x123a48ac2170419 0x167a48bc4910666 0x11d435d491987c2 0x11bc379491b8d72))) (q (q (w 0x4fc329491d8de2 0x11bc3a8491f8e76 0x11bc35e49218e86 0x11bc31a49238d76) (w 0x11bc3aa49258c66 0x12b425049278e8e 0x6fc02082fe8943 0xc76196831c8083)) (q (w 0x1b32494c3950911 0x1c4303492b8ab6 0x16543aa492d8d62 0x11dc077817c925f) (w 0x24ce1d684909263 0x128e2b285690945 0x176a49ac5951079 0x24c249bc341068a)))) (q (q (q (w 0x86c29449398272 0x51c162817c9277 0x24fe0a38448927b 0x25061e483c30bb5) (w 0x250e217842905fd 0x241a44fc427113d 0x4ec22449078756 0x5fa4a2c5910686)) (q (w 0x4e40be494780e6 0x6543114949858a 0x9c023494b8bf6 0xdf2023c0b9016a) (w 0x1124a6c06300b6 0x1e542dc494f83ca 0x254e045837e92a3 0x19224aac0e907e9))) (q (q (w 0x1cc0c0495788a6 0x16ec27e86c892b3 0x257607d83f492b7 0x5f24afc2ab0d65) (w 0x19224b0c2c901f6 0x66c0d086670296 0x2596209848492c7 0xb4a4b3c21905ad)) (q (w 0x66c3144969857a 0x25b618283f492d7 0x16e24b7c7c903ed 0x25ce36289718a2a) (w 0x25d622982b70c91 0xb4a4bbc44d0b46 0x178417549798562 0x25ee16486b08bc3)))))) (q (q (q (q (q (w 0x1e544bec4c9096d 0x4a4057497f8d92 0x25fe4bf86c49303 0x25ba469c2c911a5) (w 0x25be29f84f900ba 0x60c1f9843f0901 0x1b433380fb0592 0x13f41df49838706)) (q (w 0x159c35889830116 0x1aec17c847b10d2 0x1adc19083790702 0xaf415449838ab6) (w 0x4ec3598649130b 0xb2402d8183028e 0x1b4333809101f6 0x10a409849878d62))) (q (q (w 0x9b4139862901ba 0x253c09749898d62 0x103431480dd0262 0x253e4c485790802) (w 0x10344c4c2730af1 0x544a788e30c52 0x15042768987011a 0x159c4b786b10a9a)) (q (w 0x23cc1d386c90992 0x156c36689830d7e 0x248c190838106f2 0x1adc34285650d76) (w 0x25f2471c6bd0d8a 0x151c3d1494f8a2a 0x12742f685f70be6 0x1b243e6894f04de)))) (q (q (q (w 0x138436086830d6a 0x159c35884fd07a6 0x1aec182853110d2 0xf9424745ed8d9a) (w 0x2c0fb45f387c2 0x168c124829d0472 0xa762a084f91002 0xa743e6c49512fd)) (q (w 0x25be35b86c30d0a 0x1b3418285f309fa 0x1aec2ad85ed0d7e 0x1b1447186b90aca) (w 0x12544a745ed8ace 0x1b0c34286c9053a 0xc141b548e38d6e 0xe9435c85151307))) (q (q (w 0x21a424786be930f 0x25740c686669317 0xd2402f86b9060a 0xacc359498d917a) (w 0x16e44c8c2c1131f 0x16544c749938d62 0x168c3ca898f9326 0x159c1ef899389fa)) (q (w 0x65c0c58666932b 0x113423084850c92 0x34c06580cf07d2 0x263435b8685002a) (w 0x159435d85670d62 0x1b1435f89950a82 0x15342b289230d7a 0x264a2f6c5ed09d6))))) (q (q (q (q (w 0x159c36185ed1002 0x159449186bd0d6e 0x200424745ed8a9a 0x100443486bf131b) (w 0x1adc2b286c30bda 0x10044c545ed8ab6 0xdf401783789317 0x26561c184809327)) (q (w 0x2241c08301096d 0x265e2648993077e 0x265c35c8305129d 0x264c35c494f8d92) (w 0x15de2068576932f 0x12041c1838b132d 0x125427c81f712ee 0x1a143648795129e))) (q (q (w 0x253e35f80030d8a 0xb524cbc0330701 0x1ac05a49998436 0x21a427e894e9337) (w 0x156c366854d1246 0xbe42f685650d76 0x25fa4a7c6bd0d7e 0x17ac18085ef093a)) (q (w 0xbac04485df06fe 0xe4c1ca83910c0a 0x1b0434186b50706 0x233a4cec6c909c2) (w 0x233e342844d12ee 0xb5a4bbc99d0901 0x86c296899d83ce 0x70c2408383133f)))) (q (q (q (w 0x248c36186850462 0x22642b2855b10d2 0xd2c2a088cf12ee 0x1afc434894f09d6) (w 0xbe429886b70d0a 0x159c002800307a6 0x17b42a6855b0d9a 0x22662b289230d7a)) (q (w 0x16e40c1844307e5 0x23c33382c901f6 0xc1435c838100da 0x1b143ca896f0602) (w 0x1b3435d85670d62 0x1af42f6854d0ab6 0x13f444c85651246 0x4dc0a3895e8887))) (q (q (w 0x23c33382c90306 0xc041f6838100da 0x238a1f6c4c9096e 0x13b41f686b9060a) (w 0x1e5414e84950a7e 0x1adc36186850d92 0x15342b386b10d8a 0x226449186bd0bda)) (q (w 0x1b342b286bb0886 0x202a14ec4fd0ab6 0xfb635b86c31002 0x8e412488010b45) (w 0x1adc361868507da 0x13ac2a08567000a 0x17b42a68899053a 0xfb6200848e853b)))))))) (q (q (q (q (q (q (q (w 0xa72221c21b05a1 0x256c495429d8ac6 0x264c190429d853a 0x8d4358432186f2) (w 0x12022f6c8550592 0x140417f48998716 0xa7636186b7053a 0xfc2467c147088d)) (q (w 0x67433348e3860a 0x150c3d1492b8c0a 0x257e19f8444929f 0x12124b7c2b310a9) (w 0x262c471497790d2 0xd6c19086b91236 0x1b1435b835706be 0x263c2d1491b8d76))) (q (q (w 0x248c366879512b6 0x246c17f83db0d7a 0x14f41e086b70d86 0x15942b38563053a) (w 0x167a14ec4fd0ab6 0x25ac333453d8a96 0x5444281011237 0x5f2442c6b70d0a)) (q (w 0x200429e495b81da 0x1adc36185bf0d7e 0xe2c234848092d7 0x26861a383209317) (w 0x11224d1c2ff101e 0x177c17549a5826e 0xd1c4ca83208bbf 0x16f424049a78d72)))) (q (q (q (w 0x26ae10f86049353 0x112249fc595127d 0x13c24d6c595027e 0x17b433347cd8f9a) (w 0x26be16086b28bdb 0xd2a1dfc08b077d 0x26c627984f100ca 0x167a4bdc97b0ccd)) (q (w 0x26d62a689b388ae 0x167a4dbc5bd0d7e 0x26ee4d489b9889a 0x26ea4dec0fb0d61) (w 0x26fe41c89bb8706 0x26ca4e0c93b0385 0xf7c24949b3853a 0x264435849c38922))) (q (q (w 0x1e544c785a09323 0xa9a4c7c567053a 0x21a44dd49c58562 0x159436689b30d7e) (w 0x1b0c14e855b1072 0x1f324c7c6bd131e 0x1ae418283ed06aa 0xd4c24843ed8d8a)) (q (w 0x25fc24a84f106aa 0x1f3636286b9060a 0x1f344bfc9071071 0x159435d829d1346) (w 0x263c17f855b0d9a 0x269a3e6c6c30d6e 0x1aec35b89b91316 0x1afc43489bf0d92))))) (q (q (q (q (w 0x1b0c4c782ff0f9a 0x1b342b2829d0d6e 0xfb43d147cd8ab6 0x1b242f982ff1346) (w 0x1aec36286b70d86 0x1f342a1855b0d9a 0xfb614e85651246 0xfb441c8383130d)) (q (w 0x156c35d86c50d86 0x1f3429d84f1067e 0xfb614e85651246 0x15442ba84c71381) (w 0x1b2441c835305fe 0xfb435f8869129e 0x1f342a1853b09e2 0xa7435b86c30d0a))) (q (q (w 0x248c2ad86cd0d8a 0x25fc35f43ed8aca 0x16ec2de89b70d92 0x1b0c2ad86cd07da) (w 0xfb62b1829d0d6e 0x1b322a8c2990d65 0x22d22f9c96b0b76 0x6dc250468585d2)) (q (w 0x8fe0da823e8943 0xf3a0d8c1b103a1 0x12cc2ac41d185ce 0x12960db84a4879f) (w 0xf4211ec1b50479 0x6cc0fb43d185ce 0x7e60d981f883ef 0xc7a1a5c2e50695)))) (q (q (q (w 0x6d411d431f85c6 0x8e60da82388477 0xd320fdc1b303f5 0x12c4282434d85ca) (w 0x156617287aa8a0b 0x136a26cc4af09b1 0x12bc26f44db895e 0x137625784dc89bf)) (q (w 0x1f0a3d1c1b50fa5 0x12cc46847ab811a 0x1f360db88c88f87 0xc723e9c1b71199) (w 0x6dc251431d85c6 0x151e25585468947 0x7ca186c2db0619 0x12ac2a441ab8356))) (q (q (w 0x8ae0d6822a83e7 0x73a1e6c2df0799 0xb6c18541cf8352 0x126e0d7849a8617) (w 0x127224cc1af0931 0x9e4344449d835e 0x152623687d08957 0x24f23e8c4b111c1)) (q (w 0xacc3ec48b588e6 0x8d611a882e8fb3 0x98a417c5bf1251 0xb2446a48c98582) (w 0x234616e8936919b 0x251a46ac2c51271 0xb7c4a048e188f2 0x24de2df84809253)))))) (q (q (q (q (q (w 0x111a49cc509096d 0xbcc427494188ce 0x1f3e17187ce909f 0x26a240dc8191035) (w 0x171400049478812 0x62e380008b8b 0xbaa0dcc5cf0371 0x17dc2f142eb8bba)) (q (w 0xbae2fc82ea8b8f 0x177a2e2c5eb0b89 0x17642e545cf8bd6 0x62ec80008b97) (w 0x520dbc1b70029 0x6cc00a41a7834e 0x6d60da80148367 0x522ecc6650029))) (q (q (w 0x1ab400a45dd8d42 0x178e35480148bbf 0x522f5c6470029 0x1a9400a45f78d5e) (w 0x5630180148bf3 0x70a003c0070385 0x440e1400d801a 0x70e34881c28023)) (q (w 0x126224dc2e10935 0xb8424e449985c2 0x126e253849a893b 0x127224cc4a70931) (w 0xba4250449d894e 0x129625684a4894f 0x1f4a301c2e90f99 0xba4251464785d2)))) (q (q (q (w 0x6de17481b68947 0x70a0d3c68f034d 0xd6c3e841c38e22 0x176633685d88ccb) (w 0x177a2eec7150bb9 0x1c742f145df8e42 0x17ae32785ea8bc7 0x17e22fbc7250bed)) (q (w 0x182c00a45f98e32 0x1a3e23b8960802b 0x2352348c473127d 0x11dc4ae46a18326) (w 0x1aa617d884e8d4b 0x251a356c46f1269 0xc041bc46af88ea 0x1f362f7849c8e23))) (q (q (w 0x1f4628783431305 0x1ae23e9c50f0b71 0xe0c1d2884f8fa2 0x99613287a291ab) (w 0x24d600680070369 0x16e249fc44d0921 0xe6442749478b22 0x1840fc494f8706)) (q (w 0xa9c030815692bb 0x25ae0a3829692c3 0xfca2ebc5c50bad 0x260e358897f81e6) (w 0xd6c1d585f30d91 0x248c42786ba8be7 0xfb436386bd0aca 0xd344cb484f8706))))) (q (q (q (q (w 0x63c0c68155046a 0x17b44e1884f0f56 0x1adc36182ff07da 0x1b0c3ff4235846e) (w 0x5340b842378d6e 0x8d435945ed8562 0x15042b386b10582 0x1b1424783d907c2)) (q (w 0x1b0c17f83ed0942 0x143c2dc82370d6e 0x16442b289230d8a 0x8d61f686c70d7a) (w 0x270c2b288d50d75 0x248c11a85bb0d92 0xfb436286c70d7a 0xbfc2ad86cd0aca))) (q (q (w 0x62a11ac6b70d86 0x199c20089a512aa 0x159c35882c9121e 0xd0c22685911246) (w 0xc141f686c70d7a 0xd641aa83210d72 0x159435d86b7046a 0x1b1428785b90d8a)) (q (w 0x1af42c885651246 0x12423ffc3ed0d8e 0x4ec347484f929e 0x1b143ff884e91ab) (w 0x159449182350d76 0x1ffe1f686c70d7a 0x1b24427c5031071 0x1b3436185f30b76)))) (q (q (q (w 0x8d63ff82350ab6 0x16e22f9c511128d 0x14442dc47ff90ce 0x253e02f834c928f) (w 0x1af24aac37f06f2 0x8d24c3c6b908e2 0x94c07242358ac6 0x62c0b78173018e)) (q (w 0x263e22e89329317 0x17a24cbc05d03f1 0x159c35845e98002 0x440038858934b) (w 0xa0c13e89a7801a 0x16924d4c6c305a6 0x3ec0c049b38566 0x26ee1d28490936f))) (q (q (w 0x26fe10882ad05a9 0x269a4e0c26d05a5 0x271e361827f050a 0x4fc22349c98b12) (w 0xc424837e9397 0x16342dc49cd80be 0x5cc05582d4939f 0x1f6416949d18562)) (q (w 0x9440ef89a693a7 0x25bc16982d50b46 0x142c2dc49d58d86 0x276613682d093af) (w 0x123a4edc56912a1 0x22ec27c49dd846e 0xfcc22580e9067e 0x1b1409f88e30d72))))))) (q (q (q (q (q (q (w 0x15ac32386490d66 0x14144c882bd0566 0x1adc4ea85a30b3e 0x26461e3858d0d86) (w 0x273c3ca856b1305 0x100411b89911307 0xf1c214862907c2 0xbfc4ee84150d76)) (q (w 0x8d436586b70d86 0xc1c18188d09323 0x12542a1853493ab 0xd0c09f844a93bf) (w 0xacc36386490d66 0x168c27e89e1857a 0x270c1d286b90b3e 0xf1c1f0858d046e))) (q (q (w 0x1b0c17f84150d76 0x277411a86cb0d6e 0x13f44d849919322 0x278e2b486c493bb) (w 0xf1c471497192e2 0x2796043818e91c7 0x1ed61fa806d0f69 0x1b224f3c49709c5)) (q (w 0x163c2dc49e993ae 0x26464c886bc93d7 0x248a4f6c1e31339 0xbfc4c8848f082a) (w 0x8de11b86b70d86 0x264603680e9031d 0xfd24f7c22105ad 0x6024c8c36f1322)))) (q (q (q (w 0x14142cf49f181de 0x1b1a4fac55313e7 0x9dc11049f7928e 0x27ee12a85a493f3) (w 0xf3a4fec8db1035 0x163422249ff84aa 0x280e13c82d29403 0x5d40b980c901c9)) (q (w 0x12441ad89fc940b 0xbe411a86b708b6 0x27fc2d249fd846e 0xaf450149ff8b3e) (w 0x13c2503c19b0c52 0x1b41b84a0986aa 0x269e36189a69417 0x140c506c2bd0b49))) (q (q (w 0x283e2298649089a 0x25d622689750b49 0x63a44cc8990d91 0x3f41c388d11416) (w 0x26441e483c301d2 0x1a9433383f107ea 0x145418286830d82 0x159435886c50d76)) (q (w 0x1ae436585670ac6 0x2fc00049918d7a 0xd0c273844b00a6 0xc1c22885e11417) (w 0xfc41f984450606 0x1b1c1e985110686 0x13ec28184fd05fe 0x1ad436086c30d6e))))) (q (q (q (q (w 0x8741dd43d38d06 0x284626885290a4e 0x269c2dc85150d8a 0x26e44ff855705f2) (w 0xf1c1e98531089a 0xf4e35f86b90b1a 0xfc422283670901 0xc3600f830c86cf)) (q (w 0x269a4dcc58d13ad 0x28462ab82f91422 0x279a509c58d128d 0x13ec27e86c70686) (w 0x15a41e986ba93cf 0x145428586c50d92 0x14aa1e9c6b9139e 0x1b1c50ac4fd043e))) (q (q (w 0xe0c1c68a130c0a 0x16344eb86c90902 0x1ae435f899107a6 0x113450643d38d7a) (w 0xc324c8c4530c92 0x138c1b6836b092e 0x1b2427e86c70686 0x16344c884fb1372)) (q (w 0x1b1c27e8990861b 0xc3428585110d92 0x114423e82eb0bca 0x102420886b50d82) (w 0xbfa186c6cd081e 0x14aa207c46108c6 0x11f61c1838d1356 0x278a271c58d13cd)))) (q (q (q (w 0x1af435c89cf0a2a 0xf0422245e590d2 0x1b2c2b288689323 0x1b2a2f2c5e51357) (w 0x17941e949b98aca 0x11f424043d38d7e 0x17961ef891888fb 0x27fa271c4e313c5)) (q (w 0xaf416a49198bca 0xbcc25189b093c7 0x1b0c35b83d309fa 0x1b241b2886908f6) (w 0x15a441c49e78d8e 0x275c4a389e6941b 0x27dc27e847c928f 0x11f64eb86c9128e))) (q (q (w 0xb524a3c24b054d 0x27de15e89e7843e 0x6940d086050c92 0xc36186847c9427) (w 0xf4e1e982f513fd 0x14c4271847b06ca 0x13f450586c689c7 0xf4c34186b509f6)) (q (w 0xfc418383030bc2 0x138c35d83c707e6 0x11ec1b286b50d82 0x113c228844d0a62) (w 0xc344eb86c908fa 0x167c17a8a108607 0x1b1436384fd13fe 0x113418185150a22)))))) (q (q (q (q (q (w 0x14c44eb86c908fa 0x1922181c47b06ca 0x26aa186c197140e 0xcac29343d38606) (w 0xcd4294447d865e 0x87c29644e38a56 0x281e18189b89357 0x1704224804d06e1)) (q (w 0xfd425e802111a2 0x173c41485ef093a 0xf0c1e48481070a 0x8628a830506ce) (w 0xa7419185630d8a 0x1a0c35a86c109c2 0x281c35d83030d96 0x6c1b8429d87a6))) (q (q (w 0x24a4505c30707ea 0x12040298387070a 0x14441a1844909ce 0x1b0427d829d0d8e) (w 0x281c35d83670d06 0x127c362429d87a6 0xbcc19189b10042 0x1b0435b84e107da)) (q (w 0x1b2c1b286830d6a 0x13a4182849a8043 0x1704026805306e2 0x173c41485ef1416) (w 0x11242408387070a 0x8436385110686 0xd9c1e483c3053a 0x1ad43608a070d76)))) (q (q (q (w 0x861e983030d06 0x151a14ec49f09e1 0x9162ba8579048a 0xd9e1f8843b0f19) (w 0xc1436585630d89 0x127c4ee436786ce 0x283c2dc85110d8e 0x1b2c1b286b70d8a)) (q (w 0x25c435d83670d92 0xe16010830307a6 0x13ec27e84e70d8d 0x25d415685508787) (w 0x24a402783c30b4a 0x282c1b58371070e 0xc141f8843b087e 0xd9c36483850a2a))) (q (q (w 0x1a0c36089710d76 0xc0c0108451089a 0x8644d3402187a6 0xae400643038576) (w 0x444084891a86cf 0x8435e4385910a 0xe1e15982a88043 0x1f542a784d7134d)) (q (w 0xe0c1c586c90d3e 0x1af427e89750d5e 0xfc421e848087a7 0xe2c2b186c5060a) (w 0x1acc1f683d30d92 0x1b1c2c686cb0b2a 0x8436686bd0b22 0x16821e9c8690d76))))) (q (q (q (q (w 0x1adc27e89b10a76 0x119415b889906ca 0x11ec1f682f305ea 0x1b2c2ca86b310d2) (w 0x1af42c886c70b1a 0xf4e1e9844d0042 0xaa421ec2490479 0x1f5224fc2ab0937)) (q (w 0x9122a3c3330672 0xf4a2a8c5cf0bea 0x8435e858d1372 0x42408088588043) (w 0x15d6483849087a7 0xb4c09988510269 0x15d420a848e8d5f 0x27f420d87e88f1b))) (q (q (w 0x221648b89fc90a3 0x234244cc5470fd1 0xfcc1fb8405060e 0x4f4333818b01d2) (w 0x111c22281370276 0x1b3434186c1078e 0x276a09ec58d0646 0x163409e86bb10a2)) (q (w 0x200422f86490d7a 0x1b0c35b8885089a 0x4f636580210d7e 0x1a12183c50313fd) (w 0x13f43ea89b1099e 0x1b14074896c880b 0x4dc33385630316 0x16441a18449128a)))) (q (q (q (w 0x226420086bb0d8e 0x192422687e910a2 0x8d448b86bd08be 0x214601086bf027a) (w 0x77c110488593d2 0x246e16a88d185a6 0x251611a83b30566 0xacc169826d0af1)) (q (w 0x10042b186c50992 0x165435989450926 0x4f435e86cd110a 0x214436480210d7e) (w 0x4d406380e68043 0xd0c1b6413d8266 0x22162ae86c490a3 0xa1c4a2c21f05ad))) (q (q (w 0x68c0d086050c52 0x20c0d2860492db 0x1f8c0c683850c52 0x1f8e35d86670316) (w 0x13c24b8c06d0319 0x105c17f49b989fe 0x10ac17f44178842 0xa1c16b44218866)) (q (w 0xf7c1ac87928857 0x1e4e27f85268867 0x168a4eec1390531 0x8f24f4c555056a) (w 0x27f615282a901a6 0x269a503c55d0041 0x281c4b94a0b8aaa 0x25ce36586bd0b1a))))))))) (q (q (q (q (q (q (q (q (w 0x281e17a82f9046d 0x269a507c9070fa9 0x241c3c94a11857e 0x1aec47188848f27) (w 0x842ad8972910b 0x1c4619f87108043 0x11124b9c08b0319 0x1004388c3f10e22)) (q (w 0x219c26686c4942f 0x63a50cc6c70a1e 0x18144b1808b070a 0x66c0d286670fc6) (w 0x1f8e1e383f0870b 0x258e1bc832d0641 0x12141c2c3eb0709 0x8435c84250c52))) (q (q (w 0x285a212c4010d7e 0x109435d83c7132a 0x1afc01086b90b1a 0x109635e84010d96) (w 0x285e044808510b1 0x14d429c824303e5 0x90e2a982fe83e7 0xbfa4bfc40b12fd)) (q (w 0x162c3e949f593ea 0x273a50ec6c71437 0x9541534a1f8f2a 0x16244d381530496) (w 0x26ac4e3821b0122 0x1743e781f710b2 0xdf44c982f509a6 0x1adc19084f906f2)))) (q (q (q (w 0x180c2ae895f0d86 0x1ae450f855f0d86 0xf1c2c6855d0042 0x112048c55f0d76) (w 0xa1c09a82d703c2 0x199c31480e30f72 0x25b40ce81a50c92 0xe8417f8605090e)) (q (w 0xe0c50f83a90736 0x8435c86b70122 0x273a048c6c30aba 0x1b1404886c70a1e) (w 0x1b2c21286bd0aba 0x8c18540918d7e 0x1c4212ac3f307e2 0x14044ff430b878e))) (q (q (w 0x1741be442585fe 0x151c2f284348e23 0xd1c4dc47cf89fa 0x25b62c6830a92bf) (w 0x269a3e9c7d30d89 0xc0c16949ab8576 0x163435e430385ae 0x1192510c9511373)) (q (w 0x267c4d54a2385ea 0xe143148a259352 0x28844ca86bf090a 0x1ae435f86cb0ad2) (w 0xacc4e943858042 0x276e4dc89da932b 0xdce18783731419 0xf4c1b9899107fd))))) (q (q (q (q (w 0x13c435e833f0692 0x104c314840109fa 0x244366838513b6 0x1b0c25186bf0d96) (w 0x1b2c4dc80210d72 0x132c0e484b886e7 0x1b141b98a1c8393 0x1af21b9c6cb0ad2)) (q (w 0x1ae424083830616 0x21a435d86cb0042 0x24635f809106e6 0x168a181c26d0605) (w 0x9441e7430b9356 0x1b2c4dc809086e7 0xe1601681b08123 0x26f21e9c355102d))) (q (q (w 0x3a40c78667061a 0x26461a4837c861b 0x149a3cec3470f39 0x143c36349b986ae) (w 0xd1c1bc49bd8b72 0x22c61cd88b093b7 0xbfa4d0c2f31341 0x287627e85470bca)) (q (w 0xc5c3fc894f06fd 0xbcc17c8434929f 0x2886031818c886b 0x3ec45a4a278702) (w 0x8e612482389453 0x602515c4d11275 0x156c4bb47b58f6a 0xc0c2bc49778aca)))) (q (q (q (w 0xe54516c6050607 0x1b24264856510d2 0x156c36685630d8a 0x159443486c9126e) (w 0xaf44d449378ab6 0x284c31481a30c92 0x18141d48a24945f 0x25dc5098629145e)) (q (w 0x8435c8091126e 0x88c29c40918d7e 0x24de05080448a73 0x7da4bbc5690d75) (w 0x25d427884f30692 0x287c4de897589fa 0x16344bb86c50d0a 0x24435f86bd0d96))) (q (q (w 0x25424bbc0210d72 0x287e34289bd92ea 0x1b0441485c704a9 0x28961e380210d6a) (w 0x114451283930911 0x25dc36484b5089e 0x1afc04886cb0d7a 0x25d44ef869e8727)) (q (w 0x2442c6844d0726 0x1b2c4bb83c70d7e 0x287c01086b90d7a 0x2442c680210d72) (w 0xe4e35e86cb0d7e 0x2552183c2f9060d 0x157422683070746 0xe4c048858d0ffe)))))) (q (q (q (q (q (w 0x25dc36586bd078e 0x1afc3d880210d72 0x16341c986c70fa6 0x1ae21c9c6bd0d96) (w 0x1afc2c68021137a 0x125c0f947b18122 0x1b1434287b10d8e 0x101c2e785f50aba)) (q (w 0xf1c1c9840910d2 0x113c2c6897707d6 0x1ad436086bd08a2 0x7ce36580910d7e) (w 0x1f521c9c1db0361 0x28441f684d70742 0x192422684fd0b4a 0x13242a8440788a6))) (q (q (w 0xfb436286cd0646 0x101c36485630ab6 0x8435c86b50d82 0x113c22881f30a62) (w 0xfb635f80910d7a 0xbfc281853d1071 0x273417c834c880f 0x101e2b28321080e)) (q (w 0x14f641784c91459 0xdc027804b0131 0x84426583c31252 0xe5c21d80f301fa) (w 0xfc41fa852d048a 0xcbc2e585f50bce 0x173c175830108fa 0xbcc19189550bc2)))) (q (q (q (w 0xe0c29e86c9080e 0x1aec366850f0912 0x15942ad86b10d8a 0x1b1c2c885670ac6) (w 0x1b0436186b707da 0x8435c86830d6a 0x11440f98531089a 0x1afc04886bd089e)) (q (w 0x15942ad8868806f 0xde0f986bf006e 0x269a025c31306fd 0x2664d482b9133e) (w 0x7ce50b87ab1255 0xc34122c3c707e5 0xf1c1d142eb8d76 0x15a40f986bb06fe))) (q (q (w 0x1b2c35e809108fe 0x8435c86bf006e 0xc5c3f186ba83e7 0x1f0a186c37f0602) (w 0x4bc096842104fa 0x5c40ba80cd0136 0x168c314850101b6 0x199c15e819b0b4a)) (q (w 0x273c433830d0116 0x1ae436186b703e6 0xdc23f844d0042 0x24435e84530c92) (w 0x88204dc6cb0d7e 0x7ce16982d50506 0x18140d28629057a 0x192401b809b061b))))) (q (q (q (q (w 0x1afc04886bd08a6 0x29605289e28137 0x24423f856905d5 0x192405286bf006e) (w 0x29635f809108a6 0x1b2a175c1490311 0x29635e809b014a 0x168c169855d06e5)) (q (w 0x26c052886d057a 0x1af42298649089a 0x16344a886bf0122 0xc0a04dc6bd0d96) (w 0x11fc2ad86cd0992 0x1b1435f8091006e 0x26c18686c90ac6 0x1af42298649006e))) (q (q (w 0x18a204dc6bf0122 0x26c1d48a130132 0x24435e84530c92 0x1afc01b80210d72) (w 0xdc04d8a2f0c0a 0x3bc12240378d7e 0x266085818a8123 0x16343ff855d1345)) (q (w 0x1ae435b86c3140e 0x10b420e80370042 0x2004212409b806e 0x18a42008982814b) (w 0x106c35d83c7085e 0x1b0c50380a5006e 0x1b2c04d80370d6e 0xc0e19689548137)))) (q (q (q (w 0x1af404d8867139d 0x28642dc409b8d96 0x140c29384cd1346 0x203c216889f083a) (w 0xdc35b86c3140e 0xc1a186c0210d72 0x1adc36182371002 0x1b2c2c6830d006e)) (q (w 0xcb42a38954861b 0x26c186837385e6 0x1ae401b8a07101e 0x1af435b86c30042) (w 0x1ae4503880f0926 0xdc35b86c30042 0x1b3413989a48137 0x8d42178629085a))) (q (q (w 0x158c36284c90af2 0x10b436684010d92 0x124c01b809b046a 0x1adc3618a07101e) (w 0xc3601086b9006e 0xe5e1798a1d0605 0x26c11a830d0926 0x8435c8a07101e)) (q (w 0x8601b86b70d86 0xc2a01bc9ab05a5 0x168a04dc4d50b06 0x86c4d389ab0aaa) (w 0x168204dc09b0a5a 0x160c17f89ab06be 0x1b0c35b833909aa 0x105c442430b87be))))))) (q (q (q (q (q (q (w 0x26c18585270a06 0x1b3436186b70802 0xc362df86c90b7a 0x16942d185030485) (w 0x1adc26984d51356 0x15542c442438d86 0x14b410d89c7134e 0x26ac50585a08747)) (q (w 0x14844e382d08787 0xe8c26a89ab0786 0xc342ad86ca8747 0x1b242de86cd0746) (w 0x24ec4d5430d8b7e 0x238c36543ed8b4a 0x1aec2ae86c50ab6 0x90c1f68503082e))) (q (q (w 0x1b0c35b84010866 0x16fc36485bd0d9a 0xf9417f43ed861a 0x90c4d583590b42) (w 0x1adc19a851f09aa 0x24ec1e142438d86 0x16242cc82d08787 0x90c1e18523138e)) (q (w 0x1b3435c830d07da 0x1afc2df86c90b7a 0x4fc356430d8d7a 0x124421688008787) (w 0x1b0c35b83ed8926 0x842dd86cd061a 0xd6c2bd859e880f 0x1b0c35b889f0866)))) (q (q (q (w 0x1b0c35b898c882f 0x1b242dd86cd082e 0x165c4e444218042 0x1aec3e886c71362) (w 0x15742af86030d8a 0x10841798335091e 0x1b342038383082e 0x1b0c35b86c90b76)) (q (w 0x8418686b90d7a 0x105e4008490880f 0x108636186b70672 0x1112212c54f0b45) (w 0x12842a044458b4e 0xf041e386cb0ac6 0x165c1698247088a 0x269c35d8491089a))) (q (q (w 0x86c1a1887f1356 0x149c29686c70a06 0x1b0c35b84210faa 0x153c2d044218042) (w 0x1af42108492888b 0x101c010830d0d72 0x168c50e89e08843 0xf8420a86bb078e)) (q (w 0xeac35c80210b4e 0x1b0c35b890708ae 0x8d61d882350d96 0x123a23fc51f0b3d) (w 0x10844838457046a 0x1af436186b7080e 0x280211ac021061a 0xd7c293430d878e))))) (q (q (q (q (w 0xe5c185840785fe 0x26c1ef86c30d6e 0x16fc36485bd0d9a 0xc2e22984828137) (w 0x154c2d182bd0c92 0x10cc30282ff145e 0xe0c1d4839b0742 0x1b0c35b84010136)) (q (w 0x1b242de86cd0d7a 0x3a412f409b8b7e 0x154c12189c88843 0xe8c1cd83a105fe) (w 0x16fc36686c90136 0x8436186b70b7a 0x20043fd409b846a 0x1adc121c42d113e))) (q (q (w 0x26c35f82350d86 0x16ec4dd86c88747 0x841d186cd046a 0xdcc400809b0d7e) (w 0x1b342dd86c9074a 0x8436186b70746 0x1fdc04d86bf046a 0x1afc11a86b70d86)) (q (w 0xe6444f40218136 0x8d612882d28137 0x269a1d1c2510b41 0x4ac0ba448384ea) (w 0x14f6045818e8997 0x63c0f080a113dd 0x144436a40a18266 0x7ac10545478dc6)))) (q (q (q (w 0x154e28686b08aa3 0xbfa2e5c1f50555 0x20722e7c45d08b2 0x179e36f8011001a) (w 0x1ac22fac4570b49 0x144c35846838a32 0x154c37246c18dc6 0xe4e01683928aa7)) (q (w 0x141c26286e50a5a 0x1b1e36986e3094a 0x1eae37085170d61 0x149c1c984eb098a) (w 0x154c36a83790a5a 0x1a0c36a87ad12aa 0xbd419c832d0666 0x13ae36f86d305e6))) (q (q (w 0x143c37085630d8d 0x144436a837f0dc6 0x10d44aa46c78dc6 0x1b8436384cd0ad2) (w 0x1b5428386e50a1e 0x212a21ac6e30a22 0x1b5427586df1386 0x10d621a86e30a22)) (q (w 0x1a7a2f3c0070bcd 0x13342c186851412 0x13363ea84fd143a 0x1332363c57f0a4d) (w 0x133621a86df0da6 0x1f3a3d6c4fd0869 0x28741838801141a 0x1b7c36984cd0f5a)))))) (q (q (q (q (q (w 0x1eaa21ac43509d6 0x154c21a84cd8ac6 0xf84219869e886b 0x13ac21a839b05fe) (w 0x1a0c36a86d30dbe 0x1f8a21ac6c10aa6 0x16cc21a83010802 0xfe437386d90dae)) (q (w 0x168a21ac4cd086a 0x1e4c44f44cd857e 0x5340c644eb884e 0x12842a0856e8aa7) (w 0xd361a9834c8943 0x2072341c44d0b45 0xd2a360c15502a6 0x1eae27c84f306ae))) (q (q (w 0x12422f3c6df0bcd 0xa0c16b47ad874e 0xb4a3e7c2190f63 0x1f4e15c87d184fa) (w 0xdf41bf83551171 0x15742b488208ff7 0x21a615c82d28fff 0x2e40f4833d008d)) (q (w 0xcc1fe8118808f 0xaa406982a4910b 0x24ae034816e9173 0x5fa4bac3430891) (w 0x19124bbc13b08e6 0x7c427249838346 0x268e0e2820c89cb 0x12e24d2c2ad0b41)))) (q (q (q (w 0xac0da49a9898e 0x7c427449b1819e 0x26f62db825e89d3 0x6d24e4c1110fe1) (w 0xd341bf49cd819e 0x7fe0ff85cc869b 0x1d7a4e7c08d144d 0x4440c749df83e2)) (q (w 0x280618084ba93c3 0x13e24efc9df0de9 0x4343134a0b83ee 0x85c3044a0d8c66) (w 0x284e10882089423 0x12e250bc1cd0975 0x7c414a4a19892e 0x43c08587e4943f))) (q (q (w 0xc0058118944b 0x28b60e6875c944f 0x28be2498459101d 0x63c07f81030fdd) (w 0xcc06688f49463 0x244c0c7818d06fe 0x3cc45740338fd6 0x28ce047831a915f)) (q (w 0x1eb424989c30ff5 0x106451ac08b074e 0x1c2c3fe8418946f 0x23d251cc8151226) (w 0x28ee40a80070022 0x1064121c2430fed 0x158c4458920947b 0x9cc12f82290eae))))) (q (q (q (q (w 0x86c4938a3d0eb2 0x1fdc15d84011476 0x249420c85b7123a 0xacc40a89130e16) (w 0xb5c51c892501e6 0x28fe237881305a6 0x34c4d1c9a304d5 0x23c40380990216)) (q (w 0x1fac2d985b700da 0x23d2520c9130f42 0x290e3f5810f0216 0x290c0c7889b1481) (w 0x28fe23787eb147e 0x28fc13b82751475 0x10cc18188009477 0x1792522c4191483))) (q (q (w 0x12441d2880f0a0a 0x1fdc51e8911148a 0x244c40a84190ffa 0x235c48e4a458e16) (w 0x122c1f085a30566 0x205420c85b7101e 0x26f2523c70b1226 0x54c48e49bd81e6)) (q (w 0x201c4de82291196 0x1d5c52380331466 0x249c44589210ac6 0x10043ac80f3143a) (w 0x1fdc51e89251222 0x28ec4098a450ffa 0x20543d087eb0832 0x9b4237870b1226)))) (q (q (q (w 0xe7c4244033947e 0x201e20c837d0702 0x201a409c249047d 0x63451380630ad6) (w 0x23408f8003031e 0xce3f589130066 0x18d2403c32d1091 0xce23780331472)) (q (w 0x248a465c14b0319 0x134c29340338066 0x13cc1ab84f8923b 0x1d404085fe9243) (w 0x19bc038860c9247 0xb1c33449239246 0x2040c049278596 0x28b651686da937b))) (q (q (w 0x62a519c0fb07e5 0x14cc2dc4a39829a 0xfc425b84bb040a 0x177a102c30506de) (w 0x12de3b9800d000e 0x14ce00680070fdd 0x26ba3f6c7ed0cd1 0x16c422449af858e)) (q (w 0xf1c4a04a3b8b6e 0xb2416286ce947b 0x249e493897a947f 0x9e44d382c70d11) (w 0xaa2344c28304fa 0xf6c1e8497b82aa 0x1c00685d8948b 0x291e33b80110cee)))))))) (q (q (q (q (q (q (q (w 0x16942d083e5079d 0x99e13382a49493 0x742525c24d0549 0x20241e74a4d87b6) (w 0x292e1238a4a9013 0x293e1c683950e69 0x1bd40aa81530fe1 0x19240d0862894a3)) (q (w 0x16dc2d884468c93 0x1d64209863494a7 0x1bd4229864c94ab 0x296627e852894af) (w 0x15b452dc2c30d61 0x5244754a5d8582 0x12441ae817494bf 0x26bc3674a6188ba))) (q (q (w 0x23aa52ec56d14ba 0xa1400348eb82a6 0x8f41534a6384fe 0xb1c36c4a65911e) (w 0xb1c40e4a678d7a 0xaa2534c56d10b2 0x29ae0aa818d00ba 0x16842b282511011)) (q (w 0x77c0fc822109fa 0x2024525888c9013 0x29a4088818f010e 0xacc16a81df14d6) (w 0x2974475855f0d12 0x1b2c16386e69013 0xf041e38541111b 0x1b5c16386ba94bb)))) (q (q (q (w 0x297427685a094d3 0x294a52eca6714d2 0x7e45338a5d0d06 0x223c1528137144e) (w 0x2024344824704a2 0x6344d882a694a7 0xb540ef89a69363 0x179a533ca5314bb)) (q (w 0x299c16382d503be 0xe241b74a5394a6 0xfc21c4c5b70b6a 0x28ec1a283411252) (w 0x1ba4341840d0712 0xc140038a6304a2 0x1b7c344862b0b6e 0x77c00b86dd0d0e))) (q (q (w 0x9443418446802f 0x1b9c1e38a630512 0x16c400b86e10ac6 0x1a244048a690b6e) (w 0x1b6436081370dbe 0x1b5430381df124e 0x63c45b806d010e 0x249c3608a5305aa)) (q (w 0x2dc1ae806a802f 0xacc00b4389815e 0x62c1598a52802f 0x5e49380170d07) (w 0x8842d084fd03f1 0x21c52e82511496 0x294c16a818f03be 0x54c0aa88590566))))) (q (q (q (q (w 0x5e4938017058e 0x5e00b8683124d 0xb4a341ca6b1361 0x5e00b86c18566) (w 0x4b242cc0750c0d 0x40c01d81331142 0x26c615782d29143 0xd061a283411251)) (q (w 0x4b21a2c35f0a09 0xd84034492983c2 0x63a51dc16d02e2 0x158c2504a538062) (w 0x299e1a184e694bb 0x167c2f2857b0871 0xb5a2bdc48f122e 0xd142d14a6d850a))) (q (q (w 0xacc16a43458b42 0x15042b28a4c94df 0xeb41d982fe949b 0xd64400846494e3) (w 0xb42539c3e5081e 0x16343394a758566 0x27ec34f4a778cfe 0x29cc2d249fb89fa)) (q (w 0x11c44284a738b42 0x272e2ca89ca94f3 0x29ee2aa82b50b41 0x216c12b83c70a71) (w 0x156c2c086710cfe 0x157433c852d0abe 0x19ec2c8846507ce 0x19d212bc15d08f6)))) (q (q (q (w 0x19cc32282571002 0x19b429684d3081e 0xd7c15a85550cee 0x95e53d84fd13d2) (w 0x147c219827f0b11 0x19ba29cc6770cda 0xbfc339839711c6 0x9fc2c4840107be)) (q (w 0x1574338867f0cf2 0x19dc336855f0ab6 0xe5e23d84190aaa 0x19d4400842d0fd1) (w 0x14e412b8521072e 0x15544f48a7b06be 0x14b212bc6770cda 0x19dc33684330436))) (q (q (w 0xa142c4452189aa 0x86c29485970a73 0x29d2290c4d50a42 0x14da4f4c21b050a) (w 0x27a45234a7b90b6 0x29ec33f425784ae 0x13c403281f693d3 0x29f627e8a7b89e6)) (q (w 0x19a433c822913d2 0x19dc2b086030aba 0x152c33f858f0a86 0x135429c82570cd6) (w 0x189407988d68a73 0x19a43f686710cfe 0x157c2ad826d0502 0x155433585890ac2)))))) (q (q (q (q (q (w 0x180e46f83e88503 0x272a3f6c4fd0b41 0x103c3398645078e 0x19fc33b866d089a) (w 0x140c30182fe91bf 0x168c2cf885b04a6 0x19b423488df0d3e 0x180e33f858f0cee)) (q (w 0x19d4400847f0919 0x19c433f82290c06 0x15842af855b0cd2 0x157433c828109a6) (w 0x19b429c8a470aaa 0x95e12b866b0cee 0x160c140c2bb0b45 0x140c15d85a088ff))) (q (q (w 0x291c23f83df05fe 0x19b426a84d30b06 0x149a23fc2570cee 0x227c33a44d38b3a) (w 0x15542d08503072e 0x19b433b843309a6 0xe5c2908a46872f 0x82a12bc47f04ae)) (q (w 0x86c53643979246 0xa02269ca4708ff 0x95e12b84d30aaa 0xbfa140c3430ce5) (w 0xce426f43b5876a 0x13562c381e709a7 0x18b2290c6890261 0x1aea29cc701081a)))) (q (q (q (w 0x15842b686cd081a 0x18ca2aac6b10c52 0x18aa2c1c62b0ada 0x15522c3c6e9081a) (w 0x137a2aac2c10586 0x103431b4603866a 0x102c3b2485b8812 0x18ca3b2c85b0c86)) (q (w 0xb5a42dc73d0826 0xbe41de48df84ee 0x216c3a549e985ea 0x114c4e547658eca) (w 0x1904205876290b7 0x94c0f089a694ff 0x148409982d305ae 0x1a2420086b1020a))) (q (q (w 0x21542aa82c10586 0x250c3f441338516 0x86c523452185e6 0xe941db89228aab) (w 0xa1413f8a468d13 0x2a0e2b1867e9503 0xb4a4adc19312b5 0x442fc4a85850e)) (q (w 0x9fc3b58a63001a 0x86c2f34a87850a 0x2a2e10c85e69513 0x2a362488415101d) (w 0x2a3e4838a710441 0x17862f080770001 0x1292548c5130f89 0x12b432344a585d2))))) (q (q (q (q (w 0x128e25684a28c8f 0x28fa019c3eb0065 0x3545224a3f802e 0x23c64788418948b) (w 0x1ffa089c1131449 0xb941e947ff8ad6 0x2016402841887a7 0x247249ac0111269)) (q (w 0x11dc519491d8742 0x28ce2378244944b 0x1f02549c10313c9 0x11c447147c188e6) (w 0xdce199837291c7 0x13924dbc477136d 0xbe435444e58b26 0x1fee1ef87fa8d53))) (q (q (w 0x275a450c1bd1141 0xbb420249d78b7e 0x112e237844a880b 0x27c2048c4730121) (w 0x11d41f8447788ee 0x2a562de848893e3 0x1212102c5190409 0x1408d4a9788ce)) (q (w 0x1941a54117822e 0x24d208dc4f109e6 0x11a44bf49358386 0xb1616287c088d3) (w 0x26da3e0c46f0fc5 0x144c27247e38592 0x1fee21987fa89cb 0x275a450c0051141)))) (q (q (q (w 0x11c42f9446b88d6 0x101617984048be7 0x812186c46f0619 0x11bc4b6420588ea) (w 0x25b612882d088df 0x28ea4bec50912f9 0x2c15c80df0292 0xe8e1d182d281bf)) (q (w 0x25fe229813f1479 0x296a439c00310e5 0x15e436642c18582 0x26de2d6826d04f6) (w 0x12724ebc27505a1 0x12c408d4a3b8be2 0x120a51ec4ad05f6 0x296e16b848384ee))) (q (q (w 0x2a6625784b10a51 0x204a4f8c30513e1 0x14015826b0ace 0x2a6e0a480989027) (w 0x2a761be833f0895 0x123254fc56b0581 0xbd417c83db077a 0x2a8e082818a9543)) (q (w 0x296e1618a5b0581 0xb4a552c2cd0b41 0x8644d58aa78906 0xb0409989b69357) (w 0x86c01b49b78586 0xb0c1608a5b0906 0x203c49f846e9553 0x16b450388e30d72))))))) (q (q (q (q (q (q (w 0x1af435b86c30266 0x15b435d85670d96 0xb0c54f86c50582 0x26dc4b4895688df) (w 0x4cc2db85ad0902 0x26ac30241338586 0x11bc35f8133072a 0x1af42b086cd0992)) (q (w 0x2a7c3628a5b0582 0x4ce1618aa90d92 0xb06309838f0e55 0xdfa161c3c70895) (w 0x117c2d1444b9402 0x181615d82d288df 0x1ae63be84c90f15 0x1c00680110bed))) (q (q (w 0xd242e145f78eee 0xfe41bc45c38006 0xd8e1b1806a8d7b 0x1b0e2aa82cb134d) (w 0xb4a362c0cd054d 0x249c42a82af04ea 0x238e27e89b28d9b 0x1b0e366821b0d85)) (q (w 0x9dc24182cb148d 0x1b0c366892705ae 0x1b0e22e887e8907 0x6da366c00502ad) (w 0x12b4003800d0022 0x8b61168934924f 0xde249fc0f31465 0x19ea4abc96305c6)))) (q (q (q (w 0x9d452342818502 0x5c335496384ee 0x25bc16989630266 0x26ae10b85fe92df) (w 0x199a44ec21b1139 0x19ba4d9c6790a2e 0x78435749b7860a 0xa9a500c2d7091e)) (q (w 0x5c31642b5856a 0x154427b4a078266 0x85c31688ef0c7a 0x18fc31385fb11d6) (w 0x20e4036808d0116 0x16dc31c899306fa 0x189431487f90b66 0x21fc1e9835f08e6))) (q (q (w 0x18d448689250836 0x15c4245862f0c72 0x23be2af89248aa3 0x1544492c4930831) (w 0x1fd447784190c86 0x243420c862f0c72 0xfac0888a0c8aa3 0x42c087862691df)) (q (w 0x283628686288217 0x18e400680110c4d 0x17e252dc639000e 0x1dac008800d000e) (w 0x4400381b2953f 0x3400386949553 0x1b52555c72f0022 0xa62556c731039a))))) (q (q (q (q (w 0x125c4744aaf8266 0x144c3bc48e98a26 0x4cc3594ab18a2e 0x4e432a46b38042) (w 0x2ad60bf82c51567 0x139255bc1331521 0x287c4d34ab9892e 0xab40d988c3153e)) (q (w 0x163c09981c3124e 0xaec159868d0452 0x95c038885e943f 0x10dc28b81cd0f72) (w 0x122c1dd8617006e 0x16242938211043e 0x12c454c88190ece 0x12cc17d82fd095e))) (q (q (w 0x157c2ae800705ee 0xb4c15d85610bce 0x273c08e812c806f 0x122c1dd8045086e) (w 0x39c2c48527043e 0x12c454c88191092 0x12cc17d82fd095e 0x12dc50f800d05ee)) (q (w 0x157c2ae855b057a 0xb4c15d85610bce 0x122c2324037806e 0x12c440c85890a4e) (w 0x12cc17d82fd095e 0xaec15e80370022 0x144c273403785a6 0x1bca073c59303e2)))) (q (q (q (w 0x106432686f50616 0xeee2c982988617 0x10de09982c70d9d 0x2aca438c58f10e1) (w 0x11fc01b49cf828e 0x271c272868c806f 0x6cc50f8497054a 0x179c0e184b70bba)) (q (w 0x24d40088007153e 0x12c427d84fd001a 0xdc142827b04fe 0x14a213dc55d0ab6) (w 0x16042be827b154a 0xacc1524037806e 0xb1c0e6887a84f7 0x15f615985a089cb))) (q (q (w 0x1cda2c0c40b1465 0x162c37d49c780ea 0x3b43194a1f8b1e 0x16f44b24aa581f6) (w 0x259620c87630c82 0x2ace2f581a30029 0x2aee0d181a10bf5 0x5d40b8805700d1)) (q (w 0x21ee099887a957b 0x2afe09f81470c89 0x2b0623884730cdd 0x1bc2561c13b0c99) (w 0x2b16316866b01de 0x2a9431580ef0dad 0x1b8c42886d4958f 0x6640cd861290a3)))))) (q (q (q (q (q (w 0x2b2e00680149593 0x104c2de84190901 0x1c2ee4acd88f6 0x2b3e3b3800d0022) (w 0x12da568c5bd0b71 0xe3418544b78022 0x18240d1847b0dde 0xea4296430b8c9a)) (q (w 0x82402781fe95a7 0x4cc14b404f841a 0x2b560e688ae83ff 0x62a01ac3010069) (w 0x89c1314ad78056 0x2fe09980bf15b3 0x2b6e28c808110bd 0x16e256ec2cb12dd))) (q (q (w 0x22c43ea4adf8266 0xcdc051804495c3 0x2b8e0e687788147 0x2b961068a910dc6) (w 0x2b9e28c85130e65 0x194c22e87091285 0x10e2574c41f0e82 0x14541b74aeb87c2)) (q (w 0x23c0254aed860a 0x1c4338404b901e 0x6340a587e495df 0x1a0e341818a95e3) (w 0x144c2dc4af3829a 0x9c413785c895eb 0x2bde0a787e48b93 0xc6a57cc1490ba1)))) (q (q (q (w 0x51c39d431b8112 0x2bf60a5890895f7 0x14aa579c2b115e5 0xd1c27b4aff876e) (w 0x25ac39d4b0189fe 0xe9c249496b8266 0x123c22c8a709607 0x250c583c493160b)) (q (w 0x25ac3384b09931e 0xbae07f82ea92d7 0xb5c585c2830d31 0x2c3e15c8698961b) (w 0x7fa588c5630e85 0x9fc4344b13923e 0x2c5e1cc8942962b 0x62a236c46d1279))) (q (q (w 0x134452c493d81a6 0x2c6e2ca873a9633 0x2b7a58ec8b10a59 0x163c4b54b1f8b1e) (w 0x25ae36b87490452 0x2c862ba8427091d 0x29c405583e302e9 0x21c2055c48f0922)) (q (w 0x10a453848718266 0x2c4a591c48f0922 0x168a589c58f0452 0x4cc4ad4b2584a2) (w 0x1d224adc6330dae 0x1d0a593c58f0ab6 0x9fc1694b298aba 0x2cb61a180e69657))))) (q (q (q (w 0x2fe11380bf03fd 0x14ac432835f05fd 0x2cc60e688a4965f 0x9724eec13313b9) (w 0x145c5884b338266 0x71c12e4b118d76 0x2cde0998294966b 0x87c5694b398452)) (q (w 0x9c61388b349677 0x7bc0e581c711f9 0x28ec0e44b3583da 0x72611388fd0002) (w 0x63c16b80e91019 0x83c104806d0422 0x28ee44f8492844f 0x1244249845d113d))) (q (w 0x2cfe52c8746967b 0x118420784cf15c1 0x1d1439384fd0b4a 0x143428985190e8e) (w 0x5a0c7090e82 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,12550848575),(16,6308741166),(25,778327),(26,6124994650490130194503),(27,2040049),(32,7822338328240803946633),(35,8597119583838369095820),(36,313095504809186275352175777794765800718471),(37,564568667813838571134732460167),(39,10048938883754731715258243558865563937642545037318),(72,4243161012903637934105),(76,100615985512595),(77,75264044999737504878420162),(80,72543518999077241895461014),(81,941344690694856838),(82,614091408168631960482851913922),(85,564568668108927922370963021969),(95,4501275802402057142291),(111,815238954265763984),(115,486447588594638895),(133,6752224486891466080280),(137,824246153117778006),(139,963870386419859607),(141,1062978719843991756),(153,516155),(158,65289816507438526236926088),(176,121508115734677),(211,80273610948643),(213,10994736881380184383498),(216,100066833784966),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(225,13087703208),(228,90553363861775363030444484820921146539428907805917190),(231,10847144907794660253702),(232,117661972979858),(233,1116994970223206443),(249,131954013053072),(251,12483649674),(252,15704875146),(253,128655344099466),(255,549472143847866394),(258,2596433186912321187352619006943279),(275,48058859892631142417121318),(277,11289920815357093109778),(278,1026923531660058792),(282,16443211957),(283,1013422079767216174),(284,851282596369686674),(285,1089973376620331187),(286,1089971177462849682),(287,1089973376486105234),(289,1121521666642010306),(290,4243174525351855054870),(298,807167736690852362737047683144),(299,136905372188702),(306,837771247530205330),(307,846779546699489450),(312,4464391319254534053929),(317,12550815914),(320,1053929179525505054),(334,1094504467595583690),(346,102816485359770),(352,8265069165717538734161),(353,4501523517975896342554),(354,409860003831472142),(373,716158662683549838),(385,8634053621978312048841),(387,1117025764669882573),(389,62266542601589535667847226),(390,517964540790104138),(397,1040445877024596103),(398,977398780709625990),(399,1035941177416278150),(400,69521130771167260737863874),(416,2028466291749516073564784185065478),(418,134156526633148),(421,113263389532298),(422,8634008583232654786698),(433,130302598029450),(435,1026924630164873355),(441,132505715466441),(450,100066833784975),(451,12550750362),(452,6493956555211755569288),(457,100067437764751),(459,510079054068609174386283765802),(462,8412670175645416308881),(465,15839232181),(474,72846193301957052991029393),(477,3947882487940049616922),(479,594278926414552331282430550159),(481,4243165518152532975645),(486,12470512453668838203410),(487,1117027414004367540),(488,133055135768722),(489,1026942225639629000),(502,1121521666642018498),(514,8929309628392195866825),(515,596757225045801650684908077250),(519,1026942224498704541),(523,1026944424058880194),(524,1835103),(528,680077632351952946),(530,133605428265141),(533,16711549081),(537,1026942225639678146),(538,119309226336310),(539,102266795712559),(542,1089975025887764626),(545,132503769120937),(546,133606502006965),(549,62871780211578860045393958),(564,436896998114123801),(565,549501283456376894),(566,3579078210303484485654),(567,134155519623325),(571,3210012709596625575950),(574,132506990485703),(575,16712081577),(577,16174530623),(588,194620672491619),(589,73146911988722182323912850),(590,194621209395299),(591,8929066404872709161106),(592,5030641767175432444328564204421298),(593,1859799),(594,16242262243),(595,15705358563),(597,12416393270),(603,1089996466230198386),(613,66498926812511039862808716),(614,134155184021661),(617,1117024664621359272),(618,131957033476281),(620,1117024664621465768),(621,1080992019110232232),(622,1117020816129196200),(623,1117024664621220008),(625,132506990485680),(626,4243215040154167599151),(628,36876296263881447094837295),(629,616566986015765833424005963970),(642,131957302051020),(656,8892357587951592947865),(665,1026919682362458202),(668,9150422813659485626426),(670,113810125013137),(675,1053955574717079606),(676,436879402505281550),(680,121506236194840),(681,102815008792718),(682,1085466478122352670),(684,1026940026280878283),(698,8892357587952868163778),(699,4722911482202070376473),(701,1062973221883265176),(702,16376496315),(704,4243188036150669549590),(705,83568655515672),(707,9150404799260976144438),(736,14351864145614343323654),(737,8671005660219421343883),(738,14942159955973048975366),(739,3187015),(740,123617129618052973334986786),(741,1058448728715903115),(742,2028404384168011861222355525255174),(743,8412728729037172129949),(744,87421510426771),(747,11326598117525976858630),(748,711649014735487006),(749,2028448957264014187361744988487686),(750,1035908187906162790),(751,1089951383434608754),(752,136126905203972540194209550650157849239558),(753,1080944184179867760),(754,15839469781),(755,100067639099446),(756,12507189738243388162054),(757,702641815480746012),(758,990894733030301844),(761,576519582283063358),(762,129757473317052),(763,136351522816120),(764,1053922586415644778),(769,1117024664621293736),(770,1507509),(787,684627416971264024),(803,1859767),(804,702645111263445025),(818,130307833077937),(833,873801694353547418),(834,16242229475),(836,8892344068353730928655),(838,102266662355002),(839,391843406298734618),(840,414381198463688735),(842,927821796849270862),(844,117659825143894),(846,16376365117),(847,134156593750236),(848,391845605254864921),(850,396364600662482975),(852,123708951339206),(854,4243165518152532975642),(855,995414277253963912),(857,12483018798),(860,9150675058121249792105),(862,977399330599723210),(864,1532088),(865,68917073748281861346967709),(866,846779546229465235),(867,1121528814205870288),(870,711654513434509447),(904,936862535503929483),(946,1117015867252736089),(966,8892357587952868188354),(967,126457662546031),(968,60480119693379),(969,596758131887771846590951170242),(970,16108011631),(971,33247747651866065744683025),(972,4058747620858488348719),(973,28413114347620815381717014),(974,1058459725644046478),(975,8264979067335235330075),(976,14362075215),(977,837771247731761298),(978,1035930175721955355),(979,4722915984153504366654),(980,15839617219),(981,1058470171071824010),(982,123709823770769),(983,33249260347934903160397866),(984,11812544665),(985,1080949679992873053),(986,4219253733148815375362849581031446),(987,10671513742),(988,113810125037703),(989,15704998011),(990,131956831281259),(991,1085491220020134095),(992,517963990832963654),(993,1117027414004408500),(994,33249407921889691860066318),(995,7637848342013284106256),(996,8965991420966902775942),(997,4464621033075656671270),(998,222109000089699),(999,11342651537),(1000,12617949337),(1001,12147990681),(1002,132506923630800),(1003,132506923581642),(1004,12550873241),(1005,123709018415257),(1006,132506252411087),(1007,118208171548814),(1008,118208171557017),(1009,391843406298734606),(1010,963850593868234838),(1011,16174743721),(1012,132506252411081),(1013,14362591327),(1014,134156593750204),(1015,80273610948698),(1016,1008886590141939808),(1017,837749804301860922),(1018,8412728729037776216258),(1019,1026944424595808450),(1020,1040449725382910154),(1021,8412710712440109154446),(1022,1026944423991722137),(1023,127008626122806),(1024,1026944424931295426),(1025,68917073716744015410020430),(1026,117658012606555),(1027,1035947225669755014),(1028,118209916428351),(1029,16376365243),(1030,833200019615301654),(1031,8412728724089973891266),(1032,117661569892447),(1033,57128607994349596349423751),(1034,15369683039),(1035,8412710712439907877058),(1036,1876188),(1037,614091407615157571880629059764),(1038,819735405792378934),(1039,824246153252077704),(1040,9150593984536427307062),(1041,113810125045899),(1042,113812004135051),(1043,1013409981984784438),(1044,14315123807345938333762),(1045,837771247597330490),(1046,1876156),(1047,4169401061505165950993),(1048,1080977170870689822),(1049,102815008759955),(1050,12550815898),(1051,842260551895662682),(1052,74962293209726508034818248),(1053,8302030243598126940214),(1054,36876480672772091640733722),(1055,1085491220087185486),(1056,136355549806721),(1057,1117015865105063990),(1058,123157383282784),(1059,121508719665298),(1060,1035945575462789254),(1061,68917073707744516361486534),(1062,131956831969391),(1063,74962293182703809416765640),(1064,4746593933560859955427156911636494),(1065,1013410532143865992),(1066,12483543103),(1067,954867036932235413),(1068,6715263404610951700495),(1069,3579091738697908314141),(1070,1117019166458519654),(1071,4058499894839288782862),(1072,74962293209726508034556072),(1073,131957099716711),(1074,132505715417264),(1075,16108044399),(1076,12349513885),(1077,128657893744736),(1078,1080987070167130256),(1079,1103485275215413400),(1080,517946946456313882),(1081,102265051635847),(1082,9039931536143424225474),(1083,118761685803158),(1084,1035927975893524519),(1085,517946396499173414),(1086,968387732895285383),(1087,8412728726839155589314),(1088,102815008735379),(1089,6936471201761817083918),(1090,896316391606640786),(1091,14429339750),(1092,7651246166),(1093,4464621029226829250616),(1094,133053121708095),(1095,102816753819802),(1096,34760417622455389121798166),(1097,33249407921889691792883726),(1098,36573806500493921026777110),(1099,3800308533151081553942),(1100,132506923573449),(1101,1507377),(1102,1085497267669557417),(1103,9187505493132019597506),(1104,6789163014883785252999),(1105,56524071171448703609356424),(1106,8053899350),(1107,8053997654),(1108,16710811702),(1109,7651115062),(1110,936862532081139847),(1111,4464503913093844484121),(1112,8892357580805304344770),(1113,33249260347934903093248014),(1114,409860003831472150),(1115,113810125013127),(1116,103366643761299),(1117,932351786970505366),(1118,129207784136843),(1119,129207784038539),(1120,33249260347934903160397838),(1121,132506923581610),(1122,11476918411),(1123,1103448986633388082),(1124,265742617940377622),(1125,87421711663243),(1126,544965794837291033),(1127,36875705900513246224801823),(1128,131954013249680),(1129,252231819058208793),(1130,3357699264821437128733),(1131,4243030392569445408790),(1132,120958897004723),(1133,15839494325),(1134,761188061149233288),(1135,12282364073),(1136,2914864804417272758289),(1137,132506923532475),(1138,1085497268072218825),(1139,8412728725739174199490),(1140,4243233079294842822703),(1141,118210050646163),(1142,833200019615399958),(1143,7932816107608877383704),(1144,113812541005919),(1145,1085491219147604166),(1146,963850593868234847),(1147,15369617503),(1148,1482928),(1149,16107610256),(1150,16616688732438838669006218255830958086),(1151,36574175471427834958241839),(1152,136353267253343),(1153,927821796849270879),(1154,1116996073896181912),(1155,8892357587952331268290),(1156,87421510361227),(1157,113261912252470),(1158,113259898986520),(1159,15101264077),(1160,1117016417008984216),(1161,14362984543),(1162,34156212967058508257304590),(1163,15101296841),(1164,1117025764334338265),(1165,16107667600),(1166,1121528814205788361),(1167,963856087936098331),(1168,129207784546474),(1169,927828394320977935),(1170,14497218655),(1171,15235186856),(1172,6789199049178161004692),(1173,66498447057536491931697290),(1174,819734300642762767),(1175,131949650640955),(1176,3210012709596625584153),(1177,123709823754385),(1178,125356406628520),(1179,7379494858986439647366),(1180,508963939410526278),(1181,132506990739625),(1182,98416962224275),(1183,4243161012903638130713),(1184,4501442453732627988506),(1185,8412728726838417309849),(1186,16174743697),(1187,1103485275349622938),(1188,3468253615829677219862),(1189,5756068777307792465944),(1190,114363102093451),(1191,8634116676221453066444),(1192,8855473053671812218942),(1193,936862535235395729),(1194,1053956675907190982),(1195,8486479672687237652682),(1196,28412671625748202878320657),(1197,4340886311298406869728546718457882),(1198,15704875163),(1199,1085496717980852429),(1200,56826413405905891104096402),(1201,101717107785758),(1202,73148276912643758413807648),(1203,12349415569),(1204,1507485),(1205,73147908112890612129693755),(1206,134702792351920),(1207,10603716638),(1208,10671570959),(1209,113810125045905),(1210,36876185524866912287842330),(1211,3357586662186302021646),(1212,12550865053),(1213,846779545692659851),(1214,544997684231815238),(1215,36876480686282340498366493),(1216,55919313100224310939861132),(1217,5829873742162616893457),(1218,102815746990234),(1219,13825204270),(1220,4722911475605067718681),(1221,66498742214450520209424524),(1222,1026944424595751106),(1223,123708816728209),(1224,1058460275534053515),(1225,114363102478471),(1226,1532057),(1227,15704875151),(1228,16174776489),(1229,62871669684262096637902986),(1230,15637807273),(1231,16174940329),(1232,71032878368518053767520450),(1233,3732416506929019298690065548828686),(1234,16376496189),(1235,12080971822),(1236,1049399193229869094),(1237,5829819707764255350814),(1238,3468402267055859392541),(1239,12482764855),(1240,12550865077),(1241,126454441304094),(1242,133606502310101),(1243,7600770183740147687454),(1244,1085495067505434827),(1245,132506252443855),(1246,28412671625756449282711574),(1247,499761),(1248,1540153),(1249,15101239504),(1250,102816283861146),(1251,8929151935873978343439),(1252,67707778714526292569571424),(1253,3468402267056396263453),(1254,873796744135131270),(1255,85765866643483),(1256,8117508747569197695121),(1257,12617998489),(1258,2028466291749552967052931537059858),(1259,103366375415984),(1260,12617908281),(1261,1058460275534569670),(1262,4501275802401184669725),(1263,8634085135073625366571),(1264,118208171458695),(1265,1441949),(1266,87421241925767),(1267,16174776465),(1268,1080981022584717456),(1269,4722884457306241089595),(1270,1908905),(1271,131953744740496),(1272,463919145969926223),(1273,1099010266179010764),(1274,616566683747399422821327765698),(1275,16174522513),(1276,1080965627676860560),(1277,132506923532469),(1278,8929070911221921120426),(1279,1117025764334338260),(1280,1013428675763576985),(1281,12617965721),(1282,66498742345067553988214924),(1283,100065759191064),(1284,1062978719844114637),(1285,1058470170803519626),(1286,83570467921944),(1287,72846451646456524242059458),(1288,6862837375892594237487),(1289,6530642832140206948390),(1290,132506923434129),(1291,4058752127206894788655),(1292,4243246591743059877926),(1293,4722884455657577889854),(1294,8892389114799325806786),(1295,128655343706227),(1296,111611101692043),(1297,1008927826257715356),(1298,396364601467789343),(1299,963870386017198219),(1300,3357699267022003896351),(1301,132506990731433),(1302,8486511180284925698087),(1303,68917073748281311054282909),(1304,716156462922023002),(1305,517963990832963606),(1306,8412728721340187795601),(1307,8412647649397720621151),(1308,102815008792726),(1309,9187505493131415617730),(1310,15772459214),(1311,12214329375),(1312,579424855459306250513600315586),(1313,963870935705796703),(1314,133055739748507),(1315,98967322083358),(1316,1117025764334076084),(1317,102816753819818),(1318,9003105606939358675090),(1319,1080977166776803345),(1320,8264857502583775559738),(1321,91819892392071),(1322,1116976276981891161),(1323,8264979100320718872634),(1324,132506923630768),(1325,98967322034200),(1326,5030641769895663112414069523923122),(1327,118208171581587),(1328,1013422628717961364),(1329,136904499994759),(1330,73146948904731627220058258),(1331,36876296268389995665547306),(1332,117659958689855),(1333,103366643671179),(1334,16711549097),(1335,1532080),(1336,8412728724089973784721),(1337,8707890138418337300668),(1338,12550865072),(1339,133051511169054),(1340,4058765631409378418702),(1341,129758144512186),(1342,132506923581626),(1343,8929233021562488823895),(1344,136901614092318),(1345,127004197142558),(1346,16711647385),(1347,136904902647914),(1348,1085467577835462710),(1349,819754100107386934),(1350,68917073743778261719703746),(1351,68917073707745065244696744),(1352,3947882487389555646478),(1353,87421443252359),(1354,4464548966684519170080),(1355,4722803382617142657056),(1356,16175112368),(1357,100615985537171),(1358,515045623493308057539496787994),(1359,128654941421674),(1360,72543851184605551442641040),(1361,100615985512601),(1362,963853886832238615),(1363,12617965614),(1364,8412589094906788905098),(1365,113261778632782),(1366,8486430115490425069607),(1367,549472143847800858),(1368,128658296397871),(1369,47153494062834282639663137),(1370,47151575232112009846972430),(1371,481917598943272974),(1372,4243237584543737667631),(1373,684626314707345437),(1374,8117486230120816607376),(1375,711654509138894875),(1376,113260301639771),(1377,6862891406993494630427),(1378,7896044219949998620695),(1379,963870386016215063),(1380,1008885483583037465),(1381,68915413302585409808678928),(1382,544988887400448025),(1383,126455918166118),(1384,4501550550019692281918),(1385,1085495067438088337),(1386,36573806464468972835561497),(1387,87421510344839),(1388,2287662007757119340563),(1389,355810761995763743),(1390,10603716655),(1391,576527829895462971),(1392,72846451646456523369603266),(1393,8634112112688173015079),(1394,4746653354682745509547569660157966),(1395,128656685785135),(1396,8302030247994227081244),(1397,9150688561780017922200),(1398,3800452665383265624078),(1399,7895918079570966880271),(1400,64683398121143515860746326),(1401,106665178554525),(1402,4722915980854365241391),(1403,64684431138816591129526358),(1404,87421711753363),(1405,963817603216957467),(1406,87421711687819),(1407,1085497267669303441),(1408,1085496716705767594),(1409,123709555335313),(1410,68917073725759463754014865),(1411,8412728726287990104209),(1412,8412728714190879137937),(1413,963872037163704406),(1414,963869288116199510),(1415,963874235381686358),(1416,133605024981078),(1417,64683287251494898401501239),(1418,16711590045),(1419,68917073730263064254103705),(1420,1085496718316142761),(1421,117655999266875),(1422,72846340947968886174138544),(1423,576523981604765755),(1424,9187564041576979857602),(1425,8412728728487013326993),(1426,120958897037493),(1427,1121513963214520379),(1428,136903559790678),(1429,16711647413),(1430,3984978655114472939567),(1431,596756015861709604625290117296),(1432,540479237975826471),(1433,265743168031834150),(1434,2028404386284037923464322595741730),(1435,549472143847866410),(1436,4501523500931586908202),(1437,132506722099345),(1438,9187505493131415535773),(1439,8671014667416595464278),(1440,69823362135971431585595439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a40bd81870ce1 0x2c320c3c06d026e 0x9cc31982d10576 0x8440c3826104da) (w 0xa640c3c209041e 0xa660e685170266 0x84426384c9167d 0x6c011820d0976)) (q (w 0x84452c40238a2e 0x132400f8747041a 0x127425c84bd098e 0x8c13085c90be2) (w 0xa640f781ed0392 0x1a5c39f87070e8a 0x7e0e685170266 0x4cc0f881870775))) (q (q (w 0x9bc01185cc830f 0x97413181ef03da 0x1cfc383829504e2 0x8e0e681330d2e) (w 0x8c00fc229003d 0x73405f81870e8a 0xaf45a040238a2e 0x61e15d8698817f)) (q (w 0x158c3a480bf1625 0x72635d86d70de2 0x6e424c85450a6d 0x7242dc426f8bde) (w 0x1bc409980230e86 0x16f420c86bb0dae 0x1bc458d873d0e96 0x106456f86f08393)))) (q (q (q (w 0x1d1c2df86bb0a1a 0x9c639e81c9006e 0xa5603d80770b89 0x1bc40e48b2704e1) (w 0x4cc568874a8393 0x1d1c2df85b884e3 0x4cc28b8271006e 0x1cf420c86bb0de2)) (q (w 0x174260837a8533 0x2c044af834703ee 0xf9457088b108ca 0x1c9c27e85a50b42) (w 0x14645a087470e8a 0x1c243a0850d0a26 0x9c40e482ad0d76 0x106439e82990e86))) (q (q (w 0x15342d141c98de2 0x72414c8b2884e3 0x14aa0e4c6f11636 0xedc248429989fa) (w 0x126656386708777 0x8a436b80231111 0xf7c59744bb8dae 0x2044018ac68a8b)) (q (w 0x83c13082270ce2 0x89e36b87090e82 0x17262a080d51499 0x89c2e6c1cd1111) (w 0x8a425d828d0266 0x1f4458542278dae 0x89c3a5428d85a6 0x4cc50982d6844f))))) (q (q (q (q (w 0x7c3a144bb84da 0x1d2425d81f10ac6 0xa3200fc25b0452 0x9cc319801f055a) (w 0x8a43a48b11044e 0x72435d86d70de2 0x8c3a1401f8e96 0x972011c6d70ac6)) (q (w 0x14c436b81330b9a 0x1bc401182ad1382 0x8e00f874b0d76 0x1ff457d895b0ca5) (w 0x14643a18727017e 0x1c243a085b30a2e 0x1ff44668632817f 0x19c438487411022))) (q (q (w 0x168424a88c6844f 0x7c43a284fd1186 0x96e099829b03d6 0x16ec3a3896b055a) (w 0x2fc57d822715be 0x1d243a586d70ce2 0x1ff4400857a817f 0x1d1439384fd1132)) (q (w 0x143428985190e8e 0x1b5a113c7090e82 0x1e842dc425d9666 0x1c243a087fd0e4e) (w 0x171225dc2270266 0x7b412f826f01d6 0x1c1c59b81f103de 0x1b5c09986970e7e)))) (q (q (q (w 0x3ae31987490e96 0x244c51b83730441 0x115c547849315be 0x1a6412885a31002) (w 0xab416982d503be 0x72c0e384bb01d6 0x1c243a0825d039a 0x1aec05f82270dae)) (q (w 0x4dc210818a81d7 0x1b5c09982970266 0x96a05fc6bb017e 0x9442d1845f123e) (w 0xb4c16a81df0d32 0x16ec3a380bf055a 0x1d243a586bb01d6 0x247c15681fe817f))) (q (q (w 0x2fc13689691382 0x724378801f0046 0x21ea011c55b003f 0x1d2436b85711662) (w 0x3ae1568870817f 0x9b44b482d3123e 0x7c0118749017e 0x2c6c35d86d70de2)) (q (w 0xebc1da401f8de2 0x94412685a08047 0x71e036818e817f 0xbfa0e4c1331522) (w 0x227c24741cb89ae 0x96e24883ad044f 0xfb412d83b31001 0x11644838b3c84bb)))))) (q (q (q (q (q (w 0x9be1d987da84bf 0x9d414bc2770d31 0x61a1dac01f075f 0xed416982d70432) (w 0x1ef44318778876b 0x8ae2eb822a8843 0x2b4a25dc0e91465 0x30c115457b89a2)) (q (w 0x100451240c3835a 0x1e622d9c3c70457 0x141c39a45cd860a 0xe2c30e45d78a22) (w 0x1cc22f7ca4f0c1a 0x1d6236bc5190a2e 0x3cc31247278812 0x2aa23a1c3eb158e))) (q (q (w 0x55a3ccc1c3001a 0x1e0a3d0c011001a 0x23023dec58d0b22 0x1ec2f048038a2e) (w 0x25dc1e583d5069e 0x121419384470892 0x163409d8453090e 0x19f427e867a8797)) (q (w 0xfca223c50d0a26 0x10fe242817d087e 0x21ac28684fd0ec1 0x12de3b984b68bc3) (w 0x204628c850d0e69 0x2aac398821d1631 0x146457385171022 0x197c09d875490c7)))) (q (q (q (w 0x24d43cc82aa9113 0x23061828a168557 0x1b62463c13f03fd 0x112248fc73b01f6) (w 0x256e2288487069e 0x1ef43a9858b0ead 0x1cec1e586528b17 0x1d24383873f0d2e)) (q (w 0x1a5e0a88af68797 0x2b2a366c0030d99 0x1b3a39fc0070022 0x74c3c247bd828e) (w 0x25ae2008a3283a7 0x1d3210ec21d0af5 0xf4096457b8b2a 0xf7c1f3812e9427))) (q (q (w 0x3c00985dc942f 0x1c00885ea944b 0x442f14a37801a 0x19ca527c00d000e) (w 0x153c2024a918b2a 0x23560cb88d4880b 0x1e0a0f1c1e30f31 0x2aa650f86ff0b26)) (q (w 0x2b2e3c080370f09 0x249a34ec69d155d 0x2bde10d8ad18576 0x2bee33d85930cd5) (w 0x2c2e0cb819d0bf9 0x19f2586c2bb0689 0x67430449ab9356 0x1b3c2c986e29623))))) (q (q (q (q (w 0x1bf40f887809627 0x2c9e15d87d09637 0x17fa594c1bd0441 0x1bf24c1cb0b1306) (w 0x85c3064a119422 0x10dc3594b2f8e6a 0x163c33f4437802e 0x19ac4bb86f29663)) (q (w 0x2a443354b338c9a 0x2cfe0ca86569523 0x2d063aa882f0c21 0x11b25a1c19512ed) (w 0x165437f4b45833a 0x163c3ab4b478b1a 0x18b25a4cb470de6 0x19025a5c6350b2a))) (q (q (w 0x1b3a5a6c6350b1a 0x10fa5a7c6d90b2a 0x14ca21fc40b01de 0x65c31145338022) (w 0x6843224b518336 0x28aa5a8cb510c4a 0x1dbc5274b5389fa 0x2d56182877a949f)) (q (w 0x14ca4bac59112e9 0x1e6413d45338e9e 0x2d66416822d16af 0x2d6e31981a50c1d) (w 0x17f25aec6170e7d 0x2aee55d8623034a 0x2d7e52d81a1146d 0x29b25b0c21f149d)))) (q (q (q (w 0x6943124a6d8432 0x66c2fd4b63833a 0x1f9a5b1cb630bfe 0x1d43084b6584ee) (w 0x1d5430889150e52 0x68432849159022 0x68432f4b678c62 0x5341544b698c7e)) (q (w 0x296c0d0865896d7 0xf9c0724b5f96be 0x12da5b6c16d02e6 0x1c423b4b6f8572) (w 0x12241c187b496e3 0x2dce15c85328f6b 0x2dd637788b50e51 0x3bc0cd8add0f69))) (q (q (w 0x3bc56e89bd16ea 0x26f45ba47b58336 0x1ed620587b496eb 0x29f25bbc8b50df5) (w 0x2dee2b58b798d0a 0xa9a5bec8bf0b85 0x20b40be8137045a 0x66c56e87b50566)) (q (w 0x10fc5a0422d81de 0x1ed453a82190436 0x2b74205822d04ee 0x2b745ba422d8336) (w 0x18440a386088f6b 0x29d60c0817d00e2 0x2d0639b838d0c3d 0x2dd62d082bd08c9))))))) (q (q (q (q (q (q (w 0x23625bfc1f1155d 0x2ac42dc48d98576 0x1bbc2ca87289703 0x24be49786fc9707) (w 0x1bca11fc8d9047d 0x25a41e54a5794ae 0x159c56e856d075e 0x19fa116c19b045a)) (q (w 0x145c335856713d6 0x8b42b5867915ba 0x8b611689630d82 0x2c2c30b87d30e7d) (w 0x9d452d43cb833a 0x195213cc27904ee 0x254239fc949116a 0x15ac5bd8b4915ba))) (q (q (w 0x2aa45c049518ace 0x159c56e856b12a2 0x258e32c8a3692a3 0x8b413c86c112a1) (w 0x18fc2058746845b 0x208e0a5882284f3 0x102e311840b0ca5 0x2882462c8c503ed)) (q (w 0x43c4f249518106 0x2da42358b6693d7 0x271c30f4a21890a 0x28e01380a2938f) (w 0x42a477c10711dd 0x9643a1410b820a 0x28de10c8b608e87 0x2bb214dc1330535)))) (q (q (q (w 0x119c42d447588ea 0x17862f086be90b7 0x26823c9c2fb0f25 0xb440949a185de) (w 0x1b1606786c4805b 0x2802290c2ed0a41 0x14542e648138506 0x218654c88608b9b)) (q (w 0x2ad2500c3d91541 0x6b459a4aa18266 0x200e1638802956b 0x82a460c5151181) (w 0x12cc5704aed8a32 0x2b960998ae495c3 0x26f247ec1ad11f9 0x119c12249bd88f2))) (q (q (w 0x119e1638262848b 0x12a585c5131125 0x16dc21b404b85ea 0x16de1778792886f) (w 0x235a290c2f70a41 0x11c44ba47938266 0x25d65588ae491af 0x26f22a2ca990a89)) (q (w 0xd6429749bd8596 0x6842f54ae586be 0x62c04c80830216 0xb52085c9eb031a) (w 0x114c2fe49eb8442 0x12143d9882f0c22 0x2d5e49a8b56966b 0x20b4169827704ea))))) (q (q (q (q (w 0x25fc3464b618566 0x14cc34c84b712c6 0x2e065bd8b3492ff 0x2aa459a821912fd) (w 0xaec16b896916c2 0x3240ac4b3585a6 0x62c0c7813100b6 0x2cd42008765020a)) (q (w 0x8b44b48b6108f6 0x1d9408280a0966b 0x8fa050c2d70802 0x62c13580c902c2) (w 0x78455d881f020a 0xb5c4b4821903b6 0x7220edc2d30576 0x2d7c3468a9f020a))) (q (q (w 0xaec1088b3503b6 0x8b44b482d305ae 0x2b7c34641c996c2 0x9ae4338aa9047f) (w 0x2cd630481a50c59 0x72413b827504d5 0x8645c041c996c2 0x163c4bf426b92d2)) (q (w 0x724135868d096e 0x28416b896916c2 0xb4c15d847b045a 0x1b411189a28143) (w 0x41409b818f03fe 0x42c28681330b1e 0x293c34684b716be 0x84405081db13de)))) (q (q (q (w 0xb4c16b82ad0576 0x2865b0822d12d2 0x12dc085c50d163d 0x9d40e4ca4f0d1a) (w 0x2865b080a104ee 0x2abc09b8971156d 0x86c3468a9f03e2 0xb5c15682bb0422)) (q (w 0x4cc57a41db85a6 0x9dc13a868d153e 0x2845bd8aa903b6 0x275a050cb61045a) (w 0x2820edc2bb1652 0x86446f40a18ac2 0x9ae13a8604845b 0x282302c21113c5))) (q (q (w 0x19e2050c56d0ace 0x165430848df936e 0x15ac3ca49718c12 0x1c410b885e92ff) (w 0x268e57e87f090bf 0x26de24989c30871 0x24a4ebc5390de1 0xb40c749ef80b6)) (q (w 0x66431a4af5821e 0x17f25c0c6730c22 0x252c3124b858332 0x19f40c9865e9297) (w 0x2e2615784b6970f 0xb3a5c5c9430925 0x191c53d4b8d8572 0x252c0c98b84971f)))))) (q (q (q (q (q (w 0x2e462148574970b 0x42c37a4b93891e 0x42e05087630ec2 0x14162828a411231) (w 0x6ec24883750f6d 0x2e3c27c8b7d0b3a 0x15ac0df87f70a0a 0xacc4628af50c8e)) (q (w 0xe3c102450585a6 0x141437742058992 0x1bf437c8539040a 0x1bc438086090dda) (w 0xacc488856b045a 0x27bc0c5420585a6 0x2c7c1024539831e 0xacc085856b0f2a))) (q (q (w 0x2d242dc420585a6 0x1bfc09989ef8f2a 0x81416982b30ad6 0x2b742b589ee840b) (w 0x81616982b3040a 0x206e400881b0921 0x17ac03881951541 0x4c33686ed002a)) (q (w 0x10a440d8009001e 0x8144098853085e 0xb5c0df822d03c2 0xb4c159810b057a) (w 0xb4c15981c904d6 0x2d2411f410b84d6 0x123c3e185a28393 0x9dc5ac81c8840b)))) (q (q (q (w 0x72211fc26b0216 0x9dc4bf823f0566 0x1a32085c26b0216 0x258c1e38b591396) (w 0x814226845f0a66 0x2d9425b80a1108a 0x4fc29941c984d6 0x2aa454f81f1155e)) (q (w 0xaf45bd868d12c6 0x1a640e482ad0566 0x1584135810b16ca 0x124c18189b68217) (w 0x8fe1c784748393 0x8fa0e4c9110391 0x4fc3a8430380ea 0x159c085481b8cb6))) (q (q (w 0x1bc420486f48217 0x1dec28a87348de3 0x1024519478f8f1e 0x1acc15789a693df) (w 0x1d7428a872a934f 0x184c59f86749483 0x269c55349839306 0x2e1c31f49a796ca)) (q (w 0x2aa60c98656954f 0x2bd632081930cc1 0x1cc259fc27510d1 0x20042d24b598a22) (w 0x1be42ca875096f7 0x19140cf85fe971f 0x42a2ffcb851296 0x42e5b086b30ada))))) (q (q (q (q (w 0x1d8a4a5cb310cd5 0x1d82598c6f50b1e 0x2d863c487470812 0x1d7a5c2c6f10e01) (w 0x19ca5cac6f50b26 0x235a5cbcabf139e 0x1d455b4b99827e 0x117c15e82049737)) (q (w 0xb5433285a4840b 0x2e7622f82bd0922 0x170a5cfc219059d 0x8cc0d945c3810a) (w 0x1ca2119c2a9054e 0x1ca25d0c7370b1a 0x26425d1c6ef0f36 0x16543f74085810a))) (q (q (w 0xf40064ba58fe6 0x1c042ca8758974f 0x1c4603287109753 0x2eae2ee850f0bf1) (w 0x20e2427c84f05fd 0xde417982fb06ae 0xe6c427435792aa 0x2d643bc4bad85f2)) (q (w 0x143c28a873296b3 0xea40424b5996b2 0x19cc23c8728810b 0x290c45b44799582) (w 0x290e00187eb1226 0x2b0633b84730e9d 0x2ebe3a884710e61 0x11c63aa84710e69)))) (q (q (q (w 0x1fba521c56d1485 0x1232239c5d908e6 0x1faa246c4191002 0xb941bc4bb18ada) (w 0x4c2394bb385c6 0x9dc2824473801e 0x201413589110d32 0x106401987090e76)) (q (w 0x15b45d885670ac2 0x14142b689128a0b 0x105420d884e8a0b 0x2ec61d2841d100b) (w 0x201c5d68a1d06ad 0x290c2b087dd06e6 0x20542828419074a 0x10621abc0330e12))) (q (q (w 0x12c429345058922 0x2ec424644af895e 0x123620c83a5095e 0x15b4489856d06ad) (w 0x201e046899086af 0x107443f835b1231 0xd5e2b583569323 0x21fa521c4011115)) (q (w 0x11ca1a3c2e5068e 0x21fc3fb44738012 0x11cc5dac399175b 0x106428287eb1582) (w 0x106c0524bb788f2 0x12663a184989773 0x2b045db88010831 0x106c249474388e6)))))))) (q (q (q (q (q (q (q (w 0x1fac20c87431777 0x11e45db84190fea 0x1542239c4731582 0x11e6200841f1312) (w 0x2400780131205 0x1d0e08889e48aa3 0x1fae47b85511001 0x62a282c4190a0a)) (q (w 0x23c423947f5948a 0x23c420b841891e3 0x11e424844178a0a 0x1d9c3b784c90926) (w 0x1ddc36f894f091a 0x10642d5841705f6 0x105e28288f106ae 0x106428283470d79))) (q (q (w 0x9cc4458766868f 0x12bc31c8a4f0ad2 0x7040df87770dbe 0x2494200841f068e) (w 0xd1e20b83570832 0xdf44c9808d0fc9 0x124441983d308e6 0x14142398419136e)) (q (w 0xd5c00f8815124a 0x244a1a3c3470066 0x105e20c83471776 0x11e61a38bbb0831) (w 0x23d40a982b30d05 0x7c02581c9100e 0xd5c20c87db08f2 0xd1c17b82ed08e6)))) (q (q (q (w 0x2c2025c4170066 0x1574190434780d6 0x244c40a870907a6 0x1244216841d0066) (w 0x12e02584190926 0xffa20bc7eb0831 0x106424584730fea 0x225448644798096)) (q (w 0x11e40748107130e 0x15a45d784170656 0x244c23989010aca 0x157c02583571216) (w 0x107c24744179226 0x123c521847088f3 0x244c20c82730f1a 0xd5c485855111ee))) (q (q (w 0x11e420c44719202 0x11e4238890c88f3 0x105c4898569175e 0x106220bc9130abe) (w 0xab44634471891e 0x54c0aa85e288f3 0x207424b88fe891b 0x1adc38c8721144a)) (q (w 0x2400780130e4a 0x1dbc38e8bac8a0b 0x106402583a50732 0x14161ab85048aa3) (w 0x125c3bb88ff046d 0x1b7c3b587670ee6 0x15a42a88505175a 0xe641ab85ab0aca))))) (q (q (q (q (w 0x12c20c8417073e 0x27cc1f087f6846f 0x2054384880f1002 0xe941cc8033046e) (w 0x12c20c8417073e 0x63a24bc55f046f 0x1a62282c7b70232 0x27d22a8c27f050a)) (q (w 0x125c40a87091002 0xe641d2839f046e 0x12c20c8033082e 0x1dbc38e82fe846f) (w 0xc601884c4892f 0x646088808f0321 0x46a2d5c111116d 0xa840ac46b789fa))) (q (q (w 0xd2445d818d021a 0x168427884f306ea 0x1fdc25684b30962 0x11cc245845f11e2) (w 0x8dc20b84190096 0x20645da804a846f 0x23c420c8237082e 0x20042384237882e)) (q (w 0x12c1cf87090e82 0xcc11b8419082e 0x11c41f0880a88e3 0x1d0400f880f1002) (w 0xd5c01982370e12 0x12c20c8417073e 0x1e02025c5b90067 0x2bb211bc5d70a16)))) (q (q (q (w 0xcc39f435783e2 0x6040398610882f 0xcc5d180330f36 0x11c601988ce8833) (w 0x2d8c31b8ac90ce9 0x16e601989ac88e7 0x22d2242c0330909 0x235c3af46bd81da)) (q (w 0x2674294473f8e56 0x175c11b87328eef 0x175e1d98492846f 0x17e23cdc03315bd) (w 0x33c13247db95fa 0xd641b0804684cb 0xd860198486808f 0x5f2243c0751005))) (q (q (w 0x404097417d8066 0x13f427147eb81b6 0x1fd61798a2289c7 0x1cd2238c59508e1) (w 0x1e02403c7390b76 0x1d5240ac7850b76 0x1ce2445c7590b76 0x17da395c72b0b7a)) (q (w 0x86c44ac8450b7a 0x1a042dd867c9177 0x74c2de875e919f 0xcc14586b303e2) (w 0x1d642de874c91e3 0x1dfc2dd877a91eb 0x16ec1c7862091ef 0x23fe20d8800871f)))))) (q (q (q (q (q (w 0x181a480c9e708e5 0x5fa481c619039a 0x7ac576417f8066 0x121e50884869217) (w 0x5fa486c0730c11 0x23ec48249138102 0xacc4b0827a924b 0x25864708606929f)) (q (w 0xfc20c0c0330301 0xcc24443f18066 0x60e01981828913 0x1202224c0330891) (w 0xcc1fa44818066 0xfde01983f687eb 0xdb21f9c03307e5 0xcc1b7436d8066))) (q (q (w 0xdae019836a86df 0x20ba1b8c03306e1 0xcc4a4482f8066 0x261e0198b1e9293) (w 0x952010c0330041 0xcc4e542558066 0x264e0198a1a9313 0x21424cec0331529)) (q (w 0xcc55048518066 0x1ace01986b2935b 0x25624adc03312b5 0xcc21f49598066) (w 0x28601980a0887f 0x20f23d3c0330f4d 0xcc53a483d8066 0x269e01989a69397)))) (q (q (q (w 0x28823dac0330f69 0xcc08549e58066 0x16fc01b87868067 0x10b621687dc8217) (w 0x27d63b983d30fb9 0xe9444f857f1371 0x26e44fa87be9373 0x157c2ae842d0642)) (q (w 0x10b61d287210ee6 0x1b1a4dcc1df096d 0x124c248889f06be 0x12da1afc7210ee6) (w 0x27d623f86c7962a 0x15743be8475114d 0x288609c817e9437 0x10b439b85711435))) (q (q (w 0x8250dc35f0706 0x187c50d8a2380ea 0x1cdc2d6835f076e 0x1264334435f885a) (w 0x3cc1f9442d958e 0x286e0e688c88933 0xfd2512c0f307e9 0x7342334a438602)) (q (w 0x29d61e083f288cf 0xd7a54ac30506e1 0x4fc557435f8ab6 0x237e46f83f69543) (w 0x196c33c86a10df1 0x14942c446a18c76 0x2892560c4930b36 0xc141fa4ac7860a))))) (q (q (q (q (w 0x5f445a8ac29593 0x8403881809587 0x2bb6577860e95bf 0x82a155c7a10555) (w 0x1cd23d0c5ad0b52 0x4ec3ab495992b2 0x2c7e180836e95df 0x63c088810d0bbd)) (q (w 0x15142494b639196 0x1c40ce81809747 0xf5c05e85da975b 0x21c04185de817b) (w 0x2ebe286804a87af 0x1cdc5dac5190095 0x16f42048480976f 0x200c2ae877c9777))) (q (q (w 0x2eec3c5842b0422 0x113415e8172977b 0x41c3738749177a 0x1b2c5a08641020a) (w 0x1b40468055034a 0x2bf4465814b0c3e 0x40c07f85de82e7 0x298c59289049683)) (q (w 0x1dcc2268969057a 0xc6c1c18acc977b 0x1cdc2df87a70efa 0x29b4363431b88d6) (w 0x279c3c3831b0f16 0x1bfc0998b490c82 0x12da18dc18d029a 0x1b1e15c816311ba)))) (q (q (q (w 0x43c0148bbd0636 0x187c1eb85df031a 0x5cc5a08641034a 0x5b404e82d48637) (w 0x31c066818d057a 0x19040d2861f0636 0x25120b9c1731682 0x2eba18dc21f1302)) (q (w 0xc6c3c386cb0b7e 0x15c5a386ff0266 0x20c0c6875702aa 0x68c320861f1682) (w 0x5ce0b986610342 0x12da46ec219096d 0x19824c0c28304fa 0x60a536c98112d2))) (q (q (w 0x29b43204acd828e 0x5cc33f819b032e 0x29b615e82ce82e7 0x260407084b70432) (w 0x5b401e8b6e968f 0x2d1e4c08b47025a 0x59c5b7cb9f096d 0x12da0b3c98101c2)) (q (w 0x4b401e80a7171a 0x19844c08b4702ce 0x19fc0ce81970c3e 0x12da053c1730316) (w 0x2604096803d0fa6 0x57c0708b6e807b 0x12da01ec981007a 0xf433041679426))))))) (q (q (q (q (q (q (w 0x5cc0ce81970c3e 0x16f4025403d814e 0x14644b482870f16 0x23c09986cb0e6e) (w 0x5342ef86ff1692 0x284e0c7805b0292 0x26044a2846b0f0d 0x54c37f8b490266)) (q (w 0x187c04583d70e6e 0x63c50986610346 0x5cc053803d0cfe 0x5241eb818e807b) (w 0x187c33080a78316 0x66c0d281a10cfe 0xf60b9803d0c82 0x21a40b9c8dd05ad))) (q (q (w 0x274166816c91bb 0xf5c06389e3013b 0x12a166c8dd030a 0x1e1c365850d0b76) (w 0x4cc363878b13ce 0x1bfc5a4802914c6 0x6343db85530bbe 0x2bf405388dd059a)) (q (w 0x2c2053c7730cfe 0xcec245816582ca 0x2040c142cd8b9e 0x1cdc36586c78596) (w 0xb3401e87630f5a 0xf43b18b07026e 0x177a166c7730e42 0x77406c86a5006a)))) (q (q (q (w 0x2a415c84b70476 0xf640b7817100ce 0x124453889d107c6 0x1b9c43f87490802) (w 0x227c3c585bb0066 0x1dcc390898f160e 0xb3422f803d0ec6 0x5dc2dd8033022e)) (q (w 0x29c43f874901de 0x2c1c44f878b0c82 0x1c8401e8763131e 0xcec4db40358ee6) (w 0x1e1c10f83b7016e 0x2c1c44f887f006a 0x1c8401e8763131e 0x151424840358ee6))) (q (q (w 0x2a610f83b700cf 0x36605c816b05a9 0x27408bc1370305 0x36410c84b7049e) (w 0x3bc4db84910676 0x29c51f86410e92 0x16ec019803500da 0x1e2c43f80a90f0e)) (q (w 0x1d8c4c78b07113e 0x3663b98721007a 0x10cc1f1811702dd 0x1b406c8a71013e) (w 0x19043a480ef006a 0x1e1c2dd8033147e 0x227c3c5887f0152 0x1dcc390898f160e))))) (q (q (q (q (w 0x25a4053803d0ec6 0x27e22f8490806b 0x82053c03d0ec6 0x3662da80a98a1a) (w 0xcc3738803110d 0x1074036878b0b76 0x19fc01e876316c6 0x1b2c10b86410332)) (q (w 0x12a08bc0350c3e 0x16ec1f185ed1692 0x66433f878b0872 0x1dcc39084330c82) (w 0x187c06c80a70666 0x1e0a0b5c117006a 0x1bfc55b88c509ee 0xd744e3898b029a))) (q (q (w 0x109c04d835306b6 0x19fc01e8763113e 0x29c21986410332 0x1b2c10b87730e42) (w 0x1bfa0b7c0350c3e 0x5ac1f181330bda 0xccc08b816f0872 0x1c843b980a70866)) (q (w 0xd430f81990cfe 0xaf455e40a78c82 0x1e342ba891107c6 0x1e1c4fa87210ee6) (w 0xd401e8763014e 0x29e10d8544806b 0xf43b1845f0069 0x45e22f848e806b)))) (q (q (q (w 0xd601e8763006a 0x5ae019888d0095 0xacc5a4416f8a16 0x123c1f085a303bb) (w 0x1c843b98a7108ae 0x67c30f803d0ec6 0xb3601a86410cc2 0x54c03583d70161)) (q (w 0x2d24159868314d6 0x1244400845b0676 0x1dcc0b782cd0926 0x19fc01e87630e42) (w 0x19840cf861f15ea 0x5be39b8641006a 0x1dcc2dd825d0f15 0xb3601e87630e42))) (q (q (w 0x1dcc1668a3502dd 0x19fc01e87630e42 0x19840cf861f15ea 0x14ba0b7c641006a) (w 0x29c25b42cd8b3a 0xedc1dd88f90926 0x187c0b78787043e 0x190401a8661033e)) (q (w 0xd601e87630e42 0x7fc5578ab50419 0x1dc439b89c70a32 0x5542e540a78e3e) (w 0x86405386ca82df 0x1bfc5a484b7027e 0xacc15d86610eae 0x1c843b987fd12d2)))))) (q (q (q (q (q (w 0xb4c15682d70422 0x1b9c01e87631302 0x29e01a8105111a 0x124c40980a30d5d) (w 0x9c49b40a3891e 0x41625b8253025a 0x6f40f088570259 0x28c2178429020a)) (q (w 0xb4c053818f0316 0xf43b1898105ae 0x81433040a3806a 0x204c30f8431032a) (w 0x19fc01a81bd0432 0xf43b182d70146 0xf415d84b6807b 0xd601a898105a6))) (q (q (w 0x2aa01ec50b0095 0xffa051c45f057e 0x15a418f40a7963e 0x10745dc40ab87fe) (w 0x41620a87210ee6 0x1d22129c4030e91 0x2a8433042bf8ad2 0x12142df8786863f)) (q (w 0x1c843b98401143a 0xdfc044861e8667 0x16fc1b08383072a 0x22618980350ec6) (w 0x247452480bf10d1 0x177c044878709fa 0x103c22f844d029e 0x7d415b87210ee6)))) (q (q (q (w 0x16844a38a488627 0x19021f1c4fd123a 0x1040c080ed025e 0x1b1411780cb096e) (w 0x5dc56e8721054e 0x10636582b7006a 0x170418782531051 0x1b403b807b06fe)) (q (w 0x2ec373861f0082 0x8cc1c183950722 0xccc24283610366 0xf8c3c385bf0112) (w 0x1aac38f87710626 0x1d8c2308463089a 0x1dcc207832308be 0x1b2c0fa82b70e42))) (q (q (w 0x42c3c54041806a 0xd341c040898b7a 0x8ce2c6804a8217 0x94e27e84e316f5) (w 0xeac2db84d1109d 0x283a189c2f305f2 0x9342d141cb8396 0x95e12b86808667)) (q (w 0xd8a1a5c3550695 0x1661be80b300b2 0x2ce45c894d02ad 0x1bf20abca4b13f9) (w 0xcfc161434d8452 0x20041b987e88587 0xf8e11488c68723 0x100e2a0864714b9))))) (q (q (q (q (w 0x1242183c45b060d 0x175c4c6442794e2 0xd0c03a836c8b6f 0xc361a1830c8b97) (w 0x1c622f6c7e91319 0x139401046a58f52 0x1c40bf46ab84da 0x105c56186f28e3f)) (q (w 0x13f43d48a72882f 0x13c41a9811a8ee3 0x213e1d4852a8fd3 0x215e0cf87d10c65) (w 0x21a61db8ba30775 0xcec3f280870161 0x10cc400815306c6 0x16dc2d182b514d6))) (q (q (w 0x94412387410b42 0x1c241da82af05a6 0x154c0a6809c910f 0xb4c12788f9110e) (w 0x28a04ec3b5055e 0x64c32987410e12 0x18cc47c809d0ce2 0xed415782d304fa)) (q (w 0x19c40a6888e813b 0x1cf40d0819b0ca6 0xb4c13e8633013a 0x29ba04ec3b5055e) (w 0xed404e86990432 0x19c41758af0813b 0x183c0d18653033a 0x28e04e873d16b6)))) (q (q (q (w 0x1745518985003d 0x2be405187e500b6 0x68c329819d0ce2 0x27439e8b5b0c1e) (w 0x207c0af8a028147 0x63c0a68027003e 0x19c405181030316 0x68c5ad819d0ca6)) (q (w 0x28e04e860f0e7a 0x7c15884cb12f1 0xd743a385bb0066 0x2ba43a584910aea) (w 0x1c2421884291286 0x5760ae80a30e82 0x1f4c0ae88130d31 0xa0c450415f8146))) (q (q (w 0x7c14682af0d32 0x40c0c7802710a6 0x57c32981950ce2 0x57e051809d0c1e) (w 0xa360a68ad70aa5 0x7c59f829705a5 0x194c0cc8671051a 0x183c0af8633033e)) (q (w 0x9dc0164297813a 0x44c0c78297161e 0x194c338828d003e 0x57c319819f0332) (w 0xb604e860f0006 0x18cc0cf82bd0ca5 0x28c04e860f10a6 0x44e13b82d703c2))))))))) (q (q (q (q (q (q (q (q (w 0x194c319815d1025 0x44c33881950332 0x61c051809d0c1e 0x28c1d782d28147) (w 0x194c5b586708147 0x18cc3cc819f0332 0x183c3a0828704fe 0x77c051801f013a)) (q (w 0x1f92089c2d505a6 0x7c016883312f6 0x194c34b82a882bb 0x1e640ae8671032a) (w 0x2743078741120a 0x77c051801f005a 0x44e08982d505a6 0x19c40c580df0231))) (q (q (w 0x18cc32981990d2e 0xb4c089827d10ae 0x7c016809d0c1e 0x28c00f82b30146) (w 0x14842e78b92805b 0x28e268852c813b 0x742089c39506c1 0x1b0400f415d81aa)) (q (w 0x61e119873a82bf 0x746591826f1001 0x1a640be8137111d 0x29a401682d50432) (w 0x57c3ec842d0566 0x602146c177003e 0x5dc5768a69005a 0x1f6421642978d76)))) (q (q (q (w 0x7c0af828d052e 0x1f640af428d82ee 0x13b45264297803e 0x223c4058b0d02a6) (w 0x91c05f8a4b04a2 0x7c159851b120a 0xbac0c3874885d7 0x1434534874b0b76)) (q (w 0xa34338829702be 0x57e0af85510d76 0x61e262839306fd 0x223c146c4fd12b9) (w 0xb4c14bc0bf1496 0x1d1c00f82b305d7 0x184532439382be 0x86c0fc82d10016))) (q (q (w 0x292434c89fd09fa 0x7c01b82b30726 0x26621c9c15f0e8e 0x1d1c00f86990566) (w 0xa342be43af82be 0x8c42a7827b056a 0xe4c0af8747075e 0x2574152401f803e)) (q (w 0xf6c0ae415f854e 0xa3628b87ae82bb 0x200441d84051511 0x1a942d085a504a6) (w 0x1b9436f84e109fa 0x14ac1d18a8884a7 0x16ec37285a51076 0x1b3a15ac8430dd2))))) (q (q (q (q (w 0x181c03a8ab705d6 0x844544821f0d62 0xc3c0e4439385aa 0x2ecc4aa87fd1002) (w 0x1b7c41d83930daa 0x1b9428186e31086 0x210a187c6e90b76 0xc3c2dd86e51376)) (q (w 0x1f1436743938dd2 0x1ac40af860700ea 0x844544821f11b2 0xe4c36a82d50dc6) (w 0x1b942d685a9061e 0xad615a86e90b76 0x94c35283910b49 0x1b7c15a84e109fa))) (q (q (w 0x210c37485bb0dca 0x153434286b684a7 0xeac41d82ff0d3e 0x138c58c86a5113a) (w 0x1b7c27084fd0532 0x1ddc2f342b58dca 0x1b9412982bb1512 0x1aca187c6e90b76)) (q (w 0x1b8c367834301ce 0xacc36a86d909f6 0xaec54485e7056a 0xc3c2dd86e51086) (w 0x1ac21c8c2530dd2 0x28c190833f01ce 0xe945d9886510fe 0x140c2ce83910f7e)))) (q (q (q (w 0xad4371830f09f6 0xaec3678a890bce 0x16ec37282530566 0x94e37486df1086) (w 0xad609980170d9d 0x176a187c35506f1 0x1a4406083d500a2 0x5fc00d895b1312)) (q (w 0x1214193813902fa 0x12ac16b401b86c2 0x4e60ef87988183 0xf4a190c2d505a6) (w 0xdf41bf8327865a 0x169c224875486f3 0xde439a8369089a 0x6342488493026e))) (q (q (w 0xda603683830ede 0x124a1c8c0810d91 0xdf41bf8491064e 0x1b43b783910e6a) (w 0xc9e1c183690cfa 0xda63b7871d11fd 0x5dc2d68b8708ed 0xe461c1809f064e)) (q (w 0x3ec30e8a370181 0x2c9c0bf8183032a 0x197c1c8863f1112 0xe0c19385ad013e) (w 0x12441b484928183 0x255c563873486d3 0x1584372855d0ef6 0x18fc1b484010e8e)))))) (q (q (q (q (q (w 0x1c7444f83550862 0xe4624884930ede 0x1e021c9ca330f0d 0x231432384f3156e) (w 0xacc2ce82110dfa 0x293c13b82d305ae 0xebe24886c904d6 0x2b1c3bd85630725)) (q (w 0x23e411089530e6a 0x1dea1c9c0f3037a 0x1ab43c38563112e 0x241415986fd027e) (w 0x9cc07986c90726 0xcb431f83af0dca 0x1e2422d88011286 0x100432f87550722))) (q (q (w 0x1244249809f089a 0xda43a380c10cfa 0x16b41c1876f0e3a 0x2aba060c761064e) (w 0x130427a4327855a 0x1d540a386fc86d3 0x5bc0fa849a8723 0xebe18a84c48727)) (q (w 0x55a1dac40d1449 0xb5416988fb0272 0x13b413d41398566 0x14ec29f84a70afa) (w 0x102424244058ac6 0x11de289879a8893 0x200215fc0fb057d 0x1dcc390849b9132)))) (q (q (q (w 0x1306164896e894f 0x12da265c05500d5 0x94425b44f58436 0x14fe16a82d303be) (w 0xaa44b4888f0641 0x1aa2a8c14d056e 0xcec0c680b102aa 0x271c33f85d70aa6)) (q (w 0x154e179806d0102 0xf5a021c0430279 0x1ac058867f02a6 0x88444780f30302) (w 0x77c4dc86e703ea 0xb54169803302ae 0x169c082833b0e92 0x129c22d80350b62))) (q (q (w 0x20045d085530b16 0x2d2415987730e42 0x129c47141058926 0xacc29f857c827b) (w 0x13b40c343d79692 0x15e408281570d72 0x1004196878b0066 0x9b426a845f1002)) (q (w 0xb4c248849307da 0x169c0e88b4d05aa 0x1e1c15987210ee6 0x4165a4858b027a) (w 0xb5416989f90271 0xe1a253c2b30ee6 0x16c410581eb0166 0x2ce5a482b30b5e))))) (q (q (q (q (w 0x162c09e8105094d 0x246a082c3d71692 0x202a253c45714e2 0x41425384d58a7e) (w 0x162c5a482b3027a 0x41636587210ee6 0x1df209ec2b716d5 0xacc26a42b7857e)) (q (w 0x2d2226acb49057f 0x15f6108855394de 0x4143b185a706c1 0x1dc22edc4d5089a) (w 0xb4a271c29909c6 0x183e5a482b302ae 0x169c30780a10d95 0x187a307c1050ec6))) (q (q (w 0x1e643c382190226 0x1354226877309ea 0x1d8c2d3860f0aa6 0x10453b4113820a) (w 0xdf4036808b0166 0x176c1c1838b1742 0x146c11083d709de 0x15f426a81050ec6)) (q (w 0x162c30780210aa6 0x44c0de85b11692 0x10417587868083 0xd45a482b30226) (w 0xb4c12383208083 0xacc13381568167 0x1b045a441059692 0x91c19081048227)))) (q (q (q (w 0x1042c6874f0226 0xb52133cb490566 0x16bc44142eb8422 0x7ac03685b10042) (w 0x99c5a4827b0566 0x4c419d881684cf 0x10bc05243d7825a 0x7d44bd44d58852)) (q (w 0x1042c68a308aa7 0x162c0ee855304ce 0x169c019457d9692 0x1fdc3fd85a28bb7) (w 0x9a60c7826910de 0x22142d084ef0701 0x55c0c7886f0d8a 0x2e84134874d0142))) (q (q (w 0x84385858b0b4e 0x15f40ee82670b62 0x16345a4874f0226 0x1fd41dc40a18082) (w 0xd8c2d180b1094e 0x94459480290a02 0xc8441b8297017e 0x1c2c0c7818d05aa)) (q (w 0x162c0ee855304ce 0x16343a785510226 0x2841b28b490082 0x28408281128143) (w 0x66c52a84848143 0x9d429941138b4e 0x1d3c19041dd84ee 0x1042c68b490566))))))) (q (q (q (q (q (q (w 0xcec1b180b084d3 0x200422f81390926 0x1134089874d094e 0x2fc128827f0b46) (w 0x2d340ee8269052e 0x1634385874f0fb2 0x28453b82670082 0x162c5a481f50566)) (q (w 0x4145a482b305a6 0x1065a482b305a6 0x602050c4330a89 0x13f435241058596) (w 0x21345d5850f0227 0x1e5402541dd8bba 0x1d740cd863a84cf 0x9e43b042698cf2))) (q (q (w 0xb043b042759466 0x192435f42c18bde 0x23c42de86f486c7 0xdc39543b983a6) (w 0x1cbc38282fe8a8b 0x1c122a9c3b3074e 0x203c59e457d9766 0x60a2c6c6d30daa)) (q (w 0x10da2d8c1770982 0x1b9a2f7c5ad0066 0xe02307c6d9048a 0xd12319c2e305ca) (w 0x2dc4329454b8a96 0x17f632285fd0c46 0x17de52785bb0bed 0x1a5e116864984d6)))) (q (q (q (w 0x255234cc0330ac2 0x1674196864714f6 0x203c248845b1002 0xb0a196c2d30fee) (w 0x2df44458a0b027e 0x15ac32389f30f16 0x1d2c38085a70ace 0xbe420a83e107be)) (q (w 0xb4c15e8663065a 0x210439282770fee 0x2b7a161c5bb037e 0x15b43a3819901de) (w 0x210438e87fd0c7e 0x43c2f140ef837e 0x13e41ba818f0f6e 0x270c1ef89f316fa))) (q (q (w 0x24443e188c5065a 0x191c07788cf0fee 0x6f42b685670ad6 0x1c743fe861d04ee) (w 0x201c0df88410586 0x1a6401985ef0ac2 0x3bc324803281df 0x28842fe40ef8ac2)) (q (w 0x1882087c181158a 0x2252161c6130b7a 0xcb601b8b6504d6 0x17f607783758066) (w 0x1fdc24883731001 0x15f41b9c3a5095e 0x3bc2fe8647874a 0x2d941358aaa8bfb))))) (q (q (q (q (w 0xca077c5fd01de 0x9dc2fb45fd9082 0xb4c019869703b6 0x3be2b080ef0566) (w 0xdca0edc3a5095d 0xcb413bcaab0386 0x3bc0198b6504d6 0xcb62f7804a81df)) (q (w 0x1e62324c4090f09 0xa0c16746998962 0xacc0af469f8432 0xeb61d685528d73) (w 0x772146c2c70519 0x4cc58541dd8012 0x1aee28487ca8aa7 0x274a35fc5bd0065))) (q (q (w 0x2a6405046c18562 0x1b2625788388143 0x82a384c82d14e5 0xb2c4e5472b8596) (w 0x1cee0bb87b48597 0x5f239ec5171165 0x6fc0e542c98592 0xd5e09983568397)) (q (w 0x1352189c2fb0625 0x66c21f44d58862 0x2ae08380aa887f 0x16321c9c00b0725) (w 0x4cc355458d8dbe 0x6e099801a8d57 0xdf61d3808b06f9 0x1e9a0eec00f03b9)))) (q (q (q (w 0xb1c39e47418b76 0xc4e17783128e7b 0x1a3a4c48b1321 0x162a3ccc28304fa) (w 0x265c0c647a78ab6 0x1c5c2c986ea8f5f 0x100c17485408f6b 0x202c20285c88807)) (q (w 0x1c62153c2b3054e 0x1caa202c70b0b22 0x1f4c19045c980e2 0x1f0e1568b368e57) (w 0x14ba1bac3750bf9 0xe3c06044d789ae 0x18842dd861c8183 0x109615d8424871f))) (q (q (w 0x1a5a297c9a7071d 0x204039852f134e 0x15c0ac452f81de 0x291c15e818d0f6e) (w 0x279c05a88f90566 0x1a5c11683b7043e 0x9ac5ae422d86ea 0x8b407789a700ea)) (q (w 0x17f65b2806d0a5e 0x8b42fe8a23071d 0x1b407785ad0a5e 0x1654557422d8066) (w 0x8441ab452f827e 0x7c429782ad05aa 0x14be3468a7d153e 0x17f6159882d16ad)))))) (q (q (q (q (q (w 0x14cc49389630a5e 0x269c5b2822d04d6 0x18141ab426b81de 0x9ac4d3822d01de) (w 0x2cfc4938a7c86af 0x2db2297cb6504d6 0xd5c54f460580aa 0x9ac59f868d0a5e)) (q (w 0x9ac59f85fd16ca 0x8cc339426b96ca 0x14be0ca865486af 0x1ede33185bb0cbd) (w 0x1c023e2c1951359 0x1d2a3e5c6fd0b76 0x15ac47b856d08ea 0xdd423d86970182))) (q (q (w 0xcc13580ef045a 0x1d1a3a5c0330b76 0x23dc3a5856d08ea 0x1a5c060822d0ad6) (w 0xcc077837508f6 0x1872019c56104d6 0x4cc20c40ef80ea 0x177423a8694845b)) (q (w 0x2d44554863684d7 0x14ac0f1852686eb 0x78e49084ff0fd2 0x19bc39481470ddd) (w 0x1a5e35e86308833 0x6a35ec0ed1379 0x78c35b401b88a6 0x1b5434b86ee83c7)))) (q (q (q (w 0x1cd234bc66f0e52 0x13323a5c67d0102 0x159402044cd8a9e 0x1d3c2c8876a8ff7) (w 0x205e3e989828b23 0x13e240fc06d0e79 0x1222278c4f10d32 0x2d5439a4839834a)) (q (w 0x214e0e68020909b 0x101e1ef8433080d 0x10242bc033003d 0x21be5d488658ab6) (w 0x3400380111749 0x221e01989049107 0x19c4216840d1591 0x245c43a440d8c4a))) (q (q (w 0x2c12338c45f022e 0x21d64c788e710fe 0x22761e389890cd5 0x200245cc569003d) (w 0x126a463c6770cda 0x138427e8a3d0d4a 0xd9432346a596b2 0x1a963ca86a50c8f)) (q (w 0x200246cc27d059d 0x6fc14189430086 0x116c22b845f037a 0xcd429284da8087) (w 0x1ce0398b4289b7 0x4ee09d8abf0c99 0x117c32c864f1001 0x1bdc37688008a4b))))) (q (q (q (q (w 0x273c09d86f291bb 0x186c0ca865c8277 0x132e26580b691c7 0x5f407d89610da9) (w 0x43e2ff810e91e3 0x241247dc21b0145 0x72a48ec033057a 0x1b620e5c4fd136a)) (q (w 0x180c24947bd8f7a 0xcc00b44d389a6 0xcce12883329243 0x1cf249bc27f1361) (w 0x2b624a3c1ef00f2 0xfe44ed494d81ee 0x75c25c43f990fe 0x118413841d983b2))) (q (q (w 0x11860f8828c84e3 0x13e205ec3290179 0x173c24843298946 0x6ae2ea81aa92b7) (w 0x12f60e685170979 0x175627e8a090d6d 0x1f52238c3c708e1 0xe3441c495d8ee2)) (q (w 0x2586204899c9073 0x1f724b7c3d9025d 0x136626c84dd0672 0x25e630e80710cf9) (w 0x22b2048c4010121 0xf744b748ad8056 0x15ee2bd86f487bb 0x1c461a4871109ed)))) (q (q (q (w 0x137a4b7c5bd1595 0x123a19ec33d03d2 0x524bdc491162e 0x43408888ef034a) (w 0x7de0fb8b009317 0x127a4c6c55d1709 0x22324c7c0330016 0x33c440488d8066)) (q (w 0x229a440c033047a 0x224242896514fe 0x91c16948a78ec6 0x220644082af12cb) (w 0x10f621e89650479 0x22340c08803056d 0x85c03880330dce 0x26044698640856f))) (q (q (w 0x1e1c27a82d704da 0xd401986e7056e 0x13d60f082d6856f 0x88c36582b70c3d) (w 0xade11788810cfe 0x5ca0b3c98102cd 0x1904076888d11da 0xadc0b380330dce)) (q (w 0x88c067822f0196 0xcc21e88810cfe 0xb4c4b38b8882cf 0xd438f41739302) (w 0x1b2c44681730c3e 0xac439582a282e7 0x8bc5778660845f 0x59c0b981370ee6)))))))) (q (q (q (q (q (q (q (w 0x2d0402e898e82e7 0x228a117c18b031a 0x63c013814d1302 0x8bc0aa85df1682) (w 0x5ce0b9867f1066 0x1e1c4468041175d 0x2cac190422f8d96 0x1e2c13d82b30547)) (q (w 0x59c3b9822f0b76 0x113415f422f8f0e 0xafe127816c856f 0x5ce15b8173114d) (w 0x8bc15bc72106e5 0x10f401a8172887b 0x1044468bb6806b 0x17b201ac6cb006a))) (q (q (w 0xc1c0af8173943a 0x2243b1835f0566 0x1dcc0b3822f006a 0xadc3b140358e42) (w 0x113448c41678112 0x17b407385b909f6 0xd0c39087730cc2 0x14fc2d140e78eae)) (q (w 0x39a117c2bd08be 0x8bc0b3873706be 0x39e37f80890ec6 0x28ac5078ad10be9) (w 0x13f453e8685097e 0x1c843b980e70f06 0xd404487630d96 0xa1413f84b681cf)))) (q (q (q (w 0x1674113416785a6 0x29ec39087730a02 0x59c01a855d0d0a 0xab415e831e844f) (w 0x89c3c181f10082 0x1e2c36586ff0eae 0xd407387870b76 0x1e2c0b380890ec6)) (q (w 0x22607387870b76 0x2ed2073c2ad1381 0x2b443844167911a 0x12fc2938a2b0742) (w 0x1e1c3be8a7d09fa 0x144c28685170f06 0x5ac01a86cb0e42 0x59c39b80890082))) (q (q (w 0xd636580410112 0x1242033c0670fb9 0xde424940899746 0x1574183817282cf) (w 0x5ce302818c82d7 0x18c431c862f07f1 0x18f4287832c844f 0x18c45d8863f0b76)) (q (w 0x1074321862f0c72 0x8be2b487fb0c76 0x8ba15bc5650069 0x18bc318880f044e) (w 0x292113c4150c72 0x106c2b2862f0c72 0x18b2052c41d082a 0x144402581331242))))) (q (q (q (q (w 0x190c31f85bb044e 0x18f42b2858b083a 0x7342a940a5814a 0x10742b48804844f) (w 0x18bc20a80a5120e 0x18e42f640a58c72 0xd2117c0a50c5e 0xfac2b285830452)) (q (w 0x124c15984a6860f 0x2943178639091e 0x261c01a40a5845e 0x15a431d85090aca) (w 0x18fc2dd80a50c5a 0x2962af8643045e 0x20a2117c5630069 0x189a18fc44f08a2))) (q (q (w 0xcb657e874314be 0x18fa1fcc55b0069 0x16f42df8643006e 0x18a42de8476882b) (w 0x157c45e86430c7a 0x55431686370946 0x5545a58083031a 0x1d0c3138083031a)) (q (w 0x279c506863e887b 0x11464388034889f 0x279c156830703fd 0x10040534307827e) (w 0xc1c31f838b13ca 0x35431486310a32 0x63c0c5806d0116 0x23ac086862d1696)))) (q (q (q (w 0x188c5a88453087a 0x18dc20a8033140e 0x28cc31a40a78c6a 0x1b942df86da81ab) (w 0x105620a8636860f 0x156c019832113f9 0xacc4b282b3105a 0xc8415182a48643)) (q (w 0x1d32151c2b3105a 0x2492152c7550b7e 0x10f615983218066 0xa5c48244b78546) (w 0xacc01984b705a6 0x15ba293c2a3096f 0x24141288247054e 0xa8c159803305a6))) (q (q (w 0x153c11882a68a7f 0x18fc07986e4854f 0x161c2b1860e8aa7 0xa8c019853f003e) (w 0x1b4c1b9843c8b07 0xcc36a85830db6 0x8cc36c443d8546 0x10f458184350b0f)) (q (w 0x1b6c2b18253006a 0x17bc29f82a30b06 0x12da21ec0330daa 0x10f4074842d0a7a) (w 0x10f601982a30daa 0x1b9401a85bb0b0d 0x5c48289e7054e 0x146415186e90566)))))) (q (q (q (q (q (w 0x149c01986b1087a 0x12de5198758887b 0xd5a293c3750d1d 0x22140184357888e) (w 0xbc40d98087031e 0x54c3fa846509be 0xc840ef882d0aa2 0x13b4280880b052e)) (q (w 0x223c03082d503f2 0x241405f8a4b04a2 0xc615982d30066 0x180c0b2806d0b61) (w 0x21e09b84c5067a 0xb24227819b0bc1 0xb5410880210412 0x6cc1d7840e82cb))) (q (q (w 0x71404382e30986 0xd5c293814f02ca 0x7c4208031085a 0x8421e853f105a) (w 0xd40f581df002e 0x4dc14b8321054e 0x18416a81f909da 0x202c05f8a4b111e)) (q (w 0xa8c019890504a2 0xc7200bc2b305a6 0x200426285d70622 0x253c36680130362) (w 0xc84123853f105a 0x223c03081f909da 0x202c22f80bf1496 0xb540ef84d304a2)))) (q (q (q (w 0xb4c0198905052e 0xc600b82a30566 0xb8c40083150365 0xe1452981b0810f) (w 0xc40a98087098a 0x202c276801709a6 0x223c05f806103f2 0x292c0ef829704a2)) (q (w 0x14fc16982d5120a 0xacc41680330546 0xc615989d3002f 0xdc58d85bf13bd) (w 0x25ba043c6b30772 0x2b0416941658b7e 0x1d7c218828705ae 0x1d7c218848f02ca))) (q (q (w 0x3cc00f41b182ca 0x1de40e6855f1192 0x8a40d8855d0c7a 0x1d7c01986e306be) (w 0x1e320d8c78102ca 0x7a0e2c5ed11fe 0x17b420081c5127e 0x5943af876b0e32)) (q (w 0xa5e3a980330dc6 0x3cc2b188970ef1 0xa5c01a81c5003e 0xcc37185ad04e6) (w 0x5943af876b0e32 0x17b44008b90852f 0x74c14b863d0a42 0x1dac38c86fb0362))))) (q (q (q (q (w 0x6c63c081650ebe 0x1dac38c81c50061 0x6c43c081650ebe 0x1d42ae89748363) (w 0xaec54f82190c36 0xcc44d82d705a6 0x20543b582430e66 0x5943af87190a36)) (q (w 0x205415186fb150e 0x19320d8c1b10a36 0x19ac22f8b330326 0xedc2e5860883a7) (w 0x1bbc2d484910706 0xa5e37686f306e6 0x634513802b0125 0x462153c0330316))) (q (q (w 0xa9c4398539019a 0x87c16641198066 0x1d40e942c993ce 0x18b416486090232) (w 0x200424589430672 0x1bbc14b845b08be 0x1f2c1b981c50bda 0x7c437b86ed0b5a)) (q (w 0xc3400f41d38362 0x1bcc2ad855f006a 0x29e43794297889a 0xa5c12d860900ea) (w 0x90c1f686ef0706 0x16a437686f703a6 0x6c60d881f10066 0x8c40e9c1df0bf9)))) (q (q (q (w 0x9ec16982d502ae 0x7ac01981b10566 0x162426d849282af 0x6c616982d70b36) (w 0x74a118c21b0eed 0xacc16982d51496 0x21e0f58157010e 0xcc37285bb0dd1)) (q (w 0x74e26388e882af 0x8220b2c1650ebd 0x96e10885ad0b52 0x24d214bc2110f41) (w 0x86c1698247105a 0x15741468ace8593 0xc3607680a4859b 0xcc132893d0f45))) (q (q (w 0x152c595823a84cb 0x77c2fb43158066 0xb2418a82d3048e 0xb4c3ec8904862b) (w 0xd14125855f0066 0x92e16483150062 0xb520e9c1d310b9 0x3ec50d424b8496)) (q (w 0x55c3e5801f11ee 0x15942b1818b119e 0x8ec06780d30ab6 0x88c01982b30472) (w 0x8ea164c24b0492 0x1e5c30b43158ab6 0x86c10f85550022 0xc762d685a90422))))))) (q (q (q (q (q (w 0x88c2d38b370cd5 0x21c067818b055a 0x92c159823901a6 0x21fc087433d8066) (w 0x20042a683e90852 0xec41d585ad120e 0x119c350410f876e 0x94c3d8801f085a)) (q (w 0x43c05180330aca 0x32c00980370446 0xc7454c8935067a 0xaf406980cf0316) (w 0x8ec11c80d7010e 0x92416480330566 0x1a244cf40a38496 0xc7454c89350146))) (q (q (w 0x8e406780d30316 0x21c01982c90566 0x1c02051c24b0492 0xc52065c6f50b7a) (w 0x92401988410566 0xdc59b80ca819f 0xab411185a70566 0x21c12580a3019e)) (q (w 0x33e59c80348147 0xa32069c5a71671 0xe9403340d78422 0x43e23a801e80cf) (w 0xb8c17288f30e09 0x19ba11dc5ed0473 0x87c30681190f2e 0x23fc01880a10422)))) (q (q (q (w 0x16a45c583730476 0x116c11c80870b5a 0x20fc257883f08be 0x106434e86ee8143) (w 0x17b4018894315d6 0x206411c85a7038a 0x12441d883ab006e 0xc44a181188477)) (q (w 0x8ec5ce81c50bda 0xdcc24883ab076e 0x28440c8239010e 0xaec2ab85a28143) (w 0xdc281889505fe 0x236c44a423b9032 0x12940c34249806e 0x133c18884250a5a))) (q (q (w 0x23ec124823b112a 0x61e5d980370066 0x16a40c388b310b9 0xdc42180870b5a) (w 0x92605085450066 0x112a125c2bb13cd 0x21740e6824900da 0x16a429688fb098e)) (q (w 0x151401980371086 0x2862124c21b0142 0x16f439242538b52 0x15342cf42c98e1e) (w 0x21745168253006a 0xdc26384d10a3e 0xf0424c43158066 0xc76201801f0eca))))) (w 0x32c55c80350aca 0x59405182b30b32 0x105401980371086 0x19ec4fb0142)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,14362828952),(13,174244844618937361498595620412405403869213),(15,14362787926),(16,507950),(17,8892357580805304238225),(22,14362001441),(24,1753275),(25,183),(26,1982578),(27,2040049),(30,576527830096666686),(32,1982587),(33,1013431425213735065),(35,8597178146578054185105),(36,313095504809186275352175777794765800718471),(37,70376932360254),(39,10048938883754731715258243558865563937642545037318),(44,586846450401634976841080094856),(51,1085491219147538608),(57,3357663239872641736721),(66,1085496716705276043),(67,128651517878315),(68,1085491219214647472),(72,8006404891980710797337),(76,100615985512595),(77,75264044999737504878420162),(78,8892357587951122882713),(79,15101198493),(80,8892384609544524382255),(81,128654873993263),(82,123709487775768),(83,67707778701016043375304728),(84,7584211006),(85,534855084482648927517646463110),(89,125356943499435),(94,136128400686889749762659555718424179056646),(95,15839207605),(96,74962255901851660701016143),(97,282270278373146871828672757766),(101,1117015865373499450),(103,8928773603819270889514),(105,4759777917963520630826),(106,5608328160749201588246),(107,797193762584780842),(108,925807),(111,815238954265763984),(115,499769),(117,851243555451494426),(119,8855085735304879267855),(130,211686776753012750),(133,1053956125546889354),(135,7896026175310087708686),(137,132506923327594),(139,15101264029),(140,64685132245697981517594768),(141,1062978719843991756),(153,516155),(156,8929305120942868316304),(157,837756402578743323),(158,102815747006621),(171,136355549028406),(174,121510397894811),(175,128655478448306),(176,121508115734677),(178,128657893892202),(179,8412728729037709107342),(181,73148904475801514401341634),(183,1058448728715944075),(185,465519862299957406928664150155),(190,279240771163602966),(191,279240771163602958),(192,279240771163570190),(193,279240221072211982),(195,596757829619405437638681419905),(200,968387730009702535),(211,80273610948643),(213,14905446625006609326090),(216,75264118786715999209455784),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(225,13087703208),(226,1085492869623111874),(227,10671538191),(228,74962034905761082764812440),(229,73451135930701871549268137),(231,10847144907794660253702),(232,1026944423118971025),(233,5030614531285420602560801766039599),(236,495452590436720681),(237,132506520920271),(238,126456924618863),(241,8892389114799929802932),(249,131954013053072),(251,8892389103253648261258),(252,15704875146),(253,128655344099466),(255,549472143847866394),(258,1117025763595813021),(270,1085494517682217105),(275,3948067134974747598862),(277,977328953398583327),(278,62266542547499606532677654),(279,1892466),(280,16175169705),(281,576523981604741182),(282,16443211957),(283,131957100494959),(284,132506252238926),(285,596758736055497706184063123585),(286,1089971177462849682),(287,4169428079254035374094),(289,1121521666642010306),(290,4243188036150737166358),(292,596757829213504982380184191023),(293,16174719121),(297,4759777943805064175654),(298,98531217830747915955060808),(299,132501755330590),(301,797208055699030054),(302,1121521666641903761),(303,75264524628598619060584605),(306,102266997989535),(307,1080990362997047358),(308,8486511167094544711713),(309,569514683138055919800978898958),(311,123708548259985),(312,133604958503069),(314,4868332966697140429667099573149718),(315,1085491217335386190),(316,8855401009271242760281),(317,12550815914),(320,1053929179525505054),(326,463901001410535466),(330,122406174417886809864421391),(331,797208055699030030),(332,132506923434160),(333,549471593488007194),(334,1094504467595583690),(337,2039995),(338,131956428775514),(339,7896134292492436832400),(341,8412557569709195903132),(346,12214329398),(347,1761394),(351,6936809037162194616460),(352,1080987069696835665),(353,1117015862554927120),(354,409860003831472142),(356,136354475827329),(357,6862837339606965542934),(358,75262273855512178753658922),(373,1540145),(385,4169428079254035619857),(387,1080987068086100022),(389,62266542601589535667847226),(390,8302003190655757836311),(391,995409880751382726),(393,9150670557277851328681),(394,328070920020966423671762581911071976325167),(397,8892019777293851410572),(398,337600654368647353023274572311267857850393),(399,117269494288334069109948482),(400,1117024661600927888),(403,851247403742085146),(404,129207046324394),(406,7932816110357723619352),(409,14765465781),(414,4888647568787807843755327448793135),(416,2028466291749516073564784185065478),(418,134156526633148),(419,62871669594184056575180936),(421,121509860958346),(422,8855274888140710928435),(431,1121528813466951794),(432,576514084792041504),(433,1008892088638881825),(435,1026924630164873355),(436,71335294376443485124878506),(437,495439944778072134),(438,495439944778072078),(439,495439944778039310),(440,495439394686681102),(441,132506252337346),(442,8264852999535111446559),(444,8412710712440176369806),(446,1013423729169129617),(451,12550750362),(452,6493956555211755569288),(455,1117024658647949328),(456,1080966172666748955),(457,73148682898672905106964619),(459,510079054068609174386283765802),(462,8412670175645416308881),(465,15839232181),(470,1013426478417846350),(474,544983388365709337),(477,132506252443793),(479,594278926414552331282430550159),(481,4243165518152532975645),(485,6198795138680744058911),(486,12470512453668838203410),(487,1117027414004367540),(488,133055135768722),(489,1026942225639629000),(491,564567458592812495182448738452),(494,959382729375531144),(497,36876480659243698424832029),(502,1121521666642018498),(504,48384350765126),(505,48384350765078),(506,48384350666774),(507,47834259308566),(508,2039922),(513,74962403921718345767469234),(514,15705071739),(515,72846340947973834647601346),(517,7895909108658951888924),(518,529893348768790964247219265566),(519,1026942224498704541),(522,123155503915032),(523,6862891391048831197206),(524,927843788423544859),(528,131957100691567),(530,16309256373),(531,8412728728488221622417),(533,16711549081),(534,963870386419859479),(537,1026942225639678146),(538,119309226336310),(539,1491007),(543,38689205305893832251138073),(545,132503769120937),(546,133606502006965),(548,4722911471757045719072),(551,846760302561058840),(552,1089904099132366874),(560,3948067134974747607087),(563,463901001544753174),(564,436896998114123801),(565,549501283456376894),(566,3579078210303484485654),(567,134155519623325),(568,4243165518152532975647),(569,1008893188151312417),(570,463918595744325646),(571,576527829693849647),(572,6973418749048488607773),(574,132506990485703),(575,16712081577),(576,576514084792107088),(577,16174530623),(578,576514084792107040),(579,4868238862096144954431697330757649),(580,576514084523606048),(582,8855279415932480438384),(587,1080980472493310064),(589,8892389114799862816962),(590,194621209395299),(591,8929066404872709161106),(592,5030641767175432444328564204421298),(593,1859799),(595,72543961905606788258480316),(597,12416393270),(599,16175112400),(603,9150125555743046950934),(605,680106771759169623),(606,463924642386993199),(608,10603716663),(613,62871669684262096637894792),(614,133605428207773),(618,73148683083344133221793945),(619,8892393607402762928297),(620,9150634525732053311656),(622,1117020816129196200),(625,1085496718114914480),(626,4243215040154167599151),(628,36876296263881447094837295),(629,616566986015765833424005963970),(632,1058470170803470504),(634,12349415561),(642,7896026206101245640838),(656,132506252288153),(658,123709890822172),(663,702611022107893777),(665,12080971866),(670,113810125013137),(674,1085490669324083278),(675,1053955574717079606),(676,436879402505281550),(680,125356876226717),(681,8855256894083166822423),(682,1085466478122352670),(684,1026940026280878283),(698,8892357587952868163778),(699,4722911482202070376473),(701,123157785567328),(702,13960241230),(704,4243188036150669549590),(709,16242262139),(710,75263934260707022521090102),(712,15705350267),(725,118211392823431),(728,247715023680618510),(729,8006404891980710993951),(731,1026944424595701905),(732,414381198463688733),(736,14351864145614343323654),(737,8671005660219421368459),(738,14942159955973048975366),(739,3187015),(740,4058499894839557218321),(742,3800470679781707800623),(743,8412728729037172129949),(744,87421510426771),(746,1085496717980967118),(747,123709555286161),(748,711649014735487006),(749,1499259),(750,1035908187906162790),(752,130307161186400),(753,1080944184179867760),(754,15839469781),(755,100067639099446),(756,12507189738243388162054),(757,702641815480746012),(758,1085492869623120066),(759,63),(761,576519582283063358),(762,129757473317052),(763,1117024661064188033),(764,1053922586415644778),(766,12550832296),(767,711654513233231905),(787,684627416971264024),(793,13893132430),(803,16175079631),(804,9150638961153368858711),(818,130307833077937),(824,9039931540541470687389),(833,873801694353547418),(834,16242229475),(836,8892344068353730928655),(838,102266662355002),(839,391843406298734618),(840,414381198463688735),(842,927821796849270862),(843,62266542718690826251780128),(844,130304208887976),(847,103365435662481),(850,126458938499183),(852,123708951339206),(853,833229159894835255),(854,4243165518152532975642),(855,995414277253963912),(857,1523758),(859,1085496717980844236),(860,15705006258),(861,544997684231585830),(862,2914833287466285522969),(863,12281913441),(864,12550643865),(865,68917073748281861346967709),(866,103366643605651),(867,355810211166109718),(868,9150670557827942711496),(875,126457662529583),(888,8265105217604838694970),(904,1062978718636040331),(911,2287607951916737445905),(915,1116946039942357079),(917,1026924080610386073),(925,7600896253739697168406),(926,463901001343385614),(927,70730425516595134570651674),(928,549505682576826430),(929,118208171483271),(932,73148424815411904225353922),(933,8855364983772758269967),(946,1117015867252736089),(952,8892389114798788903100),(966,8892357587952868188354),(967,131956832059503),(968,60480119693379),(969,517946396499173398),(970,16108011631),(971,33247747651866065744683025),(972,125356741959815),(973,70376932360251),(974,1058459725644046478),(975,8264979067335235330075),(978,1035930175721955355),(979,16712024187),(980,15839617219),(981,1058470171071824010),(982,123709823770769),(983,128654337368218),(984,11812544665),(985,1080949679992873053),(986,128655343706179),(987,1117024659453255708),(988,113810125037703),(989,15704998011),(990,837769589873172507),(991,1085491220020134095),(992,517963990832963654),(993,851247403742150698),(994,5755649880419771490318),(995,7637848342013284106256),(996,8965991420966902775942),(997,1117024661466521658),(998,222109000089699),(999,11342651537),(1000,12617949337),(1001,12147990681),(1002,132506923630800),(1003,132506923581642),(1005,70728027219216661935603818),(1006,132506252411087),(1007,118208171548814),(1008,118208171557017),(1009,391843406298734606),(1010,963850593868234838),(1011,16174743721),(1012,1062978719844016334),(1013,7969961800084342595720),(1014,134156593750204),(1015,80273610948698),(1016,1008886590141939808),(1017,837749804301860922),(1019,1026944424595808450),(1020,1040449725382910154),(1021,1761403),(1022,1026944423991722137),(1023,127008626122806),(1024,1026944424931295426),(1025,463901001410535438),(1027,1117024662808698958),(1028,118209916428351),(1030,833200019615301654),(1032,131955220668463),(1033,123709555024025),(1035,8264956583426120613921),(1036,1876188),(1037,1035913683047768091),(1038,819735405792378934),(1039,644071375254183978),(1040,9150593984536427307062),(1041,113810125070475),(1042,113812004135051),(1043,1013409981984784438),(1044,14315123807345938333762),(1045,837771247597330490),(1046,1876156),(1047,508960090112655377),(1048,1080977170870689822),(1049,102815008759955),(1050,12550815898),(1051,842260551895662682),(1052,4722803380417313579025),(1053,8302030243598126940214),(1054,4501523518525920698394),(1056,136355549806721),(1057,1117015865105063990),(1058,123157383282784),(1059,121508719665298),(1060,1035945575462789254),(1061,68917073707744516361486534),(1062,8855473096552094556231),(1063,1085497266461343889),(1064,579418204780378410877723262990),(1065,56629010030631),(1066,12483543103),(1067,1753174),(1068,6715263404610951700495),(1069,436899197137412125),(1070,1117019166458519654),(1071,4169459582458443063313),(1072,9150670557827942449320),(1073,927840489016516655),(1074,2039931),(1075,16108044399),(1076,1085491218274975889),(1077,128657893744736),(1078,1080987070167130256),(1079,12483256440),(1080,517946946456313882),(1081,102265051635847),(1082,8412728725738234290321),(1083,118761685803158),(1084,1035927975893524519),(1085,517946396499173414),(1086,968387732895285383),(1087,8412728726839155589314),(1089,1026922981702828155),(1091,136352059785368),(1092,1080949679992332315),(1093,136355549028442),(1095,102816753819802),(1096,34760417622455389121798166),(1097,33249407921889691792883726),(1098,1117015864971165825),(1100,132506923573449),(1102,460561451427201758267407843357),(1103,9187505493132019597506),(1104,6789163014883785252999),(1106,8053899350),(1108,16710811702),(1109,7651115062),(1110,114363102060679),(1111,4464503913093844484121),(1112,8892357580805304344770),(1114,409860003831472150),(1115,113810125013127),(1116,15503638614),(1117,9150670551227517247617),(1119,129207784038539),(1120,3837386685927263756335),(1121,132506923581610),(1122,12483649695),(1123,1013431425616298014),(1124,265742617940377622),(1125,87421711663243),(1126,544965794837291033),(1128,131954013249680),(1130,3579078225698190778397),(1131,481935743771074586),(1132,103366241157273),(1133,15839494325),(1134,1013431425616527418),(1135,69520835398016121264390166),(1136,2914864804417272758289),(1137,8633778867209890963487),(1138,1085497268072218825),(1139,8412728725739174199490),(1141,118210050646163),(1143,968361341193633816),(1144,510086307623423279368828608538),(1145,1085491219147604166),(1146,136354475286618),(1147,1117024664419311718),(1148,1482928),(1150,2028404386284037923462673126735878),(1151,8412728729038313152706),(1152,8892339553209232326689),(1153,8486322008206566809616),(1154,1116996073896181912),(1155,8892357587952331268290),(1156,87421510361227),(1157,6309142291667310993422),(1158,6862837357200896417807),(1159,15101264077),(1160,1117016417008984216),(1161,2914864812663677116442),(1162,72543149884003947343372326),(1163,15101296841),(1165,16107667600),(1166,136351522726040),(1167,963870381855465495),(1169,927828394320977935),(1171,15235186856),(1172,6789199049178161004692),(1173,66498447057536491931697290),(1174,819734300642762767),(1175,131953878589552),(1176,3210012709596625584153),(1177,123709823754385),(1178,125356406628520),(1179,16711639221),(1180,508963939410526278),(1181,132506990739625),(1183,4243161012903638130713),(1184,4501442453732627988506),(1185,8412728726838417309849),(1186,16174743697),(1187,3800385095994014294027),(1188,265729972281516054),(1189,1089973375009251358),(1190,3210012724441643270163),(1192,111611101716619),(1193,936862535235395729),(1194,1053956675907190982),(1195,8486479672687237652682),(1196,594273482669042598636180127761),(1197,8412728721890346549405),(1198,8892389116999087227068),(1199,1085496717980852429),(1200,544988887064903712),(1201,98967322066972),(1203,12349415569),(1204,1507485),(1205,977344347165614102),(1206,134702792351920),(1208,102264246067216),(1209,113810125045905),(1211,3357586662186302021646),(1212,8855148803294063091727),(1213,8412728728487886078105),(1214,544997684231815238),(1215,16107626607),(1217,1008893188419747873),(1218,102815746990234),(1219,70376462598203),(1220,414381199000559645),(1221,64985629549024475609833505),(1222,8523404686030570987578),(1225,576523981403512894),(1226,1532057),(1228,16174776489),(1229,62871669684262096637902986),(1232,8671005660219488985293),(1233,67705712670180088998838368),(1234,16376496189),(1236,1049399193229869094),(1237,8855148803289835233310),(1238,702593979610554382),(1239,12482764855),(1241,126454441304094),(1242,133606502310101),(1246,355810211233259542),(1247,499761),(1249,15101239504),(1250,102816283861146),(1252,67707778714526292569571424),(1254,873796744135131270),(1258,2028466291749552967052931537059858),(1259,9150548933144977547322),(1260,12617908281),(1261,1058460275534569670),(1262,4501275802401184669725),(1264,118208171458695),(1267,16174776465),(1268,1080981022584717456),(1269,131954013175952),(1270,1908905),(1271,4464630033127280664598),(1272,463919145969926223),(1275,16174522513),(1277,132506923532469),(1279,1117025764334338260),(1280,8855450582408893153424),(1282,66498742345067553988214924),(1283,100065759191064),(1285,1058470170803519626),(1287,72846451646456524242059458),(1288,8855274904080005603375),(1290,132506923434129),(1291,995412625906122888),(1294,8892389114799325806786),(1295,128655343706227),(1299,963870386017198219),(1300,3357699267022003896351),(1301,132506990731433),(1302,8486511180284925698087),(1303,68917073748281311054282909),(1305,517963990832963606),(1308,102815008792726),(1309,9187505493131415617730),(1310,15772459214),(1311,12214329375),(1312,1035951073422860384),(1313,109407313256470),(1314,133055739748507),(1315,98967322083358),(1316,1117025764334076084),(1319,131953476305008),(1320,8264857502583775559738),(1323,1008908581582118970),(1324,132506923630768),(1325,98967322034200),(1327,118208171581587),(1328,1013422628717961364),(1331,36876296268389995665547306),(1334,12349472925),(1336,8412728724089973784721),(1338,116004383023126),(1342,132506923581626),(1344,136901614092318),(1345,127004197142558),(1346,16711647385),(1348,1085467577835462710),(1349,819754100107386934),(1350,68917073743778261719703746),(1351,68917073707745065244696744),(1352,102265185591326),(1353,87421443252359),(1354,4058747614811778531342),(1355,4722803382617142657056),(1357,100615985537171),(1358,515045623493308057539496787994),(1359,128654941421674),(1362,963853886832238615),(1363,8855148809893817745441),(1365,113261778632782),(1366,8486430115490425069607),(1367,549472143847800858),(1368,128658296397871),(1369,47153494062834282639663137),(1371,481917598943272974),(1372,4243237584543737667631),(1373,702645114417979425),(1374,8117486230120816607376),(1380,463919145969901590),(1382,3357586677029708939278),(1383,126455918166118),(1384,15235260584),(1385,1085495067438088337),(1386,36573806464468972835561497),(1389,355810761995763743),(1392,74055598840513034964295874),(1393,8634112112688173015079),(1394,1085495068377850032),(1395,128656685785135),(1397,9150688561780017922200),(1401,106665178554525),(1403,132506386407601),(1404,87421711753363),(1405,1053944577990287390),(1406,87421711687819),(1407,1085497267669303441),(1409,123709555335313),(1411,8412728726287990104209),(1412,8412728714190879137937),(1416,6862837367096501084191),(1417,1053944579600900150),(1418,16711590045),(1422,72846340947968886174138544),(1424,9187564041576979857602),(1426,120958897037493),(1427,1482905),(1428,131953543487632),(1430,3984978655114472939567),(1431,8855364976073895190575),(1432,1089994267609227360),(1434,6862873421734660751393),(1436,4501523500931586908202),(1437,132506722099345),(1438,9187505493131415535773),(1442,3579078210303417303057),(1445,102264782938136),(1447,102266796204086),(1448,711654513232846881),(1449,132506923622569),(1452,128658297176175),(1454,98967321968656),(1455,6641584557044945133601),(1456,9150666047630171045977),(1459,7600761203479598972961),(1460,8855139800492855271457),(1465,103915124400218),(1466,9003074080642455732428),(1467,70729023113682817101586454),(1468,1090003616747274426),(1471,4501487472134567878682),(1472,711652313672663073),(1473,113262180917326),(1474,9150593984536695742522),(1477,8412728721890614984857),(1479,126456320450662),(1482,1053965470590263392),(1483,86871888060443),(1484,3948017612972643278877),(1485,3947959048583220944913),(1486,15705317533),(1490,837749804301860987),(1491,8412526029666853675145),(1494,3578947599317153792017),(1495,576527830096527407),(1497,13960339651),(1501,544988887400505424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c2a68ab90069 0x217419e815f0b46 0x14a427d87b10146 0xb2417f85bd062a) (w 0xe841cd8819006e 0x2842a281650492 0x28cc3a643158436 0xd400f876501e6)) (q (w 0x16f418a85630ad2 0x1ec420a80331086 0xc5605080370436 0xcf625a84b71149) (w 0xcf21abc7c305a1 0x15a4452876501e6 0x210c25a8563006a 0x1ec420a80370066))) (q (q (w 0x1aac1ab433d8436 0xd5e10d85a70452 0xd42b2854d0639 0x1054019884306ae) (w 0x1ae4065431d806e 0xc5419e885d063a 0x9241cd83a105fe 0x28c043821b0f62)) (q (w 0xdc05082c90a8a 0x61c42e42499032 0x8ec01a83a11572 0x225446d842509f6) (w 0x151401b82c902ca 0x22520c3c2490142 0x8ee01b82d304fa 0x210c20a8765127d)))) (q (q (q (w 0x225218ac033003e 0xdc11d831d8576 0x57c0c380ca8477 0x2840518249063a) (w 0x96c1684187806e 0x21740e684e504da 0x210c18e80870ad2 0x92601980370142)) (q (w 0xdc124831511e9 0x1282124c0a10476 0x3cc44a854f14ea 0x158c2b2801f0eca) (w 0xb2401988430146 0x28411d8415006e 0x9240af80ca8477 0xc74051823b006a))) (q (q (w 0x2cea11dc0370142 0x15940184249898e 0x79c1ed8b1c84b7 0x16742cb82d10942) (w 0x86c0df80370066 0xf941ed84a083cf 0x158c0f3852b1162 0xdc16480330aca)) (q (w 0x74a0f3c21b037e 0xcc421893b1456 0x24fc47a41d3806e 0x21742b4801f0eca) (w 0xa0c0658ab9082a 0x13ec2ce82d102be 0xcc421816503a6 0x79c01a821b006e))))) (q (q (q (q (w 0x2842a281870476 0x169c27340a18146 0xd0c47a41878b52 0x5940508087030e) (w 0xdc11884fb02cb 0x59601b816483a7 0x79e2d485a714cd 0x1d416a821f0585)) (q (w 0x8ec04382968477 0xdc05081d3063a 0x16844b68894852f 0x13ec14b8037063a) (w 0x291a0b2c1d302ca 0x24c0ac8797031a 0x2d740088007001a 0xc416a8211043e))) (q (q (w 0x1694222845f0aca 0x74e41685ad0b52 0x2a7c5ae8b9b0d19 0x4142b188de852f) (w 0xa9c49185ff085a 0xb9c1e0815d1716 0x117c2b2801f0806 0x96c14b854f084a)) (q (w 0xcc108821f0cca 0x140c41680370146 0x2841b2816503a6 0x1bb2082c2d5010e) (w 0x193c0fc827b1732 0x28c00787190e16 0x16a41cb415d8142 0x2841b280870b5a)))) (q (q (q (w 0x11340ae81c483a7 0x27c3e884910232 0xa5c332836503a6 0x12c410880a302be) (w 0x2840b282d5043e 0x16841d183ce82bf 0x57c0b280370bea 0x10a408c4105820a)) (q (w 0xeec24785750f1a 0x169c40c89dd148e 0x258c34681c306ca 0x11345cc853282bf) (w 0x2a7c346896302be 0xab415982bd0576 0x5940508087020a 0x200448384d6820b))) (q (q (w 0x113422b859d02ba 0x41410d81bf02ca 0x1e3408c415d857a 0x86c0df83bb0f62) (w 0x1bec0f386f282bf 0x26b20e9c0a1010e 0x19520f3c67b11c6 0xd0c14086110f8a)) (q (w 0x12441db81e7030e 0x61c3448490830f 0xd94043815f03a6 0xacc08281650142) (w 0x5742cf84fb057a 0x1c2c59686ec82bf 0x167c27d815f0e32 0x57e0ae82b30142)))))) (q (q (q (q (q (w 0xa9c1c1868904d5 0x14ac57f87b1003e 0x4c4ff81590aca 0xcc00482f1001e) (w 0x61e515821b006e 0x16640c381bf0ae9 0x41415982bd02be 0x2840b2815d06ca)) (q (w 0x74c2f285ec83a7 0xd940af8599030e 0x4140df81650142 0x2860ae82bd0566) (w 0x28605089990209 0x41637e85bf0de9 0x57632f85bf0cad 0x57e52785bf1089))) (q (q (w 0x179c54f8227159d 0x4fc44541658d1a 0x169c3e58aaf030f 0x8d42fb41d3810e) (w 0x7e6336824283cf 0x7e4038860b0485 0x2ce408241f99246 0x9ae05088d0844f)) (q (w 0x864169827f0599 0xb54043821104d6 0xc1c12e891a84d7 0xcc13586df0da6) (w 0x2e6c36a426b8142 0x97430382170486 0xc1c37186e50d9e 0x28401986df0da6)))) (q (q (q (w 0x462140c26b0566 0xa5e2478431083a 0xcd408c82870b11 0x166c400855f0916) (w 0xfb415e82b3052e 0x7e455b41198486 0x46433d89ab0cd6 0x46613582b30142)) (q (w 0x85c146855d0ecd 0x284043876f0c2e 0x21c06941f98502 0x156c01a8281055a) (w 0x28442e4421784d6 0x28404385a90c12 0x85e10b826b0566 0x85c08c80d30dd9))) (q (q (w 0xa0415982ad010e 0x9ac0fc855b006a 0x169c2ad8035044e 0xacc15680a1010e) (w 0x33a069c28104d6 0x21c2d381050ab6 0x9ac15982ad0142 0x147412940cf8502)) (q (w 0x1c5408cc1cd051a 0x284043871d0e32 0x1dbc08c876683f3 0x21c0fc825d0ed6) (w 0x33c06982810142 0x17da067c3f90aba 0x74a069c1c1037e 0x21045ce87b704b6))))) (q (q (q (q (w 0xa3208cc0a1019e 0x23dc08c82ad05d6 0x2840ab80870ac6 0xa6a08cc035019e) (w 0x21c2d387b7030e 0x28c35c87cb0452 0x28406781570232 0x33c42081bd040a)) (q (w 0x21e08c85310142 0x17da051c1e70689 0x21c05181198576 0x282c043c0a1019e) (w 0xa8c172800f05d2 0x123c2ce84a68143 0x90c3f48501113e 0x2842ad868507da))) (q (q (w 0xf8a051c0870aba 0x14942fe868d055a 0x1b7c40c882d0e9e 0x28c0e082f7037e) (w 0xcc2d3855b006a 0x1a6400687aa8147 0x243c0d8811b04fe 0x1574342847f0fba)) (q (w 0x13aa067c35f0a62 0x33e59080cf0afe 0x33c25783a51479 0x28605080870146) (w 0x2392051c5bb0c7d 0x17d44008685120e 0x29f427e89fb088a 0x2942dd80310c7e)))) (q (q (q (w 0x704050862f0c86 0x126a067c2bb010e 0x70427e89fb0f52 0x2034169411b810e) (w 0x239c00f80f30b5a 0xcc22d8457151e 0x55c06782bb0382 0x33e47c811b0142)) (q (w 0x245c2d1887f15d5 0x284067848f1266 0x46c59482bb0382 0x16ec38e40cf91f2) (w 0x28408d80cf0e4a 0x16ec089871c819f 0x21a2089c4e10e4a 0x242c27941b1843e))) (q (q (w 0x7e62b4803083a7 0x117c1e389890f6d 0xd400f888b089a 0x79c2b185690b46) (w 0x7e43e581190066 0x33c0ab81cd11ee 0x2412067c0a10236 0xcc05080cf0232)) (q (w 0x249c2fe8a7c8237 0x33c08d81e7810e 0x28e0518642819f 0x2d4c16a82190641) (w 0x46e0508087019e 0x1f2c2b1818708a1 0x1edc156815703f2 0x2d4c050811b057a))))))) (q (q (q (q (q (q (w 0x83208dc087019e 0x86447e838f00de 0xb5c39187750422 0x16a4130826d04e6) (w 0x55c0e681d50b5a 0x232455781ed03de 0x46c47b81cd0b4e 0x1f2c0c382ad02ae)) (q (w 0x1edc01989050566 0x28406781bd123a 0x7c2b2845080df 0x1f2c0c3806f01e6) (w 0xcc48282ad0566 0x6f448e87b702ae 0x2de2037c0a1019e 0xc4c27181cb0566))) (q (q (w 0x28a0abc1bf0436 0x33c08d815700de 0x1be04380a10226 0x10c247841f021d) (w 0x3041c780750066 0x34c0e887fd100e 0x11ec043811300de 0x4644f540a191ee)) (q (w 0x34c0e880a10147 0x286043811300de 0x1bc06981d10145 0xa72051c0870226) (w 0xbfc26a85590a02 0x124448b848f13d2 0x1ff405080a30086 0x44c03780d303a2)))) (q (q (q (w 0x86c3d840a1810e 0x28c59381e68147 0x4c2050c06f0142 0x1140028029108e) (w 0x124c35780ad066e 0x2a142158813091e 0x1bc05082870862 0xa1413f815e8053)) (q (w 0x8a407d88c880df 0x57423c82d28143 0xd411485a712d2 0xc4082806f0ab6) (w 0xa401b83070abe 0xdc01482a50066 0xd5425f87d680df 0xf94164895d05fe))) (q (q (w 0x13f441685a50fda 0x21c4208b53063a 0x32a056c02900de 0x169c29b822903f2) (w 0x1fb42a180331086 0xc7444a8445006a 0x210404384fd16a6 0x74a060c02900de)) (q (w 0x151411d80c1092a 0xf9405684cf15c2 0x169427187ed0422 0x16b45a9831d105a) (w 0x210404384fd0592 0x138a056c02900de 0xcc421882d01ae 0x230c0f580ad10ba))))) (q (q (q (q (w 0x21c014806f1082 0x3041598a7c8183 0xa40378841010e 0x2b444d4893a8183) (w 0x210404384fd0b52 0x1bc421885d039a 0x30424a80330052 0x111445d40cb815a)) (q (w 0x12b434280cb09c6 0x210427e80ad0182 0xa6043802900de 0x28ca037c30d1549) (w 0x14ec01a4087885a 0x16b40148020815b 0x2162025c04b0053 0x30601986d51516))) (q (q (w 0x291a065c0290be5 0x2c07240cf8796 0x28141ae8abd00d2 0xf6014803c81a7) (w 0x9340ba835d1579 0x38c55e40d7849e 0x3964ea836c81c7 0x12a082c0290f35)) (q (w 0x1d45564113858e 0x3bc39a41199206 0x46e014898681df 0x55e0148811130d) (w 0xd20aec5670069 0x1f2401a415f8a82 0x74e298823c830f 0x12220eac53107a1)))) (q (q (q (w 0xa424241e78052 0x8360148578840b 0x120210bc02906c1 0x14c42b742278052) (w 0x8f629886848477 0x15da121c9b50069 0xa7401a424d8052 0x94e0148a96849f)) (q (w 0x264a12dc5311489 0x14c4524426b8052 0xa06014843e84ff 0x252a142c5311661) (w 0x14c43a4428d8a62 0x8ce0148232852f 0x4e214dc4030069 0xa400d41398a62))) (q (q (w 0xa7629883928037 0x102151c0290891 0x14c424f40418a62 0xa9e298858a854b) (w 0xd2161c53109a9 0x109401a41cb8396 0xb3626680348593 0xd2168c02908ed)) (q (w 0xa45d7403584e2 0x99e014826684e3 0x5aa014c0291071 0x28040ea416b8a62) (w 0xbae3c7804a85cf 0xbc621082a70095 0x12a183c0410095 0x1c9c3a6430d8bde)))))) (q (q (q (q (q (w 0x16d42898020862b 0xcd62f78020863b 0x81219ec7431345 0x19ea1a1c6f514ae) (w 0x12a1a2c65d032e 0x96c15b435790ce 0x8cc36c435d87fe 0xd8621a835f856a)) (q (w 0x8120c2c18506f1 0xe340f3436d88a6 0xaf425582d286f3 0x1b6a1c7c64b070b) (w 0x103c400864b0342 0x22e21c9c6d30dbe 0xe5e22683831776 0x11ac36a831112a5))) (q (q (w 0x1ba43a086e1072e 0x2d3c54586e5162a 0xaf42a882d513ce 0x68433486070c96) (w 0xad436f819b034a 0x2d3c02543118726 0x175c21a88ff0062 0x117c325819f0c0e)) (q (w 0x18ac1c983110db6 0xad615a86d30dbe 0xb5c16982bb1515 0x8bc37043118956) (w 0x10c59385e68727 0xc4430381a30db6 0xad21cbc2b50da6 0xad61cb864b070a)))) (q (q (q (w 0x24e4132849502bd 0x2a2c18284c905ae 0xc411782c90dc2 0x21fc1f083d9003e) (w 0x1b5437286e906c2 0x9742db8933084e 0x19a436d87ad0776 0x1b7c32581930342)) (q (w 0xc4431582b50da6 0xb545928a8a84bb 0x97415a82bd12d2 0xaf433885a284bb) (w 0x944095891c84cb 0x123c2d18a610b0a 0x12ac315412b857a 0x69409586da8623))) (q (q (w 0x97430382b50622 0x694188412b92d2 0x25a409582650db6 0x181c15a86d30dbe) (w 0x11d41c9412b84ba 0x12ac16b86b10182 0xd8420f8b27003e 0x209c248848f0706)) (q (w 0x68c31586db12f6 0x181c095864b033e 0x1b4c36f82b504ba 0x4ae28c804a8183) (w 0x97636986df12b5 0xd204ac095156d 0x2c1c1b08a71057a 0x27e04f86df0da6))))) (q (q (q (q (w 0x17bc060892d0301 0x99604f8669085a 0xc3215ac6d315e5 0x99613282b5169e) (w 0x239a15aca8d091d 0xad42e7845d073e 0x1b4c36f8265056b 0x1b4c36f8a2e84cb)) (q (w 0x10d42474311886a 0x10e2132c2650622 0xbe61b082f9056e 0xbe41c1887f021d) (w 0x1b4c36f89170922 0x43e37082650daa 0x27c4036834106e1 0x3a421680f1031e))) (q (q (w 0xc8c00f83051592 0x1a1c36e85cf0d86 0x100431586d30dbe 0x1b8408786d9086a) (w 0x99436a8361045e 0x1d603a86b081e3 0x181c13286d501e2 0x93c42840f1813e)) (q (w 0x1d436c823f0dc2 0xe0c1a9835b0daa 0x974372801f12f6 0x10bc04e841f08ba) (w 0x10d41b080f11286 0x181c36986df022e 0x3c61fc8075813e 0x1b9437083030d61)))) (q (q (q (w 0x97c454855d0b1a 0x3c41b0848f08b2 0x1b7c04f860700ea 0x28bc24740758da6) (w 0x26e59e809b013f 0x24142d285011285 0x117c15e848f173a 0x43e435804a81e3)) (q (w 0x1bcc37a88d50cd5 0x45e12c801f0c9a 0x8fe38086f10685 0x29643f68af714f9) (w 0x9f41418010849f 0x20b412cc01307ae 0x1a406d816d019a 0x118c15e89f708e6))) (q (q (w 0x65c32c425d8016 0x2e2132c75b0cee 0x87c01182ff007e 0x8bc27e88608173) (w 0xbe6238829b0f9e 0x34432980310c9a 0x4c00289cd0202 0x34601b821f0016)) (q (w 0x195406880dd04b1 0x113403580b907ca 0x14aa068c00b0026 0xc4610f850306b2) (w 0xb401882f9022d 0x1d3412c89cd0202 0x65c06e83db07ca 0x11341ba80d10172)))))))) (q (q (q (q (q (q (q (w 0x99410f8013000a 0x2c4c1831100d6 0x97401980c1006e 0x1f3c26e8a5881a3) (w 0x1024519829b1506 0x3a44e68101005a 0xf6c1f282590ce6 0x2d4405c82f501ba)) (q (w 0x1ac06882570cea 0xdc10f82650622 0x4c005825d1306 0xe409a40d1800a) (w 0xa0c00640dd8f32 0xaec5d3425784fa 0x176412b82cf026a 0x3761ef83e701ba))) (q (q (w 0xbfc05c803f0995 0x19d45a880dd0046 0x87c13280d10cda 0xb5a011c9830622) (w 0x65c2f5403f84ae 0xac1c440dd8fe2 0x2401c80b9142e 0xdd401f806b01ba)) (q (w 0x99410f83110046 0x17e2011c0d11306 0x1eec3cc87f305a2 0x87c27182cf0042) (w 0x1fc40ce80148057 0x1e64221800680d7 0x1a40b680e100d6 0x344241815b0056)))) (q (q (q (w 0x8c36082bd08c6 0xac12b82d28057 0x2402015c023057a 0xac034c023057a) (w 0x2e63e985548057 0xfc16787990bb1 0xac15e80690172 0x20b2015c02301a2)) (q (w 0x8e011802b057a 0x1a02015c2710cf9 0xc454887411502 0x30426082d3056e) (w 0x2a0c33c82bd0066 0x1304015403f8cfa 0x8c01f86670082 0x41201fc0330182))) (q (q (w 0x1d8401080698a1a 0x117c01182850dea 0x11c432640b982ee 0x64c06a40d18caa) (w 0x17fc2eb840101a2 0xdd401980c100de 0x3460bb8031005a 0x149440081930c5d)) (q (w 0x5dc1ba844d01a2 0x18e40c9865881a3 0x193c53888e681ab 0x35406880a50326) (w 0x17fc1ba845708b6 0x15a451640d182ee 0x66c169826d04c2 0xaf401080c101da))))) (q (q (q (q (w 0x34422f8033147e 0x376138863e81ab 0x84020802301aa 0x34422f8033147e) (w 0x66c06e40d582ee 0x8406a80310172 0x8c0208033147e 0x8e0bb80d108be)) (q (w 0xcc50382330c69 0xcc503863f0152 0x18f404a8bba8173 0x17ec01082510fda) (w 0xdc10f8a5b0c86 0x281c10881df0172 0xaf44b482d50c5a 0x18e431b85510066))) (q (q (w 0x69430d40958c4a 0x1fb4183831d10d6 0x24144f38251135e 0xc415e803712d2) (w 0xb404a80330182 0x2e6226802308be 0x1bd2068c2750ea9 0x2a406840d5966a)) (q (w 0xcc06080f30b6a 0x17bc18340a9805a 0x25405c80a901a3 0x1134011845f005a) (w 0x8413885e2812b 0x10457e874313ce 0x25a44048a5f057a 0x200c53e87788153)))) (q (q (q (w 0x1b4010832105a2 0x1fc205cc2110082 0x3764f0818f1316 0x128c2af85690171) (w 0x154406a80dd057a 0x297c15e82d508be 0x30405489691012 0x185a05cc0950066)) (q (w 0x3563ad8639034a 0x232c02a82bf02e5 0x2a406a80b90296 0x25422f8a5f12d2) (w 0x117c011803f057a 0x15608689c8807f 0x2564088a0f15cd 0x2c451380570311))) (q (q (w 0x25411940a9868e 0xc421b808b0d66 0xce419d887f0152 0xfc40085b714e2) (w 0x2c622d84570066 0x4fc11489a503fd 0x12c432c85fd0d1a 0xfc0e081bf0966)) (q (w 0x2e602080330182 0xb401883c311b9 0x15a435240d5889a 0xbb432780d501a2) (w 0x2c601f80b90162 0x1acc0458095060d 0x21fc0548031086e 0x16dc53883390676)))))) (q (q (q (q (q (w 0x2c43a7870b1002 0x116c22b8033007e 0x19540cf8634812b 0xf0c30440a98c22) (w 0x2c60cf802d0062 0x182405cc1330e81 0x187430c86210272 0x2c40e285690abe)) (q (w 0x11340cf86170c16 0xfc05480410066 0x4e405c864c8163 0x157c32f865b0cc6) (w 0x10401981c50ad2 0x2c401f864f0cb2 0x9cc2ae86628173 0x4cc02586a50f26))) (q (q (w 0xb401880f30c9a 0xcc06080b10172 0x2c601f80950082 0xc41e389890c59) (w 0x2c40528623005a 0xfc22680950152 0xb4018889c812b 0x17fc32283b311ce)) (q (w 0x231c33686770ce6 0x8c226845b012a 0x2d4433a4095807e 0x2da413883628153) (w 0x4ac1b140b18496 0x193429e813316ce 0x2e60d088eb021a 0x86405781e505ad)))) (q (q (q (w 0x193409980b116be 0x20c0c6815500ae 0x6843a180b90bd6 0xb4205893e815f) (w 0x6840208655015e 0x25405480330182 0x1d32057c023007e 0xb401886f50786)) (q (w 0x2bc058c657089a 0x1eaa05cc03f012a 0x231439f8569047a 0x14f40c588eb026e) (w 0x1d343a180550fe2 0x13dc2f0804a81ab 0x4cc1b182d10ebe 0x6340308a5101bb))) (q (q (w 0x10406a808312a2 0x113405780b90e86 0x8c01f80950152 0x281c227804a8047) (w 0xf0c31a40af8066 0x29c01680310c5a 0x25422680230c46 0x67c32b4023807e)) (q (w 0x8c55d86130c6e 0x2112011c03f012a 0x24a201fc28304fa 0xb5c15d884502c2) (w 0x41c0c5803f05a6 0x258a01fc0230162 0xc2a04acb5d0346 0x3c219818510e2))))) (q (q (q (q (w 0x58409680ff1566 0x89a058c401026e 0x3fc559808d0582 0x1004058818b031a) (w 0x22840f0821b0d5e 0xacc15d8095037e 0x113416982d7055a 0xfc01980c10046)) (q (w 0x68c30440b19306 0x9f404a40b98c9a 0xfc058828301ab 0x1c2a01fc0231306) (w 0x2c601180430466 0x2c9c05881050d19 0xb1c011803f0082 0x9da058c0330182))) (q (q (w 0x1c74021412b8436 0x143428c812b0442 0x8c01f8b270162 0xf8c346403f8d66) (w 0x1ec4156853312c6 0x304593803f05aa 0x265401180410066 0x1ebc152403f8046)) (q (w 0x125a058c15502de 0x124c39783b7007a 0x11c4016841f1606 0x7043a785fd0d1a) (w 0x115c226804303a2 0xcc51f804108b6 0x8ca01ec02304de 0xedc1d6871d0a16)))) (q (q (q (w 0x2372021c70b08ae 0x107c016803108e2 0xf438580430926 0x9bc4638033147e) (w 0xf601f8023089a 0xfe32a81970e99 0x1bf2021c3c704a9 0x142c372412b8a16)) (q (w 0x1bf442d865e8273 0xee01d812c82b7 0x820b0c5070095 0x32c3a7416d8a32) (w 0x1dba065c76b0bde 0x32c39781db02c2 0x32e02085ef0ed6 0xcfc2dc85fd0ded))) (q (q (w 0x704065816189e2 0xbdc29281bf095a 0x32e3a78819089a 0xbdc29284ad02c1) (w 0x6fc3a78819089a 0x88c0af41618382 0x262409f83c103fe 0x5842c880310dee)) (q (w 0x11343a780cb056e 0x168440c8525055a 0x12c425982f7095a 0x12c42598b748197) (w 0xbec17e88190196 0x57e0a388708197 0x1e4a0b0c8110041 0x1772073c87101ce))))))) (q (q (q (q (q (q (w 0x5be28b8ab10692 0x5ce3aa85090ea1 0x6164d58acd1421 0x18443aa887910bd) (w 0x6fe03585d88313 0x706339819b0c69 0x76e30c8bad0eb9 0x88e2ee826b0bf1)) (q (w 0x32c113c7d30019 0xac439582a88497 0x17bc17842518196 0x95c3f342558ad2) (w 0x16c128825502ca 0x128c1c0806d117e 0x8401982b70fa6 0x59606585690bde))) (q (q (w 0x1d4437c8b450c31 0x1bd212ac6790eba 0x73413182291622 0x76e0ed82cb0182) (w 0x19e433488910cd5 0x1a437c41db83b6 0x1b3a034c0410ef6 0x30436d86d908da)) (q (w 0xff40b2425d8cd2 0xcc001811d022a 0x76c3e7824a82cb 0xad40748985056e) (w 0x840328063001e 0x15a40b285ef022a 0x32c0198003023a 0xc1fd811c80c7)))) (q (q (q (w 0x4a427a40658066 0x5960198003022a 0xb4c125c0cb06cd 0xc08a812902ca) (w 0x95c09a41658066 0xcc001811502ca 0x1d209ac0cb00ca 0x15a403481db1006)) (q (w 0xcc10581eb0552 0x204449182b701d2 0x3434f84370042 0x18c08e82cf0422) (w 0x45409a80e1024e 0x1a606580330006 0x200c0e681851229 0x123c12e856904aa))) (q (q (w 0x3a401980211246 0x18c08e82b110aa 0x5a4019800300ca 0x92c4b3813500d2) (w 0x45409a812700d2 0xada032c0330006 0x1940a88855060e 0x5840198003023a)) (q (w 0x18c032815110aa 0x196065887480c7 0x45403180a3044d 0xe06580330006) (w 0x82a031ca2b124d 0x17bc36b82090232 0x38606582fe80d3 0x1fda08ac0cb0ff9))))) (q (q (q (q (w 0x32c42541198196 0x49e065887e823b 0x4209ac0cb1285 0x32c00640118196) (w 0x1e0658006801b 0x1e320a8c0cb1439 0x32c2ba41658196 0x616065840e82d3)) (q (w 0x22c20edc0cb1269 0x32c1e9420b8196 0x92e0658a8e844f 0xa5a12ac0cb1611) (w 0x32c47f42578196 0x99606586c284bb 0xaaa135c0cb0b9d 0x32c3b8426f8196))) (q (q (w 0x9de06585b684eb 0x1542142c0cb0bd9 0x32c04e42978196 0xa6e06588e6813b) (w 0xe720e8c0cb03a1 0x32c16142a98196 0xafe06587988557 0x220a160c0cb080d)) (q (w 0x32c0f142c38196 0x59e065816683c7 0x2ca163c0cb12f5 0x32c59040b38196) (w 0x71606581c48597 0x28ea0b5c0cb02d5 0x32c12f42d78196 0xbc60658b8a84bf)))) (q (q (q (w 0xad217bc0cb160d 0x32c04f42b58196 0x26e065809a813f 0x962078c0cb01e1) (w 0x2e5408740cb8196 0x2dfa087c6f50266 0xf32099c2ad026e 0xfdc1ea80c50bd2)) (q (w 0x13403e83051592 0x49203ec18102fa 0x2f61a88123017a 0x13a2062c0e506dd) (w 0xb8416e86b3063a 0x7e437584e10f6a 0x10240b5870c81cb 0xb7c16d83f105b2))) (q (q (w 0x15a4383855d0e46 0x3960728717045e 0xb8416d84bd0d69 0x44a072c0e50e26) (w 0x104072871b0a1a 0x48e1fc81138d6a 0x1c6c17082db12f9 0x8bc38940e581ca)) (q (w 0x44c091872301ca 0x44e2ca804a81cb 0x48e16f82db07e1 0x5ae072815d0da1) (w 0x48c20485610e45 0x1c1a091c0e50da2 0x39436881230ada 0x71438341238e1a)))))) (q (q (q (q (q (w 0x25f42b9871b07e2 0xb6416d85350f22 0x5ac09182df05c2 0x1c0c16c837284b3) (w 0x1c4c284871b0a2a 0x1c8c38982590246 0x158407286d10ad6 0x5ac02080e50da2)) (q (w 0x48e045805881cb 0x1042b48a410209 0x24cc093416b856e 0xb662ea89fa84b3) (w 0x78a0fac1f51185 0x79409841e385b2 0x4c606d841f0fd6 0x8120f2c5170619))) (q (q (w 0x17bc1ab42d996c2 0x5b62f7816c85b7 0xbaa16ec4210619 0x9f452742df8bde) (w 0x9cc3c9427d8506 0xbae117879485c3 0x56a17cc42f04d5 0x10ec4f842fb878e)) (q (w 0x1dec3c7884d06d6 0xaac11742fd8e6a 0xbf40e380c5046e 0x100420f83830e8e) (w 0x45439a848f0922 0x11343d984550ec2 0x1db435380bb0026 0x52432f80ff0eaa)))) (q (q (q (w 0x20f43aa40bb8ba2 0x3142b48746818b 0x24bc09b878f045e 0x2ec2e88005091a) (w 0x14246892f0096 0x12a062c5ef0ba2 0x454062404b925e 0x14f430e41c78026)) (q (w 0xaae3b0865f0346 0x24bc133c5ef04cd 0x17442b48005091a 0xfe416c42fd8e8e) (w 0xbf41f582fb0ec2 0x123407f87550556 0x2ec2e88149000a 0x2ee06281c70ec2))) (q (q (w 0x18fc54d84690dc9 0xbac3a383c70176 0x25ac04f40c58eaa 0x2642a987550026) (w 0x26617580bb0292 0x15c4488845f1255 0x71c2ae8788838f 0x2643c7818b018e)) (q (w 0x3143b081490016 0x58204cc0bb0e8e 0x17bc0a4809912e6 0x1b9409f80e68133) (w 0x31400b86fc818b 0x26432f80330aa6 0x1d5405d82eb0e8e 0x5c2b48794802f))))) (q (q (q (q (w 0x5c0898754802f 0x17bc56a40998bde 0x1bf40a988348177 0xc1c0c340c58132) (w 0x2c0098005018a 0x17bc04c86fd002e 0x53c0c389c4802f 0x12c0058013000a)) (q (w 0xbe4163404b8bde 0x12e175804a8133 0x95204cc099013d 0x8ac33e40c58026) (w 0xf1c01986e5002e 0x1d1c063c7550096 0x2cc4c240e7883e 0x2ce0a782b1138a))) (q (q (w 0x1d54025844d0d59 0x19f405983910dfa 0x2ce073848f002e 0x11417983370535) (w 0x1d1c08087eb0262 0x1406280e70166 0xe644ac40058026 0x66409382650922)) (q (w 0x27c4ac40458bde 0x1b940378013008a 0x18fc30e81990066 0x17bc00b867d000a) (w 0x117c048848e808b 0x12c3aa80450e8e 0x5c33e80050c7e 0x4c06382f6800b)))) (q (q (q (w 0x1943a34045800a 0x160098005008a 0x19f4002888902f9 0x1d1a022c5ef002e) (w 0x12e200841f1466 0x8433e874b0b61 0x65430e804b1606 0x197c3aa8045154e)) (q (w 0x5c33e80051112 0x4c0e840458bde 0x5c33e804500de 0x12c039861c8097) (w 0x1432f87550e6a 0x12e2f780170cfa 0x654010897912ed 0x1d542f7867d0c3a))) (q (q (w 0x2c0c00b80050cbe 0x1bc3a3841f0096 0x5c33e804501f6 0x862f7817c800b) (w 0x83a022c5ef0411 0x17bc0c0404b8bde 0x2462f7817e80e7 0x98204fc5ef0305)) (q (w 0x17bc13140b38bde 0x31e2f78930818b 0x1712073c5ef08d5 0x394000411381ca) (w 0x4c607288288003 0x238209fc0e50b81 0x17bc457414f8bde 0x17bc072804e82c3))))))))) (q (q (q (q (q (q (q (q (w 0x5f60728294809f 0x30a0bfc0e511f9 0x17bc14040c381ca 0x60e2f787408303) (w 0x8ca0c3c5ef082d 0x17bc38f41c78bde 0x6e072801a8413 0x2532107c5ef11e1)) (q (w 0x17bc429422b8bde 0x9562f782708467 0xc7a130c5ef1225 0x17bc111426381ca) (w 0xae2f7802a8447 0x1f2132c5ef1125 0x2f203ec0e50bde 0x165400d40bd81ca))) (q (q (w 0x3960198a888037 0x4ea138c17706e9 0x2c001413b82ee 0x2e13880a88007) (w 0xb2a054c0330a09 0x65c00d425f84be 0x8b6145822c8037 0x2ac4138c2a70619)) (q (w 0x186c16886088503 0x82619a8a1f0412 0xa563358afb0209 0x4c2153c8650619) (w 0x14641864131827e 0x13fc38881f6827f 0x20c418641f78736 0xb2e573830c8557)))) (q (q (q (w 0x1a3c16cc56910ad 0x640a280bc85ef 0x842a4820503ce 0x104c076819b024a) (w 0x18640d2863a8033 0xdc43680d2817b 0xaf401980d70512 0x148c11040d383be)) (q (w 0x8c1fc891d017e 0x25a416a81df01a6 0x8e23d8abb057a 0x285205fc22f0dad) (w 0x19bc33e80d38752 0xc7408f84730cf6 0x35e19a850d0a32 0x7c13c8a33045d))) (q (q (w 0x178c07481110eaa 0x1cd400b88230a7a 0x143428c811f13ee 0x2d200bc033066a) (w 0x22c4b983a902c6 0x1e54398821f13ce 0xcd428b8519002e 0x2143ce899a802f)) (q (w 0x197404583a9043e 0x47c00b8b6716d2 0x143428c831d0342 0x11ec0cd80d7066a) (w 0x262c2c0801e810b 0x6940c7861101d2 0x47c55d88230066 0x37c5a98b5c803f))))) (q (q (q (q (w 0x8bc00f808f002a 0x183430e80bd1046 0x35c0428abb0c36 0xc7428c850d0a2e) (w 0x47c0d2819b066a 0x2d4c008401588f6 0x189c31f863b01be 0x145c2868823002a)) (q (w 0x178c1288a7c803f 0x208c57c81b70a1a 0x53453e4085866a 0x2be42f181b7010a) (w 0xcd42868823003e 0x18f457c85f8803f 0xc744118015003e 0x22dc01188ac803f))) (q (q (w 0x18c200fc01f0f72 0x28c555402382da 0x146440880858fa6 0x5400f8023066a) (w 0x1f4c05180ce803f 0x19f2011c47b08e6 0x8c06c861d033a 0x28c06a401f803e)) (q (w 0x25205ac01f1576 0x28c05a82d30576 0x187204ac01f1576 0x197a05ac09501b2) (w 0x25405a81a301b2 0x282c0fd401f803e 0x2560d982e5036e 0x1a5205ac2390e39)))) (q (q (q (w 0x7e404a40bd827e 0x141c28880b4812b 0x35607d89ee819f 0xc3206bc4050619) (w 0x145c06840d98bb6 0x2542ee80df866a 0xcd428b80d6823f 0x35e04a85dd0366)) (q (w 0x1fbc07b83c907ed 0x69c03c807f0226 0x1f9418285cd0f9a 0x207406b84e1056e) (w 0x177419a811f02ba 0x57440e873d012a 0x2542ee8335023e 0x207c319407983d6))) (q (q (w 0x47c0ae881d03d6 0x1c1419a80950bba 0x41203cc1b300f2 0x2a5203fc7f3174a) (w 0xd3437240958a2a 0x1ca4285875481af 0x47e11488cc81ef 0x1441e284110261)) (q (w 0x216c1028217069e 0x14622980910d22 0xab4158815f0c59 0x49600a830c8123) (w 0x25a4098c3331239 0x51606882b6827f 0x1d0c03f4015802a 0x21ec09080c482bb)))))) (q (q (q (q (q (w 0x24405741218452 0x2d4431282b70082 0x18d401980c108e6 0x2aea048c47b002a) (w 0x342053c47b014e 0x54053832d003e 0x18da00ac2b70122 0x297c19e4091814a)) (q (w 0x28b409082b6814b 0x53437a83350ad2 0x5404880330182 0x174194810e814f) (w 0x62c02a818d00be 0x1744c28015014e 0x29c0c5818d00aa 0x24243f8405d802a))) (q (q (w 0x1d0c14588eb14a2 0x1bd42bd80dc80bf 0x1844a8805f002a 0x67c3098083031a) (w 0x54048805d0cae 0x15429e816a80c3 0x184c02f86f500c2 0x24402e8657033e)) (q (w 0x97412c4055802a 0x564009805d84ee 0xb941be80bc80bf 0x17c52f8065174a) (w 0x57202fc74300aa 0x22c34a8519021a 0x17c0c5818d021a 0x1e41c3405f8e86)))) (q (q (q (w 0x9ea030c74311d6 0x29e3a188eb00f2 0xb4c10c824703b5 0x184053829f05aa) (w 0x3c02e405f80be 0x1b5a02fc05500be 0x276c14d40618ad2 0x197432d83a5062e)) (q (w 0x29e32786510cbe 0x143405a82b500c1 0x1aa414d40618a32 0x183430e87c7074a) (w 0x2d403080a7033e 0x1464286831d0a2e 0x1fe426c406187d6 0x107416082270436))) (q (q (w 0x1f740b280890836 0x7bc0bf4089874a 0x29e0ff8aaf03da 0x5404880610289) (w 0x15f202ac05f00aa 0x17e1b28089074a 0x1863dd82370619 0x182a02ac0550669)) (q (w 0x1d72044c66d0332 0x28b405940af8ad2 0x37651680c4817b 0x2f2057c517015d) (w 0x2bc01980d1045e 0x19d40768a6d04da 0x5404880330182 0x2d2057c33500aa))))) (q (q (q (q (w 0xadc06885190a1a 0x2be19a80af00ca 0x2d615b850d01a1 0x1d8205ec0650e3a) (w 0x2bc10f80bd016a 0x24ca057c335002a 0x19b420d8127118e 0x123c2eb88c6817b)) (q (w 0x2d419a40bd817a 0x43620d85d6816b 0x2b92090c259091d 0x87c1db829b008e) (w 0x193c09080b5154e 0x2bc00580bd0326 0x2e02a80150122 0x2c239845f0bfd))) (q (q (w 0x95c164404780aa 0x124420e803301e2 0x11cc0448047091e 0x24402a800b0bfe) (w 0x8cc2ee400b802a 0x3a408480030166 0x1abc173826d07fe 0x15a419583370fd6)) (q (w 0xad404e826b056e 0x5620f848f0926 0x543e988130385 0xf42474015883e) (w 0x3040058015083e 0xb7a00ac2b70066 0x124c1db85691606 0x5420f82b70082)))) (q (q (q (w 0x1f3c00540158016 0x1f3c06f8ace807b 0x2c2b482b70fa6 0x291c0cb8844808f) (w 0x54023803d12c6 0x205c01ec00b164e 0x19b2023c00b002a 0x24007801300d6)) (q (w 0xafc01d800680ab 0xc0df403b8212 0xf44c1800b0202 0x7841674003802a) (w 0x6fc0088283025a 0x5d402b803b0006 0xf44c1800b02e2 0x260c15e8047002a))) (q (q (w 0x752035c015007a 0xcc41ff82b70196 0x61417982f50846 0xf402a89830016) (w 0x226001806b002a 0x8e4c180231089 0x22409784230309 0x1544c1800b0006)) (q (w 0xec0358015007a 0x8a001c00b008e 0x340df40238436 0x7c186400d800e) (w 0x8c3d8800c8077 0x260c005800301b6 0x7cc0238015007a 0x5401e8983057a))))))) (q (q (q (q (q (q (w 0x26fc43840038016 0x9ec2ee87f31006 0xcc03c81d30ad2 0xa0c494400d866a) (w 0x4606480110f62 0x16c03687b90019 0x363f081370fbe 0xafc00389691141)) (q (w 0x41c008800d0126 0x3043f087df00b6 0x2c0018b270066 0x4403f4007856e) (w 0x22c4ca833510c6 0x41c59380070e86 0xc3f087df00b6 0xf740ea40038016))) (q (q (w 0x2e0b68694800f 0x3aa002c0050bc5 0x1e409e400d826e 0x2bf451c811111d6) (w 0x23bc00b81448023 0x2c03f401595fa 0x297c57e80150a7a 0x2e00880a50e86)) (q (w 0x463dd80030061 0x560c580ff0fb5 0x540a581490bf1 0x1f3c54f40159526) (w 0x1f4c54f40178572 0x49200bc0170d3e 0xec00b863d0022 0x4416d40178022)))) (q (q (q (w 0x6340c780570636 0x68c30d83450106 0x5c32e81a10c7a 0x14f416583348047) (w 0x2a4c01185f901fe 0x186c0d0863d0022 0x5c32e83450346 0x14f409481228023)) (q (w 0x87c4a283a9109e 0x5e19a886715ce 0x1d4c2298011042d 0xc344ca87ba8047) (w 0x2a7a00ac015002e 0x1e0400bc0a3164e 0x186c00881e7072a 0xde4399403b802a))) (q (q (w 0x11e5588334807b 0x15a42ae86490e89 0x1eec186803b008e 0x22842fc403b8516) (w 0xfe40e980b1153e 0x20cc0198287126e 0xffa02ac71915e6 0x17e40178027000e)) (q (w 0x41c3f082b702aa 0x1e1420487450fbe 0x1e200883300aa 0x62c0a680230cb9) (w 0xe34081803b0df6 0x5430d87b90e66 0x17e4412803c8047 0x1bec00380231066))))) (q (q (q (q (w 0x5430d80110076 0x9c42b48046800f 0x8e0f28334802b 0xc400ac015056d) (w 0x1d1407d801116ee 0x19ec01986e3002a 0x1eea003c753000e 0x290c1bf40158062)) (q (w 0x7600e80c4804f 0x1ca00ac7fb0029 0x1574558402f81da 0xee19a87a7061a) (w 0xc343c9822f1561 0xec3c28273066a 0xcc37180070c7a 0x6414b867a807b))) (q (q (w 0x9cc3b486a30ea6 0xec3c280330dc6 0x1bec32e80070c7a 0xa43994019807a) (w 0x186c0a585f90b56 0x19ec52f800b0316 0x3a407980ed0e8a 0x11ec32e80150032)) (q (w 0x1e1420980330dc6 0x2e003863d0076 0x104c008836d0ea5 0x18f4005803b0f0a) (w 0x11342384007800e 0x563dd830c8017 0x19a43678b97018d 0x1ca00cc03300ea)))) (q (q (q (w 0x914379402980da 0x98a01ec6f50077 0x1f0419280430b8e 0x174a021c20503ce) (w 0x1d32023c1cf0226 0x3ec01e40558f3e 0xb9403c84f8807b 0x143c37140578026)) (q (w 0x1ae073873080b7 0x1fe37285090dc1 0xc32041c1170d9d 0x42f8407f80fe) (w 0x6c36c4001893a 0x1b7434386cf0c96 0x226068822e8037 0x22e07d82b710ad))) (q (q (w 0xc3c4aa40918042 0x296036809e8127 0xbda057c5691709 0x258442b40b1828e) (w 0x2f61688334816b 0x312064c1390da9 0x16c37040cb851e 0x36e20f885680b7)) (q (w 0x247a075c3130395 0x2941bf40ed856e 0xc3207fc30107de 0x11041fb4101971e) (w 0x53a04ac305012a 0x40e30386d50f7a 0x11e0eb81a9008d 0x312084c0071729)))))) (q (q (q (q (q (w 0x8a43c98141008e 0xcc4b4801a808f 0x45e10380c48037 0x50c02341238fc6) (w 0x763f1801d0d1e 0x10b2023c12b0ddd 0xf1c519885b071e 0x5dc01988210db2)) (q (w 0x3543c4412588f6 0x3ec00e40d58eaa 0x49406a850d0452 0x22425a856910ae) (w 0x11ec01e8856803b 0x2bc2b480330d9e 0x76117847b003a 0xe6c1d482bd01c5))) (q (q (w 0x11343258a9d0416 0x10b44a0885b00da 0x1ef451983c7058a 0x1b4c36788210db2) (w 0x215c23d81770066 0x8a407d8122807b 0x16bc00e803d066a 0xea06ac8570112)) (q (w 0xf407d80d5015e 0x11ec04485af10ae 0x761178569003a 0x1b5408f80850c61) (w 0x204437787390066 0x7404483350a32 0xec02886508077 0x1ca439c86930e5a)))) (q (q (q (w 0x3e407a81770832 0x146436a86ef0e76 0x740198089066a 0x2740e4401d845e) (w 0x454315403b874a 0x1b6c2b488570032 0x18d200cc0330da6 0x252432a809905c2)) (q (w 0x1d643a6870b01f6 0x7400c82d91452 0x2640c3403d82ee 0x150c15e846e80a3) (w 0x18b4063824d0276 0x15a442b80fb00a2 0xf437687010dea 0x8bc0bb801d0032))) (q (q (w 0x32405880f68033 0x11c04480190066 0x1d3201ec0190112 0x7401986db0162) (w 0xcc3698284803b 0xf40448033086a 0x1cec19a401d803a 0xb6400e801901f6)) (q (w 0x740b686ee803b 0x662ae80190112 0x18fa00ecb611465 0x1eb4163861d0332) (w 0x1d54238844d003a 0x34428686fd0e3a 0xb401980c101f6 0xa9c19a80190006))))) (q (q (q (q (w 0x3ec08b809e803b 0x143406b8391007b 0x304001802d003a 0x7619a80330032) (w 0x30400185b30059 0x144005848e80a3 0xcc001802d0017 0x18b404c864c810b)) (q (w 0x1bb43048199032a 0x2c600e8156815f 0x1bf437a804101cd 0xcd400e80b10dde) (w 0xb400580f68163 0x2c408d80330006 0x342005c019003a 0x2e00e800b008e))) (q (q (w 0x4618e801110d5 0x9b41018327059d 0x70200ec7930142 0x1542998b7311b2) (w 0x72023c177028e 0x163c001802d01f6 0x4ea00ec0330182 0x87410f801d008e)) (q (w 0x64005811b066a 0x7c02a803c808f 0x3041148003005a 0xcd400c811b0066) (w 0x11c20c801c807b 0xcd428c803d043e 0x64005811b02ee 0x3ec51986f2803b)))) (q (q (q (w 0x263401680330182 0x7600c8003003a 0xdcc39480510509 0xcc08d816d0472) (w 0xf600e800b0032 0x3ec51984010509 0x1bcc37680330182 0xb401e800b003a)) (q (w 0x19a005c0190006 0x6637680af043e 0x8ba00ec5930211 0x1004581400b8016) (w 0x1e003875e807b 0x11e10a821302fd 0x73410889d90165 0x2c133405188c2))) (q (q (w 0x2c601980ec8143 0x12a000c1af0001 0x2e3a025c17b10f2 0xa4c02580c788ce) (w 0x22a025c5950522 0x12c01080a10b1e 0x2c3ca83350066 0xcc0508b4f0142)) (q (w 0x734065873c8097 0xc01680fb02f2 0x32e100804e8193 0x3ec00580c70669) (w 0xcc0608003005a 0x31e05082910096 0x16bc019800b0311 0x3560508595066a)))))))) (q (q (q (q (q (q (w 0x9a06bc00b0ea1 0xc5415e80350552 0x2045c18633007e 0x3ec06a809f00da) (w 0xcc0608003005a 0x165419a80c710ca 0x9e02580a10b1e 0x1e9201ac0bd000d)) (q (w 0x12e19a803f8a2e 0xd4013823d14f9 0x92425c409f8016 0x1e9420c88790c22) (w 0x1cc03d80710002 0x138400581770066 0x50c0a0803f137a 0x22c0058335028e))) (q (q (w 0x840138035013e 0x46a01fc09f0116 0x28619a86e10a2e 0x2f6019803f0f79) (w 0x2c01f80a1056d 0x12ac00d40a18066 0x2f40508021085a 0x6e0bb8033007e)) (q (w 0xfe005804b0619 0x6c01980910db5 0x29a00dc09f017a 0x9b40ec82cf055a) (w 0x87c11580b30002 0x248c398872d155a 0xe4424404b8066 0x2cec1bf80b7065e)))) (q (q (q (w 0x9a430c821f0752 0x32c05340398006 0x12e40be84a90372 0x40d6822503b2) (w 0x73411580c50166 0x1ec03b804b0072 0x5dc2d8806d0102 0x304001802d01f6)) (q (w 0x29401c404b8066 0xfc02586d70a2e 0x27c01a84e1066a 0x9c0058177033a) (w 0x304001802d01f6 0x14201ac0330036 0xcd40f880c9064e 0xc01680fb000e))) (q (q (w 0xe63ae80330182 0x12a01fc03500a9 0x3742d8822900e2 0x138401f83350a2e) (w 0x3ec01a875d0072 0x6c001802d0182 0x6e013800b0066 0xcc5c78467169d)) (q (w 0xa4405883350016 0x2c201ac5950b1e 0x2e0a01cc5950b1e 0xe4010403f8d8e) (w 0x6a01ac01b006a 0x119c06b40398af6 0x3ec00d85950522 0xd40608003005a))))) (q (q (q (q (w 0xfa025c3350066 0x304001802d01f6 0x6c19a8033006a 0x34c4b8404b8096) (w 0xe401a819d0096 0x6e013801b003a 0x1c0200ec2410185 0x7405940278306)) (q (w 0x1340e6807b018a 0x7f408981aa803b 0x5ec39e880300a6 0xcd413080f501f2) (w 0x2c01186f8806b 0x1f4c41540398036 0x60415e862d05a6 0x1bcc15b88570106))) (q (q (w 0x1bd401981770082 0x1ca00dc01b0072 0xb0a00ec021003a 0xe615e869f0fa6) (w 0x1bb400d811500dd 0x9a025c0330d9e 0x6c02581870136 0x9e00586f90dda)) (q (w 0x1be434584e10069 0xd601986cf0016 0x1bbc01a89bd0669 0x9cc1064027804e) (w 0xadc08a862d13ae 0x1c0426480330d9e 0x9c02086f910ca 0x6c376800b0dfa)))) (q (q (q (w 0x28440e8862c804f 0xcd40e68adb0d7a 0x1be436780270dde 0x6c00580330dda) (w 0x2c3ca8105004f 0x19403e8856806b 0x1e9420c870b0d36 0x8445a822d0276)) (q (w 0x12e00d800b02ee 0xcc22f82cd01e1 0x2c43858187009b 0xd42c788650b2a) (w 0x6a013c01b004e 0x78a01ac0270c8e 0x9c01a800b047a 0x24007805680a3))) (q (q (w 0x22c00e833480a7 0x12a00ec00b0df2 0x14401a801d0116 0x215c0d8820e803b) (w 0x1ef40288027056e 0xcc00e80350036 0x9e1748052803b 0xdcc00d401d803a)) (q (w 0x2bc01e8a32806b 0xf6001802d0de6 0xf4186808502e5 0xb407d801b0016) (w 0xcc00e80c10006 0xcd201ec00b05be 0xd4186804b8dae 0x1c0201ac00b007a)))))) (q (q (q (q (q (w 0xb5c0e6862d02c2 0xe9c19a89a105e2 0xb400d86f9015e 0xcc00e80030182) (w 0x264297403d8016 0x1460bb8b810c22 0x1a4407f80c90ea1 0x113419f83f507e6)) (q (w 0x2c0c3d689570802 0xc01680fb074e 0x29a029c0330182 0x90402381d9009e) (w 0x8ac05980c50002 0x186430a86011206 0x1dc03d807112f2 0x14c02881470b62))) (q (q (w 0x3ec2708177066a 0xc01980c1005a 0x7401a803d0f2a 0x2e0201ac00b0036) (w 0x87c226833f0d22 0x64248895705e2 0xe940fb87dd00ce 0x6c0058177006a)) (q (w 0xb7a00cc01d0006 0x1bca01ac0190016 0x1e9420c80950192 0x6c419a89230b62) (w 0x6c0bb8019006a 0xc01680fb0016 0x9c019801d0182 0x2d2c08a803e8033)))) (q (q (q (w 0x4ec19a81cd02c2 0x2e3c020886f009a 0xb407d801b0016 0xcc00e80c10006) (w 0x2e9200ec01910ca 0x74004800f0026 0x1eec16e40198032 0x1bc07d80da803b)) (q (w 0x84104808a806b 0x6400a403d8032 0xfe00c800b0842 0xea023c45f0775) (w 0x243201dc25f056a 0x5dc34b8073045a 0x1e9404a8418809f 0xc016817702f2))) (q (q (w 0x14e491833480a3 0x13c5c080510b62 0x27403780470076 0x64005817700ea) (w 0xee01f801b0066 0x11e01f81b10035 0x24c0b3837712ad 0xe9402f87dd0922)) (q (w 0x8401a8284809f 0x6c01f803b0276 0x13c01980470206 0x2c00c801b007e) (w 0x16c40d88052808f 0xc01680c101f6 0x2c0bb804f008e 0xfc00d80330032))))) (q (q (w 0xa2005c03b0276 0xe9c581837b006a 0xa60a3870a8033 0xb9417180190079) (w 0x1bb401480330da6 0x18ca00cc01b0016 0xb407d85b100da 0xcc36980190006)) (w 0x6600586ed0052 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4206335084793312657414),(1,1761313),(2,72543850833281343355224119),(3,15705309290),(5,13020643359),(6,851265549442179127),(8,128657893744673),(10,15704997998),(11,132506855874666),(12,13893058591),(13,15033909279),(14,131957100691642),(15,79172287078433),(16,17594266632214),(17,999527),(19,1925315),(20,107206343385115),(21,1080950780175179806),(22,14362001441),(23,247715573772001294),(24,1753275),(25,183),(26,1013429216861216791),(27,2040049),(28,837755852622536827),(32,1007731),(33,2332729674414680884921992781348896),(34,495422350444281894),(36,313095504809186275352175777794765800718471),(37,15436726383),(38,1117016415666413682),(44,586846450401634976841080094856),(45,1053968768856612918),(46,123709488119953),(48,131957100495034),(49,1085497268072374452),(52,69520835506133846121111594),(53,8486430082507425497185),(60,94018043199622),(63,1080990366620926006),(67,529893348768790960947879149655),(68,1892462),(81,16174620825),(84,963857741633405062),(85,534855084482648927517646463110),(86,16443531378),(90,963836847220981792),(92,6862891436133170233377),(93,4464575984431777832985),(95,113257348980783),(96,12214255649),(98,30239925518358),(103,123708145262699),(104,942190),(108,1499246),(111,942183),(112,116561924391106),(114,132503232192566),(117,74962293205220157346357362),(119,8855364976076176875535),(128,126456320344166),(133,1053956125546889354),(134,123709488177297),(135,128657894359136),(138,123708951249049),(140,123709555335362),(142,8301989710653403234502),(144,1013430876867412113),(152,1117013666283364504),(153,6973567384881843363887),(154,1013429226861772953),(159,136354207080600),(168,1085496717376848066),(173,72542412068296291466829906),(176,544983387358937113),(180,1085491220020101314),(183,69520872494198690998509615),(200,968387730009702535),(217,873792345753075846),(218,873796743799586950),(221,873791246241448070),(226,132506252402882),(227,7718420571),(232,123708078497937),(233,819754100241612915),(238,126456924618863),(241,132506923581646),(242,8188125231),(250,1085496717980688523),(252,1892539),(258,53332488683552),(261,1085484072456282306),(273,8634112134683976319091),(275,121510599155912),(277,391845606865551379),(279,1892466),(280,16175169705),(281,6912663591),(282,16443211957),(285,1117019165787865203),(286,15436898419),(287,74961665921324616019034144),(289,129757473316978),(293,8301989711202286444712),(295,1099010816002031802),(297,436899747497443360),(298,8188207151),(301,121510196109427),(306,4058765613814977445902),(307,16108011642),(311,842272097640366236),(312,15704416366),(314,1085496716839944380),(317,12550815914),(318,131953811726448),(319,1117022462577901683),(320,128658296430639),(322,132506252411074),(326,837756400364838942),(330,1053944577990180894),(332,132506923434160),(334,71031291804385585078034547),(337,544988887400505376),(338,6899902032168378056819),(339,2039918),(341,1080977170870779934),(347,1761394),(352,8892375600152152965314),(353,102266662355067),(356,14765432946),(360,67077390426159),(367,131956832059514),(373,16107061359),(385,4169428079254035619857),(390,999534),(398,909419),(400,1117024661600927888),(409,14765465781),(410,46),(421,121509860958346),(430,8154433776309922652310),(431,100063276548150),(432,119309226369078),(436,71335294376443485124878506),(441,132506252337346),(474,544983388365709337),(479,594278926414552331282430550159),(508,2039922),(514,15705071739),(518,529893348768790964247219265566),(570,463918595744325646),(574,132506990485703),(575,16712081577),(579,4868238862096144954431697330757649),(605,680106771759169623),(656,132506252288153),(670,113810125013137),(675,1053955574717079606),(701,123157785567328),(737,8671005660219421368459),(742,3800470679781707800623),(750,1035908187906162790),(753,1080944184179867760),(764,1053922586415644778),(793,13893132430),(833,873801694353547418),(838,102266662355002),(839,391843406298734618),(850,126458938499183),(859,1085496717980844236),(861,544997684231585830),(863,12281913441),(866,103366643605651),(867,355810211166109718),(868,9150670557827942711496),(929,118208171483271),(946,1117015867252736089),(967,131956832059503),(970,16108011631),(981,1058470171071824010),(988,113810125037703),(989,15704998011),(991,1085491220020134095),(999,11342651537),(1002,132506923630800),(1003,132506923581642),(1006,132506252411087),(1007,118208171548814),(1008,118208171557017),(1014,134156593750204),(1017,837749804301860922),(1023,127008626122806),(1025,463901001410535438),(1032,131955220668463),(1037,1035913683047768091),(1040,9150593984536427307062),(1041,113810125070475),(1047,508960090112655377),(1051,842260551895662682),(1053,8302030243598126940214),(1062,8855473096552094556231),(1063,1085497266461343889),(1067,1753174),(1072,9150670557827942449320),(1079,12483256440),(1081,102265051635847),(1083,118761685803158),(1084,1035927975893524519),(1085,517946396499173414),(1086,968387732895285383),(1091,136352059785368),(1095,102816753819802),(1100,132506923573449),(1109,7651115062),(1110,114363102060679),(1120,3837386685927263756335),(1121,132506923581610),(1131,481935743771074586),(1141,118210050646163),(1145,1085491219147604166),(1159,15101264077),(1171,15235186856),(1175,131953878589552),(1187,3800385095994014294027),(1199,1085496717980852429),(1200,544988887064903712),(1204,1507485),(1208,102264246067216),(1209,113810125045905),(1215,16107626607),(1241,126454441304094),(1249,15101239504),(1269,131954013175952),(1270,1908905),(1275,16174522513),(1277,132506923532469),(1285,1058470170803519626),(1315,98967322083358),(1342,132506923581626),(1345,127004197142558),(1352,102265185591326),(1368,128658296397871),(1380,463919145969901590),(1383,126455918166118),(1384,15235260584),(1385,1085495067438088337),(1393,8634112112688173015079),(1395,128656685785135),(1404,87421711753363),(1417,1053944579600900150),(1427,1482905),(1430,3984978655114472939567),(1431,8855364976073895190575),(1445,102264782938136),(1447,102266796204086),(1449,132506923622569),(1452,128658297176175),(1456,9150666047630171045977),(1471,4501487472134567878682),(1473,113262180917326),(1479,126456320450662),(1490,837749804301860987),(1497,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3a401a887710ad 0x1bb401480210d1e 0xd636383348043 0x3ec01a80190e09) (w 0xa40108003005a 0x6c00586ed0da6 0x340c5400b8066 0x31413680e905a6)) (q (w 0xb52006c22910f6 0x1b4108818d0266 0x660f88265008a 0x5640b080391695) (w 0x25cc2e180cd0466 0xadc42b886f0a7a 0x1043dd822f171e 0x25c200dc00b1522))) (q (q (w 0x215c204801b105e 0x21bc2bd8041056e 0x93c4f68ad08043 0xa653e80ad0fda) (w 0x1043dd8021125e 0xd618e80068043 0xaf4199827d110d 0x94c0ad844d12d2)) (q (w 0x1d845b08755078e 0x157442b83350a1a 0xc3417587950ad2 0xe8413a40398042) (w 0x12fc03187d50576 0xa427e8a7d047a 0x8418680350072 0xcc5a7807e8043)))) (q (q (q (w 0x1b743ff8042806b 0x8bc25a80330db6 0x1b641b2856910ae 0x208201cc0350066) (w 0x15a442b80430aba 0xcc36d86dd06ca 0x37c370403b896a 0x39414c403d8066)) (q (w 0x2584226838313f6 0x22ac1fc86e90546 0xcc01c86db007a 0xf602d830c8073) (w 0x840198b4f0072 0xe401d86d88073 0xe411780210066 0x1bcc43c800c8043))) (q (q (w 0x206a01cc1c70066 0x12c068403b839a 0x1fb2021c021007f 0x29f45688927046a) (w 0x204419a404596a6 0x114010804781a2 0xc7413840438086 0x10e021804b800e)) (q (w 0x2d2027ca910619 0x2e0c497838b056e 0x21bc0108043061a 0x146186857b061a) (w 0x2b43f6823115a1 0x8402884fd03c6 0x2fc19a40518086 0x146021802100a2))))) (q (q (q (q (w 0x14e028802100c1 0x10340518b27148d 0xcc33786810cf2 0x6202ac0370016) (w 0x16e19a8057839a 0x28c593868d159e 0x8bc15b805480bf 0x6401d8b7e80c3)) (q (w 0xcd4443823f055a 0x81422682c9027e 0x18402f82b70eca 0x2d6401b80070f76) (w 0x144029810f045e 0xc3200cc0430042 0x8402885471626 0x18ca00cc0330032))) (q (q (w 0xbbc1768bb3077e 0xee18283b48043 0x10e4b4845f0261 0xadc028c79501a1) (w 0x3c1728a0a80a7 0x584437406185d2 0xc340e680639696 0x45419a810110ae)) (q (w 0xcd2030c05300c2 0x24bc5c189710606 0x18442b81d1061a 0x1e43d5406580a6) (w 0xba4004800f0026 0x19c032810080cf 0x21ba037c01900c2 0xc345c18b4b0076)))) (q (q (q (w 0x1bc080803b90ae 0x1e5400c805300c2 0xb44571800c80a7 0x206c46b877880df) (w 0x14c00e40738ea2 0xe601c8334803b 0x2cbc00081ef00d1 0x1aec46084b90612)) (q (w 0x1e3c0e6822b0992 0x25c07e802480a7 0x173423a88030002 0x2134077861d128e) (w 0x60e6822b0e6a 0x14c39c83030c41 0xcac1de40018002 0x123c487849306ba))) (q (q (w 0x96083841f0fc2 0xadc3a1825b0155 0x107c3f08121021a 0x121c3044025804a) (w 0x21cc05440538dde 0xeac3644069831a 0x13f4142889902a2 0xdcc0e2805480eb)) (q (w 0x18b202ac019003a 0x1bec564805f01e6 0x18f202fcb590dde 0x15c00b87850176) (w 0x5e19a8b5900be 0x1cc121844d02d1 0x1bc596804d09f6 0x1be43a887310ef2)))))) (q (q (q (q (q (w 0x100442b8335002e 0x15414281c506e6 0x7400c80750f76 0x1adc02d8718802f) (w 0x1c540ee8ba511e6 0xb94177866d0dda 0x24171800f0026 0x64005801705d2)) (q (w 0x2600e8037003a 0x15a4200808710ad 0x2a0c01981150232 0xa3433982ab0016) (w 0x12007c00b1506 0x234047833504aa 0x10408a804300d2 0x8ba002c569045e))) (q (q (w 0xb2002c005008e 0x26cc02740138006 0x208c3f940178016 0xc3400d80b915f2) (w 0x7340b0862d0f72 0x4c37a86f90e02 0x5c00c83350f2a 0xaf40dd89ea803b)) (q (w 0x19543dc8af91046 0x18440b081a31696 0x15ec2ca801b039a 0x74133886f171e) (w 0x5c01080190026 0x34000401b866a 0x60e6803300a6 0x2c9c3e782c30619)))) (q (q (q (w 0x18c16f400d8f1e 0x34000401d839a 0x5c00c8013003a 0x1dec5c7806a8003) (w 0x138419a80010eba 0x8ec01440018036 0x400c80030066 0xfe43ca80388003)) (q (w 0x60008037002e 0x1c19a85130029 0x11401540018002 0x4541828d066a) (w 0x4414a40078016 0x1e00c800b000e 0x14f2006c0890001 0x1d845b0801f0976))) (q (q (w 0x4c00188110eaa 0x1c000822f0032 0x11419a800d0a1a 0x6000855d0002) (w 0x6400080110029 0xcc06080188003 0x22403040018002 0x54000802706e6)) (q (w 0x360078000800f 0xc345c780650075 0x2400180070002 0xa9c044800100ea) (w 0x2400380668013 0x3433c4007802a 0x1c005867d0a12 0x400280508013))))) (q (q (q (q (w 0x1e54117855d0012 0x1d40004005800e 0x13fc1b44009800a 0x4d41608227023a) (w 0x270c24887dd0a42 0x114004400b874a 0xdcc0024009800a 0x2b9c19a400d8002)) (q (w 0xdc0038009001a 0x9c38c4005800a 0x1c00280cf0013 0x1e01a80058002) (w 0x436983610509 0x2182006c033000a 0x226412186c90496 0x1c00684fd01d6))) (q (q (w 0xcc00280010da6 0x34589803c801b 0x1a006c033000a 0xd7a003c00d006e) (w 0xcc11783350a1a 0xcc00280070dca 0x3428d883a801b 0x8bc1b0848f0926)) (q (w 0x1401980070002 0x160f286e08003 0xc2003c1e50cf1 0x2006c001056e) (w 0x554000400f855e 0x4e0a980008023 0x200ac2b30001 0x20dc00040178542)))) (q (q (q (w 0x6e34180008033 0x200ec8eb0001 0x1b14000401f911e 0xa613d80008043) (w 0x2015c26f0001 0xa94000402d853a 0xc60188000806b 0x201cc1f90001)) (q (w 0x7a402c400183ea 0x2b4c1d4884f0056 0x1c4398861913ee 0x86c19a806d0102) (w 0xbc31d402b959e 0x145c567802b0146 0xcd40028335061a 0x1619a800700a2))) (q (q (w 0x8c567847f0475 0x104002800300a2 0x3c00f82d28007 0x5bc18640038006) (w 0x11f41ae8021115a 0x544070820b0476 0xd541a583e5006e 0x1f5c00b85a50b42)) (q (w 0xcd446184fd0002 0x1040018267047a 0x601c83350502 0x158400040038ad6) (w 0x1e001803e800b 0x2007c0d90001 0x1efa00bc00f12fe 0x1afc3ae86a502a2))))))) (q (q (q (q (w 0xc11e877f12be 0xcd40078517000a 0xe0038001002e 0x3c001856b1561) (w 0xd2000c001066a 0x74000802d0366 0xe01880330002 0x440da81b30051)) (q (w 0x15a401f40058026 0x64400140078062 0xe0258001000e 0x9fa002c0050001) (w 0x74c00a802909de 0x21f41bf8049037a 0x44418c87430fbe 0x157c002808f0ad2))) (q (q (w 0xc00980070066 0x4411140058002 0x42a007c5690026 0x14007808f0632) (w 0x1c00080030022 0x5400d40038062 0x157c19040058002 0xc400a805d038a)) (q (w 0x71401240078006 0x1c00080030062 0x17e400585e2801f 0x145c289850d0bba) (w 0x1ee400c81b3038e 0x44009800f000e 0xcd40008003000a 0x10140138001801a)))) (w 0x144c00440038002 0xcd4001830d0002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h80 h86 h87 h95 h96 h109 h123 h126 h128 h184
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1087 18),Z2223,Z3898⟩,⟨Z320,Z1436,(R Z2456 u176 176),Z3979⟩,⟨Z542,Z1746,(R u126 Z2787 126),Z4063⟩,⟨(R Z749 u143 143),(R (R Z2010 u111 111) u119 119),(R u123 Z3106 123),Z4158⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1231 u86 86) u87 87),Z2257,Z3916⟩,⟨Z385,Z1481,Z2537,Z4006⟩,⟨Z571,Z1796,Z2898,Z4098⟩,⟨Z790,Z2043,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z790⟩⟩,⟨⟨Z186,(R u18 Z1290 18),Z2294,Z3937⟩,⟨(R u1 Z421 1),(R u63 Z1566 63),Z2623,(R Z4026 u87 87)⟩,⟨Z630,Z1854,(R Z2963 u125 125),Z4117⟩,⟨(R u82 Z914 82),Z2064,Z3317,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u59 59) u155 155),(R u126 Z2374 126),Z3958⟩,⟨Z497,(R u34 (R u1 Z1669 1) 34),Z2700,Z4044⟩,⟨Z704,(R u98 Z1949 98),(R u127 (R u123 Z3051 123) 127),Z4137⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3641,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1151 u151 151),Z2229,Z3902⟩,⟨Z333,Z1444,(R Z2460 u176 176),Z3984⟩,⟨Z547,Z1766,(R u63 Z2811 63),Z4082⟩,⟨(R (R Z772 u80 80) u111 111),Z2018,(R Z3123 u128 128),Z4163⟩⟩,⟨⟨(R u65 Z116 65),Z1248,Z2262,(R Z3922 u87 87)⟩,⟨Z392,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z4010⟩,⟨Z599,(R u34 Z1812 34),(R (R Z2907 u119 119) u128 128),(R Z4104 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2047,(R u63 Z3234 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1319 82),(R Z2300 u173 173),(R Z3943 u87 87)⟩,⟨(R u65 Z437 65),(R u63 Z1572 63),Z2652,(R Z4030 u87 87)⟩,⟨Z645,Z1894,(R Z2991 u62 62),Z4121⟩,⟨Z926,Z2077,Z3328,Z926⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u123 Z1377 123),(R u63 Z2388 63),Z3964⟩,⟨Z512,(R u98 (R u65 Z1695 65) 98),(R Z2726 u181 181),Z4048⟩,⟨Z716,Z1962,(R u127 (R u123 Z3061 123) 127),Z4143⟩,⟨(R u82 Z1012 82),Z2166,Z3706,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2240,(R Z3908 u109 109)⟩,⟨(R Z347 u87 87),Z1466,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3992⟩,⟨Z556,Z1778,(R u63 Z2820 63),Z4090⟩,⟨(R (R Z776 u95 95) u111 111),Z2025,(R u63 Z3138 63),(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z128 65),Z1268,Z2268,Z3928⟩,⟨(R Z401 u80 80),(R u96 Z1529 96),(R u98 (R u82 Z2586 82) 98),(R Z4017 u87 87)⟩,⟨(R Z614 u80 80),(R u98 Z1829 98),Z2912,Z4108⟩,⟨(R u82 (R u65 Z859 65) 82),Z2054,(R u63 Z3240 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1329 82),Z2331,Z3949⟩,⟨(R u65 Z447 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2680,Z4036⟩,⟨Z652,(R u34 Z1916 34),Z3001,(R Z4127 u109 109)⟩,⟨(R Z964 u87 87),(R Z2115 u109 109),Z3496,(R Z964 u87 87)⟩⟩,⟨⟨Z308,Z1403,(R u63 Z2396 63),Z3970⟩,⟨Z521,(R u98 Z1732 98),(R (R Z2747 u119 119) u125 125),Z4054⟩,⟨(R Z720 u80 80),(R Z1984 u167 167),Z3071,Z4147⟩,⟨Z1038,(R (R Z2191 u59 59) u171 171),Z3774,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1225 96),Z2253,Z3912⟩,⟨(R Z374 u136 136),(R Z1471 u157 157),Z2511,Z3996⟩,⟨Z562,Z1790,(R u63 Z2826 63),Z4094⟩,⟨Z782,Z2039,(R u126 Z3221 126),Z782⟩⟩,⟨⟨Z172,Z1282,Z2273,Z3933⟩,⟨(R Z405 u80 80),(R u96 Z1538 96),(R (R Z2616 u59 59) u179 179),(R Z4022 u87 87)⟩,⟨Z621,(R u98 Z1839 98),(R (R Z2938 u59 59) u185 185),Z4112⟩,⟨(R u18 (R Z900 u2 2) 18),Z2058,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1341,Z2368,Z3954⟩,⟨Z455,Z1659,Z2695,(R Z4040 u109 109)⟩,⟨(R Z669 u109 109),(R u98 Z1942 98),Z3015,(R Z4131 u109 109)⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3613,(R u18 Z985 18)⟩⟩,⟨⟨Z316,(R u96 Z1426 96),(R u63 Z2402 63),Z3975⟩,⟨Z529,(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z4059⟩,⟨Z726,(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u188 188),Z4153⟩,⟨(R (R Z1072 u86 86) u87 87),(R u123 Z2204 123),Z3868,(R (R Z1072 u86 86) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1142,Z2224,Z3899⟩,⟨Z328,(R u96 Z1437 96),(R Z2457 u176 176),(R Z3981 u87 87)⟩,⟨Z543,Z1751,(R u126 Z2793 126),Z4079⟩,⟨(R Z750 u143 143),Z2011,Z3111,Z4159⟩⟩,⟨⟨(R u1 Z103 1),Z1235,Z2258,Z3918⟩,⟨Z386,(R Z1494 u95 95),Z2538,Z4007⟩,⟨(R Z588 u140 140),Z1799,Z2901,Z4099⟩,⟨Z792,Z2044,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z792⟩⟩,⟨⟨Z187,(R u18 Z1297 18),Z2295,Z3938⟩,⟨(R u1 Z423 1),(R u63 Z1568 63),(R u123 Z2628 123),(R Z4027 u87 87)⟩,⟨Z632,Z1866,Z2965,Z4118⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2065,Z3318,(R (R u82 (R Z916 u66 66) 82) u86 86)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u59 59) u155 155),(R u126 Z2375 126),Z3959⟩,⟨Z498,(R u98 (R u65 Z1689 65) 98),(R Z2721 u181 181),Z4045⟩,⟨Z705,(R u98 Z1950 98),(R u127 (R u123 Z3055 123) 127),Z4138⟩,⟨(R u82 Z1009 82),(R u98 Z2158 98),Z3642,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1153 u151 151),Z2230,Z3905⟩,⟨Z335,Z1447,Z2472,Z3985⟩,⟨Z550,Z1769,(R u63 Z2814 63),(R Z4084 u109 109)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2019,(R u63 Z3135 63),Z4165⟩⟩,⟨⟨(R u65 Z125 65),Z1260,Z2265,Z3923⟩,⟨Z395,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z4011⟩,⟨Z607,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4105⟩,⟨(R u18 (R u1 Z836 1) 18),Z2051,(R u63 Z3235 63),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1323 82),(R Z2302 u173 173),Z3944⟩,⟨(R u65 Z440 65),(R u63 Z1573 63),Z2656,(R Z4031 u87 87)⟩,⟨Z646,(R Z1900 u109 109),(R u126 Z2992 126),Z4122⟩,⟨Z934,Z2083,Z3359,Z934⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1388 u95 95),(R u63 Z2390 63),Z3965⟩,⟨Z515,(R u34 (R Z1729 u2 2) 34),Z2732,Z4051⟩,⟨Z717,(R Z1979 u167 167),(R u127 (R u123 Z3062 123) 127),Z4144⟩,⟨Z1023,Z2170,Z3756,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1186,Z2242,Z3909⟩,⟨(R Z349 u87 87),Z1467,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3993⟩,⟨Z557,Z1779,(R u63 Z2821 63),Z4091⟩,⟨Z778,Z2028,(R u63 Z3139 63),Z778⟩⟩,⟨⟨(R u65 Z129 65),Z1273,Z2269,Z3929⟩,⟨Z402,(R u126 (R u96 Z1530 96) 126),(R u98 (R u82 Z2587 82) 98),(R Z4018 u87 87)⟩,⟨(R Z616 u80 80),(R u98 Z1836 98),Z2929,Z4109⟩,⟨(R u82 (R u65 Z862 65) 82),Z2055,(R u63 Z3244 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1331 82),Z2333,Z3950⟩,⟨(R u65 Z449 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2690,Z4037⟩,⟨Z656,(R u98 Z1932 98),(R u126 Z3003 126),(R Z4128 u109 109)⟩,⟨(R Z965 u87 87),Z2117,Z3505,(R Z965 u87 87)⟩⟩,⟨⟨Z309,Z1404,(R u63 Z2398 63),(R Z3971 u109 109)⟩,⟨Z522,(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),(R Z4055 u109 109)⟩,⟨(R Z721 u80 80),Z1985,Z3085,Z4148⟩,⟨Z1048,(R (R Z2193 u59 59) u171 171),Z3842,Z1048⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1226 96),Z2254,Z3913⟩,⟨Z380,(R Z1473 u157 157),Z2512,(R Z3997 u109 109)⟩,⟨Z563,Z1791,Z2859,Z4095⟩,⟨Z784,Z2040,(R u126 Z3222 126),Z784⟩⟩,⟨⟨Z175,Z1283,Z2281,Z3934⟩,⟨Z406,(R u126 (R u96 Z1539 96) 126),(R (R Z2619 u59 59) u179 179),(R Z4023 u87 87)⟩,⟨Z622,(R u98 Z1840 98),(R u123 Z2940 123),(R Z4114 u109 109)⟩,⟨(R u82 Z901 82),Z2059,(R u63 Z3269 63),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1343,(R u126 Z2369 126),Z3955⟩,⟨Z486,(R u34 (R u1 Z1663 1) 34),Z2696,Z4041⟩,⟨(R Z670 u109 109),(R u98 Z1943 98),(R u127 (R u123 Z3045 123) 127),Z4134⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3632,(R u82 Z997 82)⟩⟩,⟨⟨Z317,(R u96 Z1427 96),Z2435,Z3976⟩,⟨Z531,(R u98 Z1740 98),Z2753,Z4060⟩,⟨Z735,(R Z2006 u111 111),(R u123 Z3100 123),Z4154⟩,⟨(R Z1075 u87 87),(R u123 Z2206 123),Z3895,(R Z1075 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1146,Z2226,(R Z3900 u87 87)⟩,⟨Z330,(R u96 Z1438 96),(R Z2458 u176 176),(R Z3982 u87 87)⟩,⟨Z544,Z1763,(R Z2802 u86 86),Z4080⟩,⟨Z761,Z2013,Z3113,Z4160⟩⟩,⟨⟨(R Z113 u131 131),Z1236,Z2259,Z3919⟩,⟨Z389,(R (R Z1495 u95 95) u125 125),Z2539,Z4008⟩,⟨(R Z590 u140 140),(R u34 Z1800 34),Z2904,Z4100⟩,⟨Z795,Z2045,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z795⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1303 18),(R Z2297 u173 173),Z3940⟩,⟨(R u1 Z424 1),(R u63 Z1569 63),(R Z2643 u119 119),(R Z4028 u87 87)⟩,⟨Z633,Z1867,Z2969,Z4119⟩,⟨Z917,Z2070,Z3325,Z917⟩⟩,⟨⟨(R u65 Z239 65),Z1370,(R Z2377 u109 109),Z3962⟩,⟨(R Z509 u66 66),(R u98 (R u65 Z1692 65) 98),(R Z2722 u181 181),Z4046⟩,⟨Z706,Z1958,(R u127 (R u123 Z3056 123) 127),Z4139⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3644,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1154 u151 151),Z2233,Z3906⟩,⟨Z341,Z1452,(R (R Z2482 u111 111) u128 128),Z3986⟩,⟨Z551,Z1770,(R u63 Z2815 63),Z4085⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2020,(R u63 Z3136 63),(R (R (R Z774 u80 80) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z126 65),Z1262,Z2266,Z3924⟩,⟨Z398,Z1500,(R u98 (R u82 Z2577 82) 98),Z4012⟩,⟨(R Z612 u80 80),(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z4106⟩,⟨(R u18 (R u1 Z838 1) 18),Z2052,(R u63 Z3236 63),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1325 82),Z2329,Z3945⟩,⟨(R u65 Z443 65),(R u96 Z1643 96),Z2678,(R Z4032 u87 87)⟩,⟨Z647,(R Z1903 u109 109),(R u126 Z2997 126),(R Z4124 u109 109)⟩,⟨Z935,Z2089,Z3488,Z935⟩⟩,⟨⟨Z300,Z1394,(R u63 Z2392 63),Z3968⟩,⟨Z518,(R u98 Z1730 98),Z2733,Z4052⟩,⟨(R Z718 u80 80),(R Z1982 u167 167),(R u127 (R u123 Z3063 123) 127),Z4145⟩,⟨Z1025,Z2179,Z3765,Z1025⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1189,Z2250,Z3910⟩,⟨Z362,(R Z1469 u157 157),Z2488,Z3994⟩,⟨Z559,Z1782,(R u63 Z2823 63),Z4092⟩,⟨Z779,Z2031,(R u63 Z3140 63),Z779⟩⟩,⟨⟨Z139,Z1274,Z2270,(R Z3930 u109 109)⟩,⟨(R Z403 u80 80),(R u126 Z1533 126),Z2594,(R Z4020 u87 87)⟩,⟨(R Z617 u80 80),(R u98 Z1837 98),(R (R Z2933 u59 59) u185 185),Z4110⟩,⟨(R u82 (R u65 Z864 65) 82),Z2056,(R u63 Z3245 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1332 82),Z2336,(R Z3951 u109 109)⟩,⟨(R u65 Z450 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2691,Z4038⟩,⟨Z658,(R u98 Z1936 98),(R u126 Z3004 126),(R Z4129 u109 109)⟩,⟨Z970,(R u34 Z2119 34),Z3524,Z970⟩⟩,⟨⟨Z310,(R u96 Z1421 96),(R u63 Z2399 63),Z3972⟩,⟨Z524,(R u98 Z1736 98),(R Z2749 u119 119),Z4056⟩,⟨(R Z723 u80 80),Z1988,(R (R Z3092 u59 59) u188 188),Z4149⟩,⟨Z1069,(R (R Z2195 u59 59) u171 171),Z3848,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,Z2255,Z3914⟩,⟨Z382,Z1478,Z2513,(R Z3998 u109 109)⟩,⟨Z564,Z1794,Z2877,Z4096⟩,⟨Z786,Z2041,(R u126 Z3223 126),Z786⟩⟩,⟨⟨Z184,Z1285,Z2282,Z3935⟩,⟨(R u1 Z411 1),(R u126 (R u96 Z1542 96) 126),(R (R Z2620 u59 59) u179 179),(R (R Z4024 u87 87) u109 109)⟩,⟨Z625,(R u98 Z1841 98),(R u123 Z2941 123),Z4115⟩,⟨(R u82 Z907 82),Z2060,(R u63 Z3270 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1363 u59 59) u155 155),Z2370,Z3956⟩,⟨Z489,(R u34 (R u1 Z1666 1) 34),Z2697,Z4042⟩,⟨Z671,(R u98 Z1944 98),(R u127 (R u123 Z3049 123) 127),Z4135⟩,⟨(R u82 Z998 82),(R u98 Z2152 98),Z3633,(R u82 Z998 82)⟩⟩,⟨⟨Z318,(R u96 Z1432 96),Z2446,Z3977⟩,⟨Z532,(R u98 Z1742 98),(R u126 Z2781 126),Z4061⟩,⟨(R Z747 u143 143),(R (R Z2008 u111 111) u119 119),(R u123 Z3101 123),Z4155⟩,⟨(R u18 Z1077 18),(R u123 Z2216 123),Z3896,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1148,Z2228,Z3901⟩,⟨Z331,(R u96 Z1439 96),(R Z2459 u176 176),Z3983⟩,⟨Z545,Z1764,(R u63 Z2808 63),Z4081⟩,⟨(R (R Z771 u80 80) u95 95),Z2016,Z3117,Z4162⟩⟩,⟨⟨(R u65 Z115 65),Z1247,Z2261,Z3921⟩,⟨Z391,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z4009⟩,⟨Z594,(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z4103⟩,⟨Z830,Z2046,(R u63 Z3232 63),Z830⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1316 82),(R Z2299 u173 173),Z3942⟩,⟨(R u65 Z434 65),(R u63 Z1571 63),Z2647,(R Z4029 u87 87)⟩,⟨Z634,Z1881,(R Z2990 u62 62),Z4120⟩,⟨Z922,Z2076,Z3327,Z922⟩⟩,⟨⟨Z275,(R u123 Z1371 123),(R u63 Z2385 63),(R Z3963 u87 87)⟩,⟨(R Z510 u66 66),(R u98 (R u65 Z1694 65) 98),(R Z2724 u181 181),Z4047⟩,⟨Z714,Z1959,(R u127 (R u123 Z3057 123) 127),Z4142⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3690,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1155 u151 151),Z2235,Z3907⟩,⟨Z344,Z1464,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3990⟩,⟨Z555,Z1777,(R u63 Z2817 63),Z4086⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2021,(R u63 Z3137 63),(R (R (R Z775 u80 80) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z127 65),Z1267,Z2267,Z3927⟩,⟨(R Z400 u80 80),(R u96 Z1527 96),(R u98 (R u82 Z2583 82) 98),Z4014⟩,⟨(R Z613 u80 80),(R u98 Z1828 98),(R Z2911 u128 128),Z4107⟩,⟨(R u18 (R u1 Z840 1) 18),Z2053,(R u63 Z3238 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1328 82),Z2330,Z3948⟩,⟨(R u65 Z446 65),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2679,Z4034⟩,⟨Z650,(R u34 Z1906 34),(R u126 Z2998 126),(R Z4126 u109 109)⟩,⟨Z940,(R Z2112 u109 109),Z3495,Z940⟩⟩,⟨⟨Z306,Z1398,(R u63 Z2394 63),Z3969⟩,⟨Z519,(R u98 Z1731 98),Z2736,Z4053⟩,⟨(R Z719 u80 80),(R Z1983 u167 167),(R u123 Z3068 123),Z4146⟩,⟨Z1037,Z2185,Z3773,Z1037⟩⟩⟩,⟨⟨⟨Z88,Z1192,Z2252,Z3911⟩,⟨Z372,(R Z1470 u157 157),Z2499,Z3995⟩,⟨Z561,Z1789,(R u63 Z2824 63),Z4093⟩,⟨Z781,Z2034,(R u126 Z3220 126),Z781⟩⟩,⟨⟨(R Z165 u2 2),Z1280,Z2271,Z3931⟩,⟨(R Z404 u80 80),(R u126 Z1536 126),(R (R Z2615 u59 59) u179 179),(R Z4021 u87 87)⟩,⟨Z618,(R u98 Z1838 98),(R (R Z2934 u59 59) u185 185),Z4111⟩,⟨(R u82 (R u65 Z866 65) 82),Z2057,(R u63 Z3246 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1337,(R u126 Z2367 126),Z3952⟩,⟨(R u65 Z452 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2692,Z4039⟩,⟨(R Z666 u109 109),(R u98 Z1937 98),(R u126 Z3010 126),(R Z4130 u109 109)⟩,⟨(R u18 Z972 18),(R u34 Z2135 34),Z3560,(R u18 Z972 18)⟩⟩,⟨⟨Z314,(R u96 Z1425 96),(R u63 Z2401 63),Z3974⟩,⟨Z528,(R u98 Z1737 98),(R (R Z2750 u119 119) u125 125),Z4058⟩,⟨Z724,Z1997,(R (R Z3094 u59 59) u188 188),Z4150⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z2196 u59 59) u171 171),Z3866,(R (R Z1070 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1228 96),Z2256,Z3915⟩,⟨Z383,Z1479,Z2525,Z4000⟩,⟨Z565,Z1795,Z2897,Z4097⟩,⟨Z788,Z2042,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z788⟩⟩,⟨⟨Z185,Z1286,Z2283,Z3936⟩,⟨(R u1 Z417 1),(R u126 Z1545 126),(R u123 Z2622 123),(R Z4025 u87 87)⟩,⟨Z628,Z1852,(R u123 Z2953 123),Z4116⟩,⟨(R u82 Z909 82),Z2063,(R u63 Z3272 63),(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1364 u59 59) u155 155),(R u126 Z2371 126),Z3957⟩,⟨Z491,(R u34 (R u1 Z1668 1) 34),Z2699,Z4043⟩,⟨Z703,(R u98 Z1948 98),(R u127 (R u123 Z3050 123) 127),Z4136⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3639,(R u82 Z1007 82)⟩⟩,⟨⟨Z319,(R u96 Z1433 96),Z2448,Z3978⟩,⟨Z539,(R u98 (R Z1745 u66 66) 98),Z2782,Z4062⟩,⟨(R Z748 u143 143),(R (R Z2009 u111 111) u119 119),(R u123 Z3105 123),Z4156⟩,⟨(R u18 Z1081 18),(R Z2218 u111 111),Z3897,(R u18 Z1081 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
