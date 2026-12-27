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
private def s2577934 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879637135) (lf 14564384919) (lf 3326211)) (node (lf 10671497359) (lf 12416639129) (lf 6510338079) (lf 113260167282716)) (node (lf 118208171548823) (lf 1876181) (lf 4501501009324950700074) (lf 138550679928886)) (node (lf 3468267126628559273998) (lf 936862535504150670) (lf 2040023) (lf 16912449626))) (node (node (lf 10134560903) (lf 16174686353) (lf 136903762043093) (lf 3162479)) (node (lf 97316511015049) (lf 103916399648923) (lf 123709823844560) (lf 113260301500446)) (node (lf 84122774184073) (lf 5973286983) (lf 139104127639757) (lf 13826023502)) (node (lf 53328528777241) (lf 123709085573321) (lf 16712016089) (lf 16644874360))) (node (node (lf 900812294652559497) (lf 8929061900174174208146) (lf 51133398278171) (lf 15369109520)) (node (lf 5570256915) (lf 12685058205) (lf 1876195) (lf 1335363)) (node (lf 50029859659795) (lf 50033081278475) (lf 132507057856721) (lf 16241942642)) (node (lf 1876149) (lf 50033618231379) (lf 2072701) (lf 138555109113976))) (node (node (lf 42333143965709) (lf 279253966913945638) (lf 68725987057693) (lf 117657945423896)) (node (lf 954862087250813074) (lf 614467) (lf 127008828350631) (lf 16644333688)) (node (lf 103914386186389) (lf 15906611405) (lf 1099011914909499570) (lf 123159664394326)) (node (lf 11879653513) (lf 14295916693) (lf 1007727) (lf 11879653513)))) (node (node (node (lf 1597575) (lf 11812552846) (lf 972895731106496662) (lf 3244331)) (node (lf 113810124955787) (lf 16711622837) (lf 6376054863) (lf 15369207836)) (node (lf 118208171532435) (lf 56630687948871) (lf 130307900334251) (lf 117660227125306)) (node (lf 87421510402190) (lf 1712209) (lf 1990839) (lf 131956428636256))) (node (node (lf 11208351879) (lf 92487031319405306755432466) (lf 123709622509721) (lf 83572547584016)) (node (lf 114910844559501) (lf 103366643826858) (lf 123709823844560) (lf 15369224222)) (node (lf 119309428007049) (lf 14564270279) (lf 1135037413930598604) (lf 1597530)) (node (lf 352291) (lf 132505178595473) (lf 136905641107641) (lf 133056342933606))) (node (node (lf 5033287691) (lf 12416622771) (lf 4501428942933745811482) (lf 133050571571216)) (node (lf 10403111059) (lf 1135011022429913244) (lf 1892455) (lf 737315)) (node (lf 87421711769747) (lf 129206509461643) (lf 132506990739664) (lf 16913031292)) (node (lf 12282306727) (lf 102157552558725185994768402) (lf 4722929499900524331068) (lf 12282306727))) (node (node (lf 112160656171146) (lf 101717107957911) (lf 123709890863261) (lf 126454038577176)) (node (lf 47830836387863) (lf 1663171) (lf 66528037642343) (lf 13087719478)) (node (lf 121508719730837) (lf 44535523139655) (lf 112434676543674628493180980) (lf 131955757547606)) (node (lf 15637749897) (lf 16443482325) (lf 909375) (lf 15637749897)))) (node (node (node (lf 1335443) (lf 1450153) (lf 66526963769431) (lf 3178821)) (node (lf 13892706439) (lf 9150418326558640242840) (lf 53332555800609) (lf 133051376877596)) (node (lf 6715326495144419672198) (lf 113812943986823) (lf 129758144512170) (lf 15369453626)) (node (lf 87421510402190) (lf 62128917192781) (lf 1117025763931635894) (lf 15435874405))) (node (node (lf 13356032135) (lf 133603213615283) (lf 123709622493337) (lf 100065222246416)) (node (lf 936845489248256140) (lf 1548349) (lf 106994141370980030466244642) (lf 133051511095326)) (node (lf 7969822186296669536392) (lf 15638077641) (lf 7584211023) (lf 1876163)) (node (lf 1400995) (lf 132506252353737) (lf 8389615707) (lf 133056611369066))) (node (node (lf 10403045515) (lf 12685090997) (lf 53332555817037) (lf 86871619387416)) (node (lf 14161240211) (lf 12685090993) (lf 495453140528185382) (lf 15435874339)) (node (lf 102814874558603) (lf 6241787981) (lf 1085497268139327664) (lf 15369617486)) (node (lf 15503515783) (lf 1089987672217763986) (lf 139104597409980) (lf 15503515783))) (node (node (lf 43432789811215) (lf 828762948696850582) (lf 1135030266232471756) (lf 136349643374616)) (node (lf 30238650327047) (lf 1646787) (lf 136905372803241) (lf 123157516910646)) (node (lf 990895282651873428) (lf 4058707078566841499662) (lf 139104933028053) (lf 15033172058)) (node (lf 15772115115) (lf 48934106587159) (lf 8658067569) (lf 15772115115)))) (node (node (node (lf 1006706695) (lf 1974449) (lf 66526963769417) (lf 3342675)) (node (lf 2951695242168969052172) (lf 4501284810151336230938) (lf 4722803383716721328160) (lf 100066161770526)) (node (lf 7896026205551422750854) (lf 127007486173319) (lf 1941613) (lf 133053390143546)) (node (lf 18144022437905) (lf 62128917192721) (lf 576527280542384184) (lf 16107044965))) (node (node (lf 92919001325703) (lf 133603213598867) (lf 9150593986187843240136) (lf 113259361976336)) (node (lf 1812111379) (lf 16980091067) (lf 8929278099347788546210) (lf 12215148598)) (node (lf 32437673631771) (lf 15638012041) (lf 13503521126143666995278) (lf 15705071722)) (node (lf 1384611) (lf 8265082710607389065360) (lf 8255332411) (lf 136355548954736))) (node (node (lf 13624369291) (lf 16443220149) (lf 68725718605853) (lf 102264782405656)) (node (lf 117108525670547) (lf 1540272) (lf 15638257831) (lf 16107044899)) (node (lf 837755303000948874) (lf 13758980237) (lf 549502933931802674) (lf 133054732320846)) (node (lf 12416524455) (lf 7852433491) (lf 1056891) (lf 12416524455))) (node (node (lf 9731956875) (lf 66524279021593) (lf 1135028616360984732) (lf 10940022812)) (node (lf 100615582834835) (lf 1745097) (lf 9150634525732254580904) (lf 128655075131446)) (node (lf 18144022454287) (lf 114912858300559) (lf 9298262528114529304756) (lf 15704342618)) (node (lf 3020251149) (lf 423386199232135190) (lf 8657969249) (lf 3020251149))))) (node (node (node (node (lf 1138823) (lf 11476983951) (lf 118211661586583) (lf 3178789)) (node (lf 113810124972175) (lf 16711622839) (lf 6376087639) (lf 117658213859356)) (node (lf 100615582834823) (lf 1026937276964864194) (lf 4501501009324950503466) (lf 12482797626)) (node (lf 3468267126078467915790) (lf 114363102478478) (lf 2039991) (lf 15369764960))) (node (node (lf 11208302727) (lf 1466419) (lf 119311441764505) (lf 3309941)) (node (lf 114908697059465) (lf 103916399583387) (lf 15101296856) (lf 117658348077086)) (node (lf 101715094462613) (lf 5973352521) (lf 139104396091597) (lf 14362001475)) (node (lf 53328528777233) (lf 132505178595529) (lf 16712016057) (lf 16913309820))) (node (node (lf 1138699) (lf 1482805) (lf 50033349713947) (lf 126453501706256)) (node (lf 10134659219) (lf 16980091061) (lf 1908965) (lf 1597603)) (node (lf 32437673615371) (lf 58829979607051) (lf 132507057856689) (lf 16643981379)) (node (lf 125356406538402) (lf 63228026200147) (lf 4722929499901061333084) (lf 125356406538402))) (node (node (lf 86321394720907) (lf 279253966913945622) (lf 139103322218709) (lf 10201284632)) (node (lf 954862087519248530) (lf 680003) (lf 15503777959) (lf 16912769148)) (node (lf 121506572230805) (lf 14832738445) (lf 2007157) (lf 15369683030)) (node (lf 15637815465) (lf 14832836821) (lf 1007711) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 11812520078) (lf 1777753) (lf 3326251)) (node (lf 13892706443) (lf 12416524441) (lf 6376054815) (lf 126454307012636)) (node (lf 100615985488007) (lf 47834057990151) (lf 130307900137643) (lf 12482986042)) (node (lf 10671571094) (lf 62128917192783) (lf 1892567) (lf 133055940280416))) (node (node (lf 13355835527) (lf 102816619602099) (lf 136903762043081) (lf 85771570872336)) (node (lf 114910844559497) (lf 103366643826842) (lf 1859683) (lf 126454441230366)) (node (lf 828746454143238280) (lf 15638012103) (lf 1135039063399366860) (lf 15033172035)) (node (lf 417827) (lf 132506252353741) (lf 1121530463204868280) (lf 136354877866086))) (node (node (lf 9597722763) (lf 12685058227) (lf 4501428942383386017818) (lf 136349106503696)) (node (lf 12013723795) (lf 4228341815) (lf 61029808136231) (lf 1335386)) (node (lf 87421711769739) (lf 927853687049044106) (lf 132506990739632) (lf 117661569302606)) (node (lf 11342766215) (lf 102158438020455122562727954) (lf 139104664395965) (lf 11342766215))) (node (node (lf 1171471) (lf 12416639143) (lf 139103322218653) (lf 128653061865496)) (node (lf 47832447000599) (lf 1728707) (lf 136905372803303) (lf 113261912113206)) (node (lf 121508719730829) (lf 44535523139599) (lf 139104933028083) (lf 133055269191766)) (node (lf 1400875) (lf 14832803989) (lf 778303) (lf 1400875)))) (node (node (node (lf 1597587) (lf 11879653521) (lf 53332287348761) (lf 3293509)) (node (lf 13892837519) (lf 1531963) (lf 4722803383716721393744) (lf 136349911810076)) (node (lf 7896026205551489900690) (lf 118210990497927) (lf 1062978719843958954) (lf 126456320278586)) (node (lf 18144022470681) (lf 53331750395921) (lf 2039929) (lf 15436914790))) (node (node (lf 7305658333200028598407) (lf 133602810945683) (lf 136904298930377) (lf 102264245534736)) (node (lf 936845489248256136) (lf 68723570860061) (lf 133606435250403) (lf 136350046027806)) (node (lf 972878684850667656) (lf 14027399305) (lf 7449960551) (lf 15435874371)) (node (lf 1466531) (lf 123709085524113) (lf 8389615675) (lf 136355146301546))) (node (node (lf 11476787339) (lf 12416622741) (lf 68725987057755) (lf 10200834072)) (node (lf 7748434236364146507923) (lf 12617973936) (lf 495452590436827174) (lf 15436374118)) (node (lf 102815008776339) (lf 14027432139) (lf 1990771) (lf 126457662455886)) (node (lf 8486322021408760414342) (lf 1089988771729391762) (lf 139104597278908) (lf 8486322021408760414342))) (node (node (lf 43432789794827) (lf 1515577) (lf 1008927826794610844) (lf 138548666662936)) (node (lf 47830836371463) (lf 1679555) (lf 132506789159081) (lf 12214640694)) (node (lf 990895282651873420) (lf 4058707078566841466894) (lf 139104933028021) (lf 827482)) (node (lf 15771984011) (lf 423386749323591750) (lf 8658067553) (lf 15771984011)))) (node (node (node (lf 1543626759) (lf 16174686353) (lf 66526963769369) (lf 3318163)) (node (lf 2951695242168969052168) (lf 4501284810151336165402) (lf 4722803383716452892704) (lf 102265185058846)) (node (lf 1253401) (lf 7896134315035445444742) (lf 68727060930667) (lf 136351925076026)) (node (lf 53328528793625) (lf 123709085573325) (lf 576527280542253112) (lf 16108003440))) (node (node (lf 92919001391241) (lf 6863008549520194945170) (lf 8265118743802991411352) (lf 117657408552976)) (node (lf 5570207763) (lf 103916399665309) (lf 827491) (lf 12482723875)) (node (lf 50029859676187) (lf 1663051) (lf 1974385) (lf 16107044931)) (node (lf 1482915) (lf 8855378520966094717072) (lf 8255266907) (lf 138554572243056))) (node (node (lf 13624500363) (lf 1499191) (lf 68725987057749) (lf 10201096216)) (node (lf 99516339658901) (lf 1507504) (lf 128108608413863) (lf 16107462768)) (node (lf 837756402512576650) (lf 14832771277) (lf 549502383035138098) (lf 136353267253326)) (node (lf 11342766217) (lf 6241820693) (lf 1056879) (lf 11342766217))) (node (node (lf 87420906365063) (lf 12416639157) (lf 6510338139) (lf 100066027552796)) (node (lf 118207768879251) (lf 1876169) (lf 9150666052578913616040) (lf 131953610063926)) (node (lf 2287540397372235497486) (lf 114912858267791) (lf 9298276040562678857908) (lf 16107044954)) (node (lf 7315234859) (lf 14564384979) (lf 3162371) (lf 7315234859))))) (node (node (node (node (lf 1204359) (lf 96768433111182) (lf 14430134423) (lf 3227941)) (node (lf 13892722831) (lf 101717107875993) (lf 6376087631) (lf 10469720092)) (node (lf 118207768879239) (lf 1630279) (lf 4501501008774590709802) (lf 13087752250)) (node (lf 87421577519247) (lf 114363102445710) (lf 1990887) (lf 126458870415456))) (node (node (lf 13355786375) (lf 32439284441139) (lf 123709622509769) (lf 3252619)) (node (lf 97316510998665) (lf 102816351084699) (lf 15101296848) (lf 10603937822)) (node (lf 101715094462601) (lf 5436416009) (lf 1135039063399416036) (lf 14362894422)) (node (lf 53328528744465) (lf 132506252353743) (lf 16711884985) (lf 128658296356966))) (node (node (lf 2885787659) (lf 7852204085) (lf 4501428942933745877066) (lf 128652524994576)) (node (lf 10403094675) (lf 16980091037) (lf 1941733) (lf 13825761358)) (node (lf 50029859659787) (lf 99740291179273090748661770) (lf 132507057660081) (lf 16644595832)) (node (lf 1368103) (lf 63228026216531) (lf 4722929499901061333052) (lf 1368103))) (node (node (lf 112710479126669) (lf 279253966913847318) (lf 123709890928797) (lf 123155503644696)) (node (lf 1237015) (lf 811075) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 103914386186381) (lf 15906480269) (lf 68727597867123) (lf 126458199326806)) (node (lf 12416524425) (lf 16443449557) (lf 1007679) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 11409866894) (lf 53332287348821) (lf 3309875)) (node (lf 10671480967) (lf 16711622825) (lf 6375989279) (lf 128653330300956)) (node (lf 118208171532423) (lf 118211393167559) (lf 129207851638955) (lf 123157785346106)) (node (lf 10671571086) (lf 53331750412305) (lf 1892535) (lf 136354475212896))) (node (node (lf 11208417415) (lf 100617462112403) (lf 119311441666201) (lf 86871082516496)) (node (lf 792713258540826760) (lf 103366643761306) (lf 63229100089443) (lf 128653464518686)) (node (lf 972861642219094152) (lf 13490512009) (lf 7584211051) (lf 15033983072)) (node (lf 811043) (lf 123709085556881) (lf 8389615731) (lf 138553901154406))) (node (node (lf 10403029131) (lf 12148170901) (lf 1810525) (lf 138548129792016)) (node (lf 14161207443) (lf 4228341791) (lf 495453140528414790) (lf 15033720928)) (node (lf 102815008792731) (lf 1053954476615417994) (lf 132506990543024) (lf 13825163342)) (node (lf 15503532199) (lf 118211795902611) (lf 139104127525053) (lf 15503532199))) (node (node (lf 17043571204107) (lf 12416639127) (lf 139103053717661) (lf 131951596797976)) (node (lf 30238650327059) (lf 1859779) (lf 132506789404873) (lf 117659958689846)) (node (lf 846763051944411276) (lf 43435743043599) (lf 139104664576213) (lf 136353804124246)) (node (lf 10994736873683535806474) (lf 16443416725) (lf 576527829895462974) (lf 10994736873683535806474)))) (node (node (node (lf 873787397950750854) (lf 16174686377) (lf 66526426882073) (lf 3342661)) (node (lf 7600770206283894702214) (lf 33539064487963) (lf 3579091739248066953248) (lf 138548935098396)) (node (lf 7896026202252887867526) (lf 127008023109831) (lf 129758144315562) (lf 128655343566906)) (node (lf 18144022470673) (lf 62128917192777) (lf 66528306077785) (lf 15704342629))) (node (node (lf 13745036271623) (lf 102816619585683) (lf 123709622395033) (lf 9664225296)) (node (lf 936845489248239752) (lf 12685107381) (lf 8634112179769926238370) (lf 138549069316126)) (node (lf 972878684850651272) (lf 15638143177) (lf 7449960527) (lf 15436636262)) (node (lf 1859747) (lf 132505178546321) (lf 8255332459) (lf 138554169589866))) (node (node (lf 13624270987) (lf 16443187381) (lf 53332555816989) (lf 10939990040)) (node (lf 86321931657363) (lf 12617973936) (lf 128108608643271) (lf 15704342563)) (node (lf 102815008776331) (lf 14832738507) (lf 549502933931933778) (lf 128656685744206)) (node (lf 3825541159) (lf 1744981) (lf 139104060407996) (lf 3825541159))) (node (node (lf 43432789794823) (lf 66524279136297) (lf 1135030266232471708) (lf 86871887822876)) (node (lf 47832447049751) (lf 1745091) (lf 9150666052579048063144) (lf 15369420854)) (node (lf 990895282651824268) (lf 4058707078016750108686) (lf 9298276040563618513076) (lf 1876058)) (node (lf 129205167022219) (lf 423386749323591702) (lf 8658034801) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 11879653521) (lf 66526426767385) (lf 3309923)) (node (lf 97316511015053) (lf 4501284809600976371738) (lf 4722803382616941264928) (lf 10603749406)) (node (lf 3246879176145877778452) (lf 8486430125394151096454) (lf 139104396091627) (lf 138550948364346)) (node (lf 53328528793617) (lf 132505178595533) (lf 576527279736946744) (lf 16241279077))) (node (node (lf 110512261243017) (lf 8929061901273753084066) (lf 9150562459341049888920) (lf 9664413712)) (node (lf 5570224147) (lf 139100906021045) (lf 860261) (lf 12483584058)) (node (lf 50031738724379) (lf 50033081294923) (lf 62129856946257) (lf 16107724912)) (node (lf 1482921) (lf 8855446076609772716176) (lf 8255266875) (lf 136355683172466))) (node (node (lf 15944059559947) (lf 31339772796967) (lf 53332555767837) (lf 13087473688)) (node (lf 117108525703317) (lf 1597507) (lf 15504007367) (lf 16241279011)) (node (lf 1286173) (lf 15906513101) (lf 16443662563) (lf 138552290541646)) (node (lf 15637749927) (lf 14564368595) (lf 1056863) (lf 15637749927))) (node (node (lf 9731956871) (lf 101717107974297) (lf 6510338135) (lf 102265050841116)) (node (lf 87421443301511) (lf 1745101) (lf 1925227) (lf 133053121708086)) (node (lf 3468267126628559306774) (lf 113813078204559) (lf 2040051) (lf 16241279066)) (node (lf 11879669927) (lf 119311441748119) (lf 3187075) (lf 11879669927))))) (node (node (node (node (lf 1335431) (lf 11812552870) (lf 14430036119) (lf 3309863)) (node (lf 10671480971) (lf 12416622745) (lf 6376087583) (lf 123155772080156)) (node (lf 100615985488019) (lf 47834058006599) (lf 130307900334283) (lf 113262180548666)) (node (lf 87421510402190) (lf 113813011087502) (lf 1990871) (lf 128657893703776))) (node (node (lf 10134610055) (lf 63225878470707) (lf 136904298930391) (lf 3187075)) (node (lf 114908697043081) (lf 846779546229620890) (lf 15101264080) (lf 123155906297886)) (node (lf 119309428007061) (lf 14027399367) (lf 1080994218402152652) (lf 737347)) (node (lf 319523) (lf 123709085573265) (lf 136905641238745) (lf 131956831289446))) (node (node (lf 1812062219) (lf 4094074901) (lf 4501428942933745877018) (lf 131951059927056)) (node (lf 12013707411) (lf 139100905971869) (lf 2007269) (lf 14362632278)) (node (lf 50031738740763) (lf 129206509478091) (lf 132506789224625) (lf 16912449603)) (node (lf 10847144904496058220550) (lf 50033618214931) (lf 4722929499901061201980) (lf 10847144904496058220550))) (node (node (lf 112159850864778) (lf 279253416822489110) (lf 139103322218701) (lf 15369175064)) (node (lf 30238650343447) (lf 1630403) (lf 1908841) (lf 12214362166)) (node (lf 103914386137229) (lf 1695823) (lf 68727329415253) (lf 128657222615126)) (node (lf 15637881001) (lf 14564368533) (lf 909407) (lf 15637881001)))) (node (node (node (lf 1597579) (lf 1450033) (lf 53332287348809) (lf 3350935)) (node (lf 113810124955783) (lf 16711622809) (lf 1843297) (lf 131951865233436)) (node (lf 118209782210711) (lf 127007486189767) (lf 129758144512202) (lf 12483076154)) (node (lf 10671538318) (lf 62127843434513) (lf 1761463) (lf 138553498501216))) (node (node (lf 13355901063) (lf 102816485367955) (lf 136904298930389) (lf 10939924496)) (node (lf 936828446616682632) (lf 102816283967642) (lf 106993846205060452603936802) (lf 131951999451166)) (node (lf 972878684850667668) (lf 14564335817) (lf 7584211047) (lf 1597541)) (node (lf 1368227) (lf 132505178579089) (lf 8389615723) (lf 131957099724906))) (node (node (lf 13624254603) (lf 16443154611) (lf 53332555817045) (lf 85772107743256)) (node (lf 12013756563) (lf 4228309023) (lf 495453140528414758) (lf 1876131)) (node (lf 102814874558611) (lf 5436448843) (lf 132506722107568) (lf 123159127523406)) (node (lf 15503646887) (lf 963886882651390098) (lf 139104597410012) (lf 15503646887))) (node (node (lf 43431850270727) (lf 12282290327) (lf 139103053652125) (lf 133051108442136)) (node (lf 47830836371475) (lf 11953940565911115726914) (lf 132506789404841) (lf 12214550582)) (node (lf 990878240020267148) (lf 4058707078566841499718) (lf 139104664576181) (lf 138552827412566)) (node (lf 12550758539) (lf 1761367) (lf 8658067577) (lf 12550758539)))) (node (node (node (lf 1105927) (lf 1450129) (lf 66526426865689) (lf 3342667)) (node (lf 1187857) (lf 4501284810151336230954) (lf 4722803383716721393696) (lf 10940039198)) (node (lf 7896026205551489900678) (lf 118211393151111) (lf 129207784521898) (lf 131953878499386)) (node (lf 53328528793629) (lf 53331750363153) (lf 576527280542384216) (lf 15705350250))) (node (node (lf 22541666230281) (lf 133603213631667) (lf 136904298930329) (lf 13087408144)) (node (lf 1204243) (lf 12685107357) (lf 8929260084949279064226) (lf 12214255651)) (node (lf 1269787) (lf 14564270217) (lf 7449927759) (lf 15704342595)) (node (lf 10773348927599370633250) (lf 132506252353681) (lf 8255332443) (lf 133057014022256))) (node (node (lf 11476885643) (lf 12685058197) (lf 51133398294557) (lf 100065759117336)) (node (lf 99516339626131) (lf 1540280) (lf 15638257863) (lf 15704809578)) (node (lf 711654513434574986) (lf 15906480331) (lf 549502933931933746) (lf 131955220676686)) (node (lf 11879653543) (lf 5973385299) (lf 1139544861982818492) (lf 11879653543))) (node (node (lf 87420906365067) (lf 66524279136281) (lf 1135030266232406172) (lf 10469269532)) (node (lf 87421443301523) (lf 1679561) (lf 8855486620552901755048) (lf 126456051843126)) (node (lf 1302559) (lf 114912858300615) (lf 9150688575524852891828) (lf 15435874394)) (node (lf 1053944578863022218) (lf 423386749323493398) (lf 8658034785) (lf 1053944578863022218)))) (node (node (node (lf 9597689991) (lf 16174686377) (lf 123709622509781) (lf 3342691)) (node (lf 114908697059469) (lf 103916399648939) (lf 123709890961617) (lf 13087522846)) (node (lf 3246879176145877778440) (lf 8486466154191170060422) (lf 132507057873101) (lf 13825065027)) (node (lf 18143888220177) (lf 114912858316945) (lf 16712114361) (lf 16242221170))) (node (node (lf 900812294115631238) (lf 8929043885775664726162) (lf 51133398278219) (lf 123154966773776)) (node (lf 3422773267) (lf 139100906021021) (lf 958565) (lf 1597475)) (node (lf 32437673615379) (lf 58829979639883) (lf 62129856913489) (lf 16241279043)) (node (lf 1876137) (lf 1728595) (lf 8255135803) (lf 138554706460786))) (node (node (lf 24740957921293) (lf 34638441930775) (lf 53332555702301) (lf 113259898847256)) (node (lf 117110136348821) (lf 581699) (lf 15504007335) (lf 16241680498)) (node (lf 3394471143134332141580) (lf 14027432077) (lf 16309313715) (lf 14362034262)) (node (lf 12416589993) (lf 14832804051) (lf 1056831) (lf 12416589993))) (node (node (lf 113809185431687) (lf 12416639145) (lf 6510338127) (lf 13087506460)) (node (lf 100615985504407) (lf 1876173) (lf 59930565173323) (lf 136351656640566)) (node (lf 3468267126628559306766) (lf 114363102478534) (lf 2040039) (lf 16643981402)) (node (lf 11879669903) (lf 14564384967) (lf 3293443) (lf 11879669903))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0e29785310ea5 0x1f1616f82e50999 0xe0a3e3c32f0605 0x1e323e4c387064e) (w 0x5f23e5c78509d2 0x106c33647cd828e 0xe0a3e7c7b90f12 0x1c323e8c085073e)) (q (w 0x10b418147d3828e 0x1f5e27485968fab 0x1f663bb81470e25 0x1f6e35783990c59) (w 0x143a3eec52f0bd9 0x1f1a3efc2e905da 0x1f8e1c287e186a6 0x1a3a3f2c1f10419))) (q (q (w 0x6323f3c77b08aa 0x1a6a3f4c18f0192 0x3f40c747eb83e2 0xe640d2849a8fdb) (w 0x16ec2de870a8fdf 0x14b429987a68fe3 0x11ec23e875e8fe7 0x1d8424187708feb)) (q (w 0x51c0bf47f58fea 0x1f8e3f183868fef 0x1fe623d84810d49 0x1fe43b884870d4d) (w 0x6cc11c80148ff3 0x1ff6274859c8ff7 0x39c0c047ff8bde 0x8ea400c2cf0336)))) (q (q (q (w 0x14742a448038492 0x201e1d28548900b 0x70a404c51d0a1d 0x10dc09a480b850e) (w 0x203e21a84a6901b 0x129a408c21905b5 0xafc1554813874a 0x205e080818e902b)) (q (w 0x1bb240cc1010315 0x206e0c580ff0202 0x63408080930e95 0x24c0c6481d8316) (w 0x1c943638014903f 0x10a4080812c9043 0x209604986ea9047 0x1ba435c80870029))) (q (q (w 0x20a616286b4904f 0x1e8414784370b55 0xb6a415c4c3098e 0xec4253482d843e) (w 0x20c624186a4905f 0x5d2419c2cb0d35 0x1c7241ac46b058a 0x5241bc70b0b62)) (q (w 0x1fd241cc7290d96 0x120c3b7483b9032 0x1d2400a483d8f02 0x1cb400a483f8dc6) (w 0x1af400a48418d9a 0xb2416b48438e0a 0x118c1d08302908b 0x211e25184a708ce))))) (q (q (q (q (w 0x1292424c31506fd 0xc0c233884b8736 0x213642384350862 0x213e23384630605) (w 0x1f52405c28b1015 0x24c3a644238846 0x1214244875e8fab 0x2104044874e90a3)) (q (w 0x2156049874e90a7 0x1bba42bc39b0605 0x1dd242cc6ed0906 0x5242dc7630906) (w 0x217618186cf8d9e 0x217e3c1847b0ee9 0x21863c7847b0f01 0x218e26284c70b9d))) (q (q (w 0x219637486b90029 0x219e14080ff0255 0x1bc437684110dfd 0xad410881c290d3) (w 0x1b9437a86b910d7 0x1d8c363886a90db 0x2240c6486b8e12 0x202a438c15510df)) (q (w 0x21ce15c87a30dc6 0x1b8e3d186e30385 0x21d637a86b91015 0x202a43bc0930411) (w 0x171a43cc6bd0e22 0x844371487b8b5a 0x1d8c36381c290fb 0x21fe30882ee8d8f)))) (q (q (q (w 0x22060d881b30551 0x220e26284c70ba1 0x1b8c405c8811016 0x70a440c2870516) (w 0xa2c35ec6bd0e22 0x1abc29886a0910b 0x2226137820c910f 0x62a445c0870319)) (q (w 0x223e0a9888d81ee 0x52448c2b90555 0x1b9437486b9111e 0x224e0f788408d73) (w 0x22560aa81531071 0x64244bc1f1040d 0x226e0aa8899810e 0x22760aa81530029))) (q (q (w 0x64244fc1f10a29 0x86416a48a18126 0x2296049865e9147 0x1ad2453c3b1109d) (w 0xf1422348a98bde 0x2036147880c9157 0x1bd438088a70df5 0x17bc3c648a78dd2)) (q (w 0x17e43c648ad8be6 0x1e0c0e148af8bea 0xd5425248b18d9a 0x22ce049839b0706) (w 0x22d633985f10cd9 0x95c1f5816901c5 0x22de173831e82d3 0xdfc17483550605)))))) (q (q (q (q (q (w 0x16fc3bc48b9894a 0x1cf23f8c7f10e2a 0x22e245dc7350a5e 0x30c0b448bd8736) (w 0x4d409984a3117f 0x3140b080e29183 0x62c1f382571187 0xb5c07f88671182)) (q (w 0x20c435148c18502 0x122c243875e9063 0x14b435648319062 0x73c10648c58d5e) (w 0x1aac29b86a0918f 0x1a8429a86ac9193 0x1acc243877e9197 0xfac0b180e2919b))) (q (q (w 0x14dc3b24163818a 0x1b1400a48cf8e96 0x12b435646c58e42 0x7bc10448d18d62) (w 0x152c19884f891a7 0x14bc3d748d58a9a 0x4e434548d78a66 0x1ee246cc7130d56)) (q (w 0x22be45787890bee 0x236e15a822b0551 0x237619783350a9d 0x3c02c85150971) (w 0x1e3c22c877091bf 0xd7429548e18d0e 0xbf41de48e3898a 0x77c16c48e585f2)))) (q (q (q (w 0x239e12a859f0522 0xe12474c5650b35 0x10542cd48eb8632 0x23be113829891db) (w 0x12b4478c5e30aad 0xe1c1a9834c91e7 0xd6c29448f5870a 0x14a247bc54f0a96)) (q (w 0x79c2a7854b06ba 0x140ac48f9837e 0xb9c175840891f7 0x23fe20d859a91fb) (w 0x155a480c51b0b85 0x62a481c5e3044e 0x944164490582a6 0x24260848014920f))) (q (q (w 0x161c3db490b821a 0x1314294490d8ed2 0x162c2c387a8921f 0x1d942c2876a9223) (w 0x17743fe49119222 0x92412882aa9227 0x245e0ef86c6922b 0x1d3c48cc4850ee1)) (q (w 0x247631385fa9237 0x180e0db80010c06 0x1aca48fc3790a9d 0x246442a49218aca) (w 0x11ec23f87d490ab 0x1bba42ac7f910aa 0x71426949198b1e 0x24961f380e29247))))) (q (q (q (q (w 0x1fe2493c337007d 0x162c3b649298316 0x16043b2492b8f56 0x1ad2495c92b0afe) (w 0x16043b549219242 0x161c3b6492d8afa 0x1df2497c92d0f7a 0x1daa498c7f50b0e)) (q (w 0x1bf2499c6ed0b12 0x24ce499858f0b0e 0x1fd249ac2b310f5 0x17ec00049199232) (w 0xc9c45b45fb8bfa 0x127620d849c8bfb 0x172247fc27711fd 0xbc1c249378a36))) (q (q (w 0x24ee2b285589273 0xe0a49ec27704c9 0xa6a2fec3870bfa 0x2506104893f83d6) (w 0x8324a1c1f70419 0x250c4a2c1af0362 0x251e25685049287 0x6f410f82c905a9)) (q (w 0x11ec23f874c9293 0x23fc331491b9236 0x17744a6c8171297 0x1dfc2b2858f0dde) (w 0x161c23d877d0b02 0x23c62b288f0929f 0x1e1c25685810f1a 0x161c3c5858b0f0a)))) (q (q (q (w 0x21543fa8861129e 0x55418b88f492a3 0x16c42048f5913a 0x101c0868109070e) (w 0x88c47a8191055e 0x1594481870d12a2 0x1e343c2878b095a 0x1cb436687870de2)) (q (w 0x2154430891b129e 0x161c2c585810b1e 0x166a47ac7f90fea 0xe8c181494f84ee) (w 0x178c113829c92a3 0xacc2e349538bd6 0x171e2f185dd08c2 0x62c029808f1211))) (q (q (w 0x11ec48d8729031a 0x4dc3fa81b10ff2 0x2532484c1eb12a6 0x15942ee8895011e) (w 0x25362c0847b0efe 0x253441dc83b1295 0x246c3bf870b0aca 0x24243fa858110c2)) (q (w 0x24643fc847b0bba 0x242623d893108f6 0x12da498c47b1261 0x63a4a5c1b50982) (w 0x52441c8953811e 0x253438585c70d0a 0x242c2c0877f0aca 0x171e23d87290d96))))))) (q (q (q (q (q (q (w 0x20ea4a6c4610b85 0x145c2b283490b8e 0x16042c584b70efe 0x246c39486cb1232) (w 0x154c3fa885f10c2 0x11ec3fc89091262 0xe1a2e3c8f50bba 0x42448588530692)) (q (w 0x1b343968407021a 0x16428b483b86ce 0x24d4343486180ae 0x1c34420814911c2) (w 0x1b3439685dd113a 0x63a44ec7f90f1e 0x171c47a87f91076 0x227404787f51236))) (q (q (w 0x159441d892910c2 0x161c3c6894b0f16 0x1fe448d85810b16 0x1e3c39688f50fea) (w 0x15428b45c78b8e 0x1474288489d80a6 0x1fd441d818a91eb 0x242c0c549099236)) (q (w 0xd24484847b0d96 0x24263fa82e91236 0x63a48cc1f10411 0x24c648589298126) (w 0x1fd448480590d9a 0x1b3648d87f905d2 0x63a130c22704c1 0x11fc365890b0faa)))) (q (q (q (w 0x242402c86cd08f6 0x1b2e3fc82e90fea 0xcc19b81e10081 0x14742e746cd87fe) (w 0x255619c85aa9213 0x255e37885830f19 0x25662c185810dd9 0x12da4adc2270ab5)) (q (w 0x12da4aec57f0afa 0x12da4afc5890b1a 0x24c24b0c1b505da 0x242a498c1b100ae) (w 0x24c40c6818b0112 0x1fe423d87290362 0x161c4b085171236 0x1b2c42f87f50b16))) (q (q (w 0x1b2c41d89288d97 0x1b2e3fa891b0ff2 0x20ee396847f0e41 0x98a485c3e50aed) (w 0x1022498c27701ce 0x108e009842301f6 0x1aba4b0c22704c5 0x93c2e949638432)) (q (w 0x259e0eb820892cb 0x8340eb802d03a5 0x101c0c749698412 0x15c106496b8ff2) (w 0x15da4b7c94312db 0xd5c2ea85cf04b2 0x217c1a682fd06aa 0x161c2c086cb0b8e))))) (q (q (q (q (w 0x171e3fc818d00b2 0x25ac2e383871235 0xba41c3883a8b8f 0x2b22e3c96b0b8e) (w 0x151429346cb843a 0x171e2e387f48ff3 0x62a3fac1c509c9 0x21542e3483b8212)) (q (w 0x21562b2875c8b8f 0x1fb242fc3a50941 0x139c2ce491b811e 0x25c615c85d292d7) (w 0xe1a4b9c4150b39 0x13a42cc4975862a 0x25e61f1830292ef 0x13e24bdc0930705))) (q (q (w 0x25f62a4854d03c6 0xc0a4bfc3e50605 0x15324c0c41f084a 0x10cc1814983874a) (w 0x261e1948302930b 0x129a4c4c5650aa9 0x2604204498b9302 0x263e28c85c2931b)) (q (w 0x8324c8c4e709a1 0xe8442b499383e6 0x2656049838690af 0x26524cbc3a506fd) (w 0x120c410499985ce 0x195400a499b9072 0xba44cc46558cba 0x1d4424287749333)))) (q (q (q (w 0xb6c12882d8933b 0x448e8610933f 0x92c16b461185de 0x1dfa11dc8030476) (w 0x11e248ec75b090a 0x524d0c2b9056e 0x121436241b98372 0x77c14849a39072)) (q (w 0xc0a4d2c2d905ae 0x1dc0c649a78762 0x1bbc24286ea9353 0x197c24286629357) (w 0x129c1ad84a2935b 0xbdc17e843d135f 0x1d34241874a9363 0x3240c749b390a2))) (q (q (w 0x26de11b82ae936b 0x26e6252832f0945 0x129a4ddc3e50b9d 0x120c38549bd8662) (w 0x4f434149bf8e12 0x120c33149c18ebe 0x120c3bd49c38cc2 0x130425a49c58ed2)) (q (w 0x11d417e8476896b 0x11de1cc849a88eb 0x8224e3c5bf0ef5 0x3a40be49c9842e) (w 0x13844a549cb8916 0x27361d684a489c3 0x9e601b8279023d 0x12de2c3858b096d)))))) (q (q (q (q (q (w 0x18424e7c5bf1155 0x272a19ec33d0682 0xd8429449d18272 0x274e10f854a8a53) (w 0x2756298838b06e1 0x51c4ebc2cd02f9 0x276e0a3844893b3 0x277621a84310605)) (q (w 0x269a4c2c42f1309 0x96415449a78756 0x1c40bf49df849e 0x278e09c817c93c3) (w 0x106c2ce49e5859a 0x65432749e789d2 0x114c22449e98c52 0x259c10649eb8b62))) (q (q (w 0x164028838292cf 0x27be0f2803e93db 0xfda4f8c0830709 0x1c40c049f381d6) (w 0x27de07a83f693eb 0x27e616780f502f9 0x125a4fdc41b092d 0xe3424d49fd88a6)) (q (w 0x280616282d693ff 0x170a501c30907ed 0x118424b4a0588a6 0x282615b82d6940f) (w 0x17b230ac61505dd 0x13a42664a0b8b66 0x283e09280ac941b 0x124a508c3890931)))) (q (q (q (w 0x67424b4a1388a6 0x285e0ce849a942b 0x17b250cc2770b39 0xc241b74a1b8b62) (w 0xacc09e8298943b 0x288642784a2943f 0x288e1c1802b06fd 0x253a512c2730b31)) (q (w 0x9cc16d4a27882a 0x28ae0f382da9453 0x63a516c21f0a9e 0x102c2514a2f805e) (w 0xdfc511831e9463 0x28ce0a38446863f 0x128251ac30907e5 0x17b251bc36106ba))) (q (q (w 0x68424b4a39890e 0x28f6073817c9477 0x215c51fc347063d 0x184c1774a418606) (w 0x184e2d88a3885df 0x28e627485f50b2d 0x276a521c4530931 0x4f422449db8b7e)) (q (w 0x16c1a54a458b7e 0x173a523c5110a1e 0x129a524c56d08c6 0xaaa525c4a507c6) (w 0x293e0a68a4d856e 0x63a528c5f10bd9 0x252a529c18b00a2 0xb9c270494b85da))))) (q (q (q (q (w 0x12d60da84b489c3 0xf3a120c1b30481 0x131c2bb43cf85d6 0x15e626385788aef) (w 0xc6a25cc1b50971 0x6cc11f431b85ce 0xf4617583d0847f 0xd2a0fbc1b103ed)) (q (w 0xbac1e9434b85d2 0x74e0d781d287a7 0x15d218ec2e70639 0x6cc11e4575898e) (w 0x15ee263857a847b 0x149a1a6c2e90699 0xba43f04527898a 0x13d626184f48fc3))) (q (q (w 0x13ea27bc4c309ed 0x131429544fb8986 0x149626285248a57 0x200a27cc4c309f1) (w 0x131c48548038366 0x25760da895c9217 0x12da4afc1b512bd 0x6a40f644b7836a)) (q (w 0x7b625f85688353 0x8a21a2c2e10689 0xb8c1e542298356 0xf2617183c88797) (w 0x12ba0e3c1a7038d 0x6b425844af835a 0x15a614088748963 0x23fa240c4811001)))) (q (q (q (w 0x13143fc48018bee 0x23fe24389d88ff3 0x27aa4ecc0871325 0x17e43f749eb88f6) (w 0x21ce43988808fdf 0x8ea440c94512d1 0x17e423b423b8366 0x237e0da88de88ef)) (q (w 0x24c24a2c2cb04cd 0x10043664931859e 0x25a616782628d9b 0xcf252ac47d07ed) (w 0xb344e8433d85c2 0x278624689e093a3 0x13324fec47b13f9 0x11ec22344cd8a5e))) (q (q (w 0x22f617b88bc94af 0x27ca4f3c5f713cd 0x17fc00049f38826 0x630080008bff) (w 0x14e20dbc605036d 0x6da29cc6270c42 0x186c2ff41b78c4a 0xbbe30d82ee8bff)) (q (w 0x2300c60f0c15 0x6bc00a40018c1e 0x6ee0dd8014835f 0x520dac1b50029) (w 0x6cc00a41b18362 0x181636080148367 0x52305c6970029 0x1b7c00a460f8da6)))))))) (q (q (q (q (q (q (q (w 0x188636d80148c37 0x52312c6790029 0x1b5c00a46278dc2 0x5631780148cf3) (w 0x70a003c0070385 0x440e1400d801a 0x70e36181c28023 0x12c2257c2e5095d)) (q (w 0x12ec25744b185ca 0x12c625d84b0895f 0x12d225dc7310d9d 0x130425c462f85da) (w 0x1a5e176895c8973 0x12da360c2ed12bd 0xbb40da44b785da 0x181616e8604836b))) (q (q (w 0x1fe20e1c7310385 0x1a7c30546c386ba 0x183e39a860e8c17 0x188230dc7410c35) (w 0x19fc31246218e7a 0x189e3a286268c4b 0x5233cc7390cf1 0xae440540158c6e)) (q (w 0x1b4e24589f88d9f 0x276a36bc47f13a9 0x15c46f46db890e 0x1b860c989d08dbf) (w 0x27f23fcc19d13c1 0x122c4fb480b8be6 0x22f617f88bc91bf 0x184a4aec483139d)))) (q (q (q (w 0xf7425146138be6 0xc141bf495f87be 0x14cc19f8a1c939f 0x275629985ec93a3) (w 0x200a4edc90f12f9 0x1c0d9426984d2 0x16ec2f649f7801a 0x27f61b0854c93f3)) (q (w 0x183250ec1470531 0x3ac1fa460d8bfe 0xadc0a6817094b3 0x297609d86d294b7) (w 0x25a252fc52312f9 0x4dc0c6496981ea 0x27e629a89f894c3 0xdfc531c0550699))) (q (q (w 0x243c2a44a65870a 0x634025816e94cf 0x3341e74a698296 0x30c12b80e094d7) (w 0x29b60c5816f02e6 0x5f2537c4691399 0x430c4a71832a 0x29d609b844a94e7)) (q (w 0x60253bc13b1395 0x6544f04a7981ea 0x29f62db88aa94f7 0xb5a53fc2770b31) (w 0x13fc2e14a8184e6 0x111a27fc4450aaa 0x22dc1c24a83827a 0x2a161a680550006))))) (q (q (q (q (w 0xadc0b980a905b1 0x105407483f48153 0x21ce43982d6950f 0x17b2544c2bf0ba5) (w 0xa40d74a8b8a62 0xc2c183833c951b 0x28d61e28a34951f 0x28e2548c07b031d)) (q (w 0x16d42f64a938aca 0x2a5e0358386952b 0x171254cc1991395 0x78c5154a9b8a36) (w 0x24d622c8934953b 0x60254fc3c50aa9 0x149c2e74aa181d2 0x111a2b8c5711547))) (q (q (w 0x1752552c13b08b2 0x9642bb4aa784b2 0x2aae2db84449553 0x1752556c28105ad) (w 0x143a2e7c5cf1552 0xda42494aa986aa 0xda61e283f3088a 0x2abe236846f0605)) (q (w 0x173c4ddc3e31375 0x2ace2b285c29563 0xb6255ac58b12f9 0xc9c2a44ab78442) (w 0xcc42a54ab98656 0x12cc2874abb8a9a 0x167412281ec957b 0xb0400641ed8b2e)))) (q (q (q (w 0x24062b28900848b 0xab255fc38b0935 0xd545234ac18572 0x8fa561c4b3157a) (w 0xabc1568ac58496 0xcbc19a8804958f 0x2b2e13b89e69593 0x7b6177862303d9)) (q (w 0x1292177c1510559 0x14ac2874623934e 0x4cc45f8134959b 0x107c25148bf85ae) (w 0x12bc2aa4acf8c46 0x2b46564882e895f 0x38a291c5230b9d 0x2b4e09981350186))) (q (q (w 0x126256ac33f06e1 0x88416d4ad788c2 0x143c1b0852a95b3 0x6dc30481a895b7) (w 0x18261c58498836f 0xc0a56ec51f0a1d 0x124a210c42b0842 0xb6a206c45b081a)) (q (w 0xd6c3e3442b851e 0x147c2a4445b87c6 0xab4067823e8f8f 0x9642bc423f8552) (w 0x2b7e4d388048af3 0x273a3e3c9a70f8d 0x11161f984450676 0xc7a4e7c3c507e5)))))) (q (q (q (q (q (w 0x2962570c37f0652 0x15c41814a598826 0x2b8e0d184988ae3 0x16d44ea4ae58732) (w 0x11161e2844493ab 0x173e18185210b9d 0x147456489bb0871 0x2b761a38adc95cf)) (q (w 0x21ca43dc56510f5 0x9742cc48738572 0x124c29e85c284bb 0xd544bc453d8aca) (w 0x2bae1a4838295d3 0xdfa576c3570a91 0xe744a84aef868e 0x28fe17b8a3e92a3))) (q (q (w 0x147456489bb0605 0x2124531838495e3 0xbf421c4a63862a 0x1640c64af385ee) (w 0x23fa57bc38715eb 0xc345324af981ea 0x2bf61ab890e95f7 0x25f2576caed14cd)) (q (w 0x13bc4e94afd95fa 0x2c0611c82ae95ff 0x156a581c5190a1d 0x28401f4b058446) (w 0x2c2618c8386960f 0x148a585c5650b2d 0xbf4293452385fa 0xc461888384961b)))) (q (q (q (w 0x622587c3c507e9 0x3a458741898292 0x2c4e42b84a49623 0x253a58ac1070315) (w 0xb040b64b178aca 0x2c6e23c84a49633 0x29922e7c84f0b9d 0x2b245324b1d8652)) (q (w 0x1122564c2f70652 0x4f44ae4b1f88aa 0x1294219884e9643 0x4ec4f04b23894e) (w 0x2c9e42784a4964b 0x1742594c56f0ba5 0xf145554b2b8ade 0xc0c1b085489557))) (q (q (w 0x125622a8494965b 0x10cc4c2884f1095 0x2cbe11389449097 0xb5a598c39b1309) (w 0xe6456b4b3384aa 0x17942ef85c4966b 0x2cde25584ce8b8b 0x21ea59cc12702e9)) (q (w 0x20c0c74b3b8bbe 0xcd40f184fa967b 0x2d0612b812e967f 0x1bba5a1c5df092d) (w 0x16ec37c4b458b62 0x2d260f98514968f 0x1445a5c14910c9 0x2d3e3f78656969b))))) (q (q (q (q (w 0x195a5a8c5311049 0x115424c4b538202 0x2d5e0f882ae96ab 0x2d4a5acc41b1015) (w 0x123c37f88690836 0x12ce259851696a7 0x1baa5adc2170415 0x7ac1044b5d870a)) (q (w 0x2d8620d847696bf 0x2d2a5b1c4530ddd 0x11f424d4b4b8296 0x7d41574b658826) (w 0x2da62d986e496cf 0x249bc5af126d 0xc0a5b5c13f0286 0x1f425b6c46908ca))) (q (q (w 0x92c15747d1868e 0x344324b6f855a 0x2d725b8c6f50022 0x263a5aec53116a2) (w 0xe34318498f8aca 0x2dd610c88dc96e7 0x1bea5bbc5310df6 0x1bec2a785310432)) (q (w 0x8042724b798a62 0x1bdc2c287e30972 0x201437c88dd0a66 0xcd417c86f50dd2) (w 0x2ddc375832f0652 0x2df60ce847696f7 0x21434c8b7f8c62 0x1bd437487e316ba)))) (q (q (q (w 0xcbc17c85e70816 0x2dec37d8b770dd6 0x2dee1948b630e02 0x21434c8a150c61) (w 0x153a50ac7e3104a 0x14b427286fb0402 0x2e0637486f90972 0x102c37a86e91429)) (q (w 0xca417c85e70bb6 0x28565bd8b770dd6 0x1bf25bdc2190a9d 0x1a645c1c5851622) (w 0x1bec2978b510dee 0x1f8c2f386ef16f6 0x10d421286570dda 0x2ddc3758a150de2))) (q (q (w 0xbe419a8329065e 0x285620586f50dd2 0x14cc37b85851701 0x14d437583850df2) (w 0x2bcc5324b778df2 0x1bdc5bb84eb0b16 0x1bac29686fb0a66 0x22e25bbc6f90a6a)) (q (w 0x8641034b819496 0x285437a8b80970b 0x2ddc37c85350dd6 0x2e060038b7096ef) (w 0xb6416082db0516 0x195c318867b0442 0x1bd40cd819d032e 0x252c5548908970f))))))) (q (q (q (q (q (q (w 0x147457884eb0b4e 0x16842a445a7900a 0xda422286ea9713 0x108437886ed08a6) (w 0x1c045c4851f130a 0x102c37a86e90b4e 0x2ddc2f385e10bb6 0x176c50243698dfa)) (q (w 0x1bc2210c5650bc2 0x1c041f18421094a 0x146428f851d0606 0x2ddc50a86f50dd2) (w 0x102c58544218dfa 0x152427386fd0bb6 0x11161b486ff0842 0x148c4278ab515cd))) (q (q (w 0x1084222870115e2 0x1bd437483690dfe 0xda63778b77142a 0x8542a781dd040d) (w 0x142c2b0823316e2 0xf742be897d0a0e 0x244181886507ca 0xdfc1c283470692)) (q (w 0xda450a86f50dd2 0x1bdc29b86eb16ee 0x1baa119c3690b0a 0x2e021b4c53115de) (w 0x174c28582c712ce 0x1154380867b1376 0xf941f186f508a6 0x2df437844218dde)))) (q (q (q (w 0xf14543865713ba 0x15fc2c586ff0dda 0x2d7404286990c62 0x102c1b486ef070a) (w 0x1bac2c286fd0bce 0x1bec29786f70a62 0x1ba437a8b770466 0xda603e820a8467)) (q (w 0xe242f385db1425 0x1bec1d586f10dde 0x111620582330a62 0x1114380857f0a45) (w 0x1ba437a845b0b0a 0x14c437d85370dee 0x102c50944458466 0x1c041c485e70bb6))) (q (q (w 0xf9429886fb1212 0x116c50a84450606 0x169e37486f50466 0x166c4ddc2731021) (w 0x176c2c286fd0aca 0x14c437d85370dee 0x169c378842f0dfe 0x102c48487010dde)) (q (w 0x14c437d823308b6 0x2854222830307ca 0x822222c6e90dea 0x7c415645a78436) (w 0x13640ee84f8940b 0x824285854b0b42 0x24c4ca82190416 0x168622286eb142a))))) (q (q (q (q (w 0x176c20584210925 0x8cc1c484218bce 0x1bec5a887e3070e 0x1bac37486f50b42) (w 0xf1453a4a13888a 0x1bc44c086ed031a 0x161437786fd1426 0x1f8c1c382fd0676)) (q (w 0x1bec2978b510dee 0x178437a86e90b42 0x168622286eb0bce 0x1bb432b8b830ded) (w 0x1bec20f84310a5e 0x179c20583a510ae 0x1bac37486f50466 0x1f8e2d08699088a))) (q (q (w 0x1bac1c483790841 0xea450b86308843 0x1bac1c485e70bb6 0x284c04283bc9427) (w 0x28542058421070e 0x1a6422286eb0466 0xbf43f186f10b42 0xe7c5bf86fa8843)) (q (w 0x1bd43748303073a 0x8cc50a85e70816 0x168434c84450dd6 0x10863f186f10842) (w 0x1bba222c8ff0dc9 0x151c10544218842 0x176c2058a168b43 0xe9437883890bce)))) (q (q (q (w 0x14b437d83a90c62 0x1be429a86eb0466 0x2bd41a647e38842 0x1f8c34c8825132a) (w 0x1bac29686fb073a 0x8cc21086f90a6a 0x108626c85a08467 0xf3a2d0c08b070d)) (q (w 0x273c37e47e387ba 0x259c0e9820c9427 0x29d6158829a942f 0x1bba573c4e30419) (w 0x284a57ac6fd139e 0xc142f3840b0b0a 0xc1420589ce9427 0x2d7637685e70466))) (q (q (w 0xe7428f869712f9 0x1bdc29786fb15ba 0x2af457a4b778dea 0xc54376830515eb) (w 0x15fc252843896ff 0xbf42f38b7f06c2 0x28545bb8315068e 0x2bd25bfc2330816)) (q (w 0xc543768b7f06ba 0x179c205834716ee 0x2bd61198305142a 0x1bba5bbc50b0419) (w 0x8cc1ff86fd16ba 0x2dfe1ff823296bb 0x179c2ed8b87092d 0x2bc4380840b08a6)))))) (q (q (q (q (q (w 0x161437b852f0df6 0x1ba437a86ef16ba 0xc45bb4b8395ea 0xc7c4be88b706fa) (w 0x8cc4c28981074a 0x161437b852f0df6 0x1bd450a8af516ba 0x28bc45b4af58dd2)) (q (w 0x2e0c34c8b7f104a 0x2d742c28af50de2 0x2bd61b38233142a 0x1c025aec55309c1) (w 0xb1c2e94b778baa 0xc5450986ec858f 0x2bd437c85330dee 0x1bda509c6ef0466))) (q (q (w 0x86c1054af58afe 0x1bac29b8af496ff 0x2de43754b839426 0x28a42cd4b799426) (w 0x161437e85650bb6 0x1bfc29b86f70816 0xf9448487011706 0x1ba437a830307c6)) (q (w 0xee410d85350df2 0x1bec2478a1516f2 0x135c50986eb0a62 0x1bac29b86f70466) (w 0x147c2a64a299426 0x14d437c85310df6 0x2de629886fb0432 0x8642a584d50a1d)))) (q (q (q (w 0x147c1198b7906a6 0x1bdc29886fb1452 0x1bac29a86f90a6e 0x8642a544d59426) (w 0x1bdc29886fb09ae 0x8cc50986eb0a6e 0xc410c820a89af 0x147c4c0831b0056)) (q (w 0x1bec26a86f109ae 0x1bac29a85310df2 0x1ba450a82331426 0x5340c642338dea) (w 0x135e049838489ab 0x1642509c3dd14d5 0xd3250ac4b50ac2 0x135c1c38a2986a6))) (q (q (w 0x2de611882a894d7 0x2e0e0aa815310c9 0x145c28883570695 0x21c02c8190970f) (w 0x2e2e200818e9713 0x12925c0c6f51701 0xa2c16d4b8d874e 0x2dc25c8c21d171f)) (q (w 0xa1c16b4b718582 0xaaa5cac2c11727 0xd544c342398472 0xb5a4c3c383070a) (w 0x256437f4b978582 0x2e025ccc41b0826 0x138c0e94b9b8582 0xbc203811489c7))))) (q (q (q (q (w 0x2e760ee81d2880f 0x81a5cfc52b1579 0xad45c04ba1839a 0xab406782a89747) (w 0x20940408b72974b 0x2e9e033816e96e7 0x18c25d4c5850df9 0x11225d5c6fb071e)) (q (w 0x27b44324bad867e 0x121c0bf4baf8192 0x7940204bb18276 0x68c33a40418252) (w 0x2ece15885d08253 0x6ca5dac1eb0a09 0x21025dbc0cb004e 0x32c0d94bb9821a))) (q (q (w 0x15c0fb8a169777 0x28a41c24bbd942e 0x2efe0f78ac69453 0x832400c5651001) (w 0x2bda5e0c1b1035e 0x42441c4af78112 0x241c16c4bc3821a 0x2f1e4718545178b)) (q (w 0x13425e4c10d031d 0x42432a44d1860a 0xd6c1de4bcb8cc2 0x15e62e58578979b) (w 0x172e1cc838f10a5 0x214e08581071041 0x2f3e001800b0229 0xe8c533832b0709)))) (q (q (q (w 0x2f4623288568747 0x3f441c4bd3894e 0x3ac49e4bd581ee 0x2f5e04788ea927b) (w 0x261a5ecc5850ef9 0xe9c5c684a71496 0x23c0c64bdb8106 0x211a5eec83902b2)) (q (w 0x41c4cd484b9096 0x1e025efc8310216 0x12925f0c77d0aca 0x2f8e2e384a31662) (w 0x9025f2c32b116d 0x52c0c642418496 0x15c57388b697cf 0x63c5ea80fd15ee))) (q (q (w 0x20c442887d5031a 0x26cc2e383a10906 0x2f3c46388b697ab 0x63c0018af700ae) (w 0x29d40ba4be9831a 0x19c23284a307ce 0x7ac0f889bf17ba 0xb4017820d14d6)) (q (w 0x17ac5ea8be91072 0x63406481370bc6 0x214441887d5031e 0x1ca442b839b074e) (w 0x171c1d0885b0906 0xbc41c49bf9366 0x3244df838513da 0x120c3ea818f031a))))))))) (q (q (q (q (q (q (q (q (w 0x1f564d9883110a2 0x17602e805f0c05 0x17442e984670a4d 0x14441ab851680bf) (w 0x26fe2f88a0a8c07 0x2afa505c30906e5 0x3d41fa4a758bf2 0x2f560a6818a957f)) (q (w 0x1c5c35781390d1d 0x180c295851097bb 0x17ac2f28b1e97d7 0x1b942c1871a963f) (w 0x2fbe10b864897db 0x1e7c00680070c35 0x2fce108800697e3 0x27da5fac21117e1))) (q (q (w 0x223c3544bf78422 0x1c0d8820697f3 0x1c0d781c3001a 0x1c4214bfb801a) (w 0x20e25fec711001a 0x210a5ffc00d000e 0x21c4138c018596 0x62c0c680fd1807)) (q (w 0x301e046818e980b 0x30044324c0981fa 0x1c2c16586ee9803 0x20ce41986989817) (w 0x30362f585e50891 0x2fea607c5651269 0x21c3544bfb8386 0x30460f7800d0412)))) (q (q (q (w 0x304e0038c090d51 0x304c60884bb17f5 0x42608cb81059e 0x2e041678c1117f2) (w 0x81c0288a8c97f3 0xf1452b4a8d8412 0xa1c1408bf894af 0xb343724bf98516)) (q (w 0xb2c43c4c11859e 0x21d25fccbf90ad2 0xa9a43ac2810596 0x6340ff80870366) (w 0x304e44781c31812 0x5540d881b30551 0x2c7e19f8b1e982b 0x223c6098c091829))) (q (q (w 0x443054c138386 0x304c3548bf3001a 0xa1c1408b81059e 0x21d443c82d10516) (w 0x11645bb487597f2 0x5541564879889a 0x2fe6608883296ef 0x2fea609cba51519)) (q (w 0x304c1564bfb8022 0x15661e285589827 0x182a60ac3df07a1 0x305e3548007001a) (w 0x2b5260cc9770d55 0x4460b4c1b871e 0xfa42bb4c178d52 0x25da60ec5d50ba2))))) (q (q (q (q (w 0x17a460d49778bbe 0xd744874c1f8bd6 0x642610c54b0a9e 0x6ea611c0f702a6) (w 0x1262612c087011a 0xe3456a4c27871a 0x2cda614c5eb0bd2 0x9441544b3789d2)) (q (w 0x30b60ec82069857 0x179452b4c2f83be 0x30c61ef83ce94af 0x1e043ae8c290f69) (w 0x30d604681909867 0x812615c2491855 0x1d5a61bc1df03b2 0x1a5261cc38d0732))) (q (q (w 0x210261dc45308aa 0x30f6386815502a6 0x111a61fc08d0415 0x153a223c5eb0bca) (w 0xdc02e4c41934e 0x310e1c78372806f 0x1c1a622c7ef0e2d 0x25b40c849ff93fe)) (q (w 0x2346014c47810e 0x312602b81589807 0x2ff65fe82cb1701 0x312e38684550cf9) (w 0x445c082cb0e21 0x1fbe20d87ee989b 0x313e106858b03a5 0x4346008057186e)))) (q (q (q (w 0x163c0c7818d0212 0x2e1c56a86f8986f 0x1bd42f585e9096e 0x7fc37d838f00d6) (w 0x24c12882d90432 0x18c46058825010e 0x163c1658c370102 0x143c290898c98a3)) (q (w 0xdc41b9833b060a 0x1bc44c6c5eb0bd2 0x1bd425b86e913ce 0x314e165858b0dee) (w 0x314a62ac51d0a95 0x7dc62a86fb071e 0xb641648c2d0596 0x3144148821103ce))) (q (q (w 0x18c40c58b4d01a2 0x20404388250212 0x30dc035808d104e 0x1bfc43a865704e6) (w 0x2d36165858f0b02 0x234616c1d903a5 0x27fa61bc209040e 0x106c2f585df0126)) (q (w 0x1474474871c93ff 0x74c46a800303ee 0x30dc4ff820b03b2 0x1c6438989e70e2e) (w 0x9cc2ef85870b16 0x1c6c20d858f0e22 0x21d45a686590b02 0x23a410c8c4491d3)))))) (q (q (q (q (q (w 0x160438d841b0bd6 0x23a643a8b4d0cb2 0x23de10c88f7159d 0x166c2b285870e31) (w 0x16045a6871b04e6 0x118c62049ff8bbe 0x1c5c622c219159e 0x31462c5871309d2)) (q (w 0x167427389ff0e3a 0x1c4438282730bbe 0x27fe5a685810e36 0x3142629c58b0e25) (w 0x1c6c388870509ce 0x315e4b7818c98a3 0x1ac0498c1b0e0d 0x12b426781c518ae))) (q (q (w 0x306e2f585e90e2a 0xe3c0c580d11319 0x24c60187070212 0x2636388870500d6) (w 0x300462cc0571101 0x63c0c68109021a 0x263460d8c0a98b7 0x1c4c38c894b18b6)) (q (w 0x1c4462287170b16 0x162c27a498d8e0a 0xa4412882d90432 0x31442c3898d03ce) (w 0x163c5a6858110ea 0x13ec59f89bc931b 0xa4412882d90432 0x52441d49bd83ce)))) (q (q (q (w 0x82c1648c03167f 0xa4410881d905b2 0x306e2c788750b02 0x2d3447489ff0e19) (w 0x210c02b8c4e93ff 0x63c0c68109021a 0xdc419e8c0a988b 0x26c38380b7006a)) (q (w 0x311403580931806 0x6f412882d9041e 0x1c3c2f585e91836 0x1c6c20e84170d76) (w 0xe2443a86590b02 0x163c4ff840b094e 0x26345a688e90e1a 0x105e5a688e90e1a))) (q (q (w 0x105c0d2898d0e19 0x10765a688750cb2 0x11a4252835f02e9 0x19c0a4816c91d3) (w 0x23a462280871806 0x306c0de825304a2 0x67c386867d083a 0x21d432c8417034a)) (q (w 0x105e04b858f169a 0x43442180570411 0x2040c7818d0212 0x2d3420b8633042e) (w 0x107615182d8882f 0x55400a82170412 0x63c0c68109021a 0x54c41d498d882e))))) (q (q (q (q (w 0x20404380149077 0x20ec4c689ff811a 0x2c7c31c498d882e 0x1a2458f8782969b) (w 0x1e1c4f387ae9837 0x31163d287b30cd6 0x313e144828d000d 0x128a020c3370081)) (q (w 0x224c16c89a10802 0xbd4179818b1852 0x19e441c86c5083a 0x23404981ff0362) (w 0x7bc41d81f100d6 0x224c20084a698a3 0x26643908b1f0776 0x189410c82f105e6))) (q (q (w 0x53420e81b10cf2 0x6340868bc3026e 0x7c441d8c51031e 0x263404b841703de) (w 0xa441088c369127 0x224c61585810b16 0x224e20b858f10ea 0x30ec34284610f01)) (q (w 0x1a4c58f87b2931b 0x21543ac4bc38eb6 0x19342b2864890ab 0x31462ef859a9877) (w 0xab262ec40b0b35 0x317e0aa818d00a6 0x318625189af08f1 0x2c5e20a85df162d)))) (q (q (q (w 0x2ede0c68bb70555 0x1a25a1c5eb1685 0x318e05680b306be 0x4aa5dbcc5f176d) (w 0x3f401c8133124a 0xb641518204924b 0x319e15a82d698cb 0x29ac3358bad0cbd)) (q (w 0xb422c820d03e2 0x198c3278673005e 0x634604818f026e 0x23400185eb0bca) (w 0x149e1b0852698d3 0x30ac2e985d103e2 0x2fcc636c25518d7 0xae463282d70432))) (q (q (w 0x30240c78667005a 0x3196634808d031a 0x21b616b886d05b5 0xa4c634c65710ea) (w 0x1aa46338bf298df 0xb3c328887505b6 0xb6a632cc6518de 0x319c60b4c6f90ea)) (q (w 0x21d4637821118e3 0xb3c6344c6f8ca2 0x632634c29318de 0x21c35c4c6f9706) (w 0x78409546b998de 0x31ce0aa818c98df 0x84415a81c31781 0x31d663982db05ae))))))) (q (q (q (q (q (q (w 0xaba63bc8751846 0xb5c15a81c30366 0x31e6043821103fe 0x307c33c4c7b85b6) (w 0x8640ff8621170e 0x1b1463d889505b6 0x1ac43a89ff036a 0x31dc4478093010e)) (q (w 0xad411782a698ef 0xa9e0ff82110022 0x243c2a589370cd9 0x116461486651362) (w 0x197c03585df0cc6 0xabc0f8866b0ce6 0xae400881e7051a 0x24c16c82b104a2))) (q (q (w 0x54c15382db1076 0x31f604086290cce 0x54c63e8bbb0315 0x193c32e80870caa) (w 0x31f66328c6918ee 0x195263fc1530319 0x31946348c7718e6 0x31a463e8c7f18fa)) (q (w 0x195415382d898cb 0xadc0c6808d010e 0x199c1678651029a 0xb4a634cc650cae) (w 0xb3c5c04c77856e 0x28246324c7d982e 0x290a632cc6910ea 0xd8c0334a438732)))) (q (q (q (w 0xb4a1b1c16d02e2 0xab2634c08d18f2 0x62a63cc2d903fe 0x2346348893022a) (w 0x46c0a682b7031a 0x7c45c34c6998ca 0x4544498c7a9903 0x319408d808d0316)) (q (w 0x104c5a14c7b831a 0x320e016818e9687 0x7c428b4c858fca 0x32260468c84990f) (w 0x2e1c17480931781 0x7c464481b50a2e 0x322e046820c9913 0x295c62285850f61))) (q (q (w 0x285252bc48f08aa 0x1ec41df8c458b0a 0x1ed422c8b17088e 0x1ecc52b878700be) (w 0xb5c4738273189e 0x1e5c39c86f90236 0x82c10c8c650ece 0xb464582a3054a)) (q (w 0x1de4046818f021a 0x31a4644868d0cf2 0x111e63d8155026e 0x17943a788e11759) (w 0x17443c04a578bd6 0x262644c5190a36 0x140c05d805d06da 0x47413c83f707ea))))) (q (q (q (q (w 0x67c1c784151912 0x1dec3bf875f0e9a 0x1b2439387730c7a 0xcfc281405d8d0a) (w 0x139205dc5e90bca 0x1ffc3a985850972 0x1d6c4de805f0eba 0x17ac23b80bb0e9e)) (q (w 0x86427e8c650236 0x164213cc2d704e6 0x112a281c4b909ca 0x140c2c28a15077e) (w 0xcfc58f878f137a 0x146c2e886950eba 0x17ac2f282790a32 0xb5c27e8c650236))) (q (q (w 0x318417c83ba84f3 0x1dce02f89b1094e 0x31125e1c41b1785 0x26f43b985031426) (w 0x86410b8c650236 0x2c7c3c4450385ae 0x9e23b9c68f0eae 0x13f463281a51786)) (q (w 0x174428c80ba84f3 0x1dcc13c8a570e9e 0x2d3431f42798432 0x17428182790c56) (w 0xb45358c8b03d6 0x17940c780e5005e 0x31a463285eb0bd2 0x13f463d8155026e)))) (q (q (q (w 0x23400b8009088e 0x90c10c8217041e 0x924627889304e6 0x2fcc15a82d704aa) (w 0x1760758a54802f 0xef460d897b0ea1 0x2c6a13cc2ff05f6 0x8341dd82a300be)) (q (w 0x63c017802d14d6 0xc043ba834d04f2 0x5c17d84c705fe 0x4dc63482170432) (w 0x111c27e8c7b02aa 0x10745464017811a 0x5e0048c7b002e 0x61408a889318e9))) (q (q (w 0x31ec00b8c650236 0x24c60f86c480bf 0x54310818f00d6 0x20e422382170432) (w 0x17c63d8155002e 0xad46178bfa80bf 0xb6c16c82a304f3 0x5c02f81550976)) (q (w 0x17e63f801798f6 0x107617b82f908f1 0xb62223c0cb0315 0xae4560850383fe) (w 0x26f60a98c788ee7 0x1e3a470c98d11c1 0x284e3c38789126e 0xc2459d8bd90eed)))))) (q (q (q (q (q (w 0x104c1468a550efe 0x1bbc3af801101d6 0x295e3ba874d0f02 0x79c49b8c210ead) (w 0x177c61487510022 0x2c6c5a187669637 0x191a58dc1a51866 0x4436b81e71842)) (q (w 0x19143208639067e 0x26e252bca571636 0xeec5254b1b883a 0x243c2a58b1b0606) (w 0x30845094b1f9362 0x440f3828d163e 0x16942514a138026 0xc043c182911342))) (q (q (w 0x319408d81bf05fe 0xb6c00b89bd056a 0x284c2d2c05f03fe 0x319408d85df14ae) (w 0x1dcc040806b1076 0x26f415a82b70562 0x5c0a9809303e2 0x284e02f81ff05b6)) (q (w 0x440f3828d163d 0x284c4c688e10b4a 0x46c0f881ff05b6 0x20441d801318ca) (w 0xadc0a987730126 0x5c02f89bd056a 0x17c22382ae80bf 0x1aba00bc01702a6)))) (q (q (q (w 0x27ea02fc6fb059e 0x31940c985eb0bbe 0x19ec15c870108c2 0x111e16c82b7059e) (w 0x15ea2d2c28d05b5 0x45c50a80d307da 0x4c00285870b0a 0x23dc4bb805e87db)) (q (w 0x15ee37f8a150dee 0x15ec2c588ed0dd9 0xfb42ba86fd0aca 0x6fc009811b0bbe) (w 0xb3c37f870118fa 0xfec1e68c6087db 0xf3454386ec879b 0xa8c14f83ed077e))) (q (q (w 0xae42f58897185e 0x7641398c65056e 0x111c37882db03ce 0x31f416785a50dfe) (w 0xf3600b82d9056a 0x17a1f6c4590ddd 0x7c43568c211536 0x177c3588921185e)) (q (w 0xfee0f386b50bca 0x1712223c4ab0a01 0x25cc35145758a36 0x161435584e90b0e) (w 0x30bc0f88c2100be 0x1a6435982770bbe 0x16941e683fb03ce 0xac415c82b518fa))))) (q (q (q (q (w 0xb6c632801705b2 0x7c42c284b4879b 0x8e40688ba50ac2 0x53c1b142398026) (w 0x162c35543fb8016 0x166420a84e90d46 0x8e435889210b36 0x9cc14482550d66)) (q (w 0x177c16b822f056a 0xad410c805f18ca 0x5c1e6821118fa 0x174429385d2896b) (w 0x7c42bdc2550a4f 0x171615a8ba505ae 0x1bbc28d88790b85 0x2e940f886f90a4a))) (q (q (w 0x1c042b285e50bbe 0xfec37e867b059e 0x95412986ff0472 0x8bc15a805f0512) (w 0x31f42e284b5059e 0xf3410b82190422 0x12d4167886d002e 0x8641088c7d0b8a)) (q (w 0x8e600b8293079a 0xf36167829310d9 0x1bdc2cd85651751 0x2aca1fdc5df0ffe) (w 0x10542518933089a 0x2d8437883fb0816 0x30ac0f886f90a36 0x31942f585e50bbe)))) (q (q (q (w 0x18c414486ff04e6 0x5c10c805f042e 0x12d62268a3087f7 0x6641fd8c6b0e01) (w 0x319410b82190c62 0xad41e68255059e 0x30821e6c2b505b2 0x24da1fdc20703e2)) (q (w 0x30bc0f886f907da 0xadc33d82b10bbe 0x7640f383fb00be 0x5c2e082d91746) (w 0xb3c149886d059e 0x149615c82d887db 0xfb616783ed0e02 0xf341f6821118f9))) (q (q (w 0x31b416b43cd802e 0x161c61843ed856a 0x1ac422385c58ac2 0x17942ef844d1202) (w 0x111e356851b0bd2 0x1aac01983190775 0x1b343ff81131362 0x12944dc840b0082)) (q (w 0x9cc08d84470946 0x1fbc35382550492 0x17ac63282890d66 0x8e40d881fd03fe) (w 0x1ad40f581ef0d3e 0x31f415a82d707da 0x18b410c805f0422 0xaa400b83cd042e)))))))) (q (q (q (q (q (q (q (w 0x31f415a82d70492 0xaa2020c0170422 0x92402082398fd6 0xad41e6829305ae) (w 0x10600b821118fa 0xda2223c1d10415 0x116435243698396 0x177c0f886ad126e)) (q (w 0x76410386b50562 0x7640f383fb00be 0xae415a8c170cea 0x10416c82db056e) (w 0x81200bc017079a 0x10610981cb00fa 0x17e1d683b30605 0x1f6013802d0415))) (q (q (w 0x11ca102c215182d 0xfa4557835b109e 0x1dce17e83b88d9b 0x1fbe35a85b10d49) (w 0x21b6354869f109e 0x21e6105805303ed 0x23b60ef81d9185e 0x242247bc2b905a9)) (q (w 0x1752484c51d154e 0x2b52366c5d10d9a 0x1ac1044973890a 0x26f62df8a8292ef) (w 0x26f24fdc51d0ba1 0xb0c2e94a13878a 0x28c610f85a4942b 0x1a9252bc5731429)))) (q (q (q (w 0xcfc3524a838b76 0xed61da8302950f 0x1a92553c33509f5 0x2141c14ab388a6) (w 0x16cc35a4ad5874e 0x17dc3e04b1f8d36 0x4ba456c8ad0f1e 0x105432c4b3b90ea)) (q (w 0x282c3ad4b438e36 0x1ac04983890f56 0x1acc0c784a70b1a 0x104c20a878d0dfe) (w 0xe241b94b4d8816 0x199432f84a70612 0x104403580930cd2 0x195c338818f0b1a))) (q (q (w 0xb342058b4d0ca2 0x163c3304b4d8596 0x17345e34b618cae 0x80c0ff827105b2) (w 0xcfc3b38a470a2e 0x5241a5875f181a 0x4dc410874b019e 0x62c04680870126)) (q (w 0x11342c78725031e 0x27640438c56948f 0x291c13788531747 0x1d844d784a70946) (w 0x1a8c3b6894b0836 0x291e205858f0b1a 0x441dd82c31635 0x20410882191736))))) (q (q (q (q (w 0xb5c16d8c030126 0x1bc44d784a718b6 0x2fe45cc858b082e 0x2d8452386f50dda) (w 0x105e20589330aa6 0x291e37f84150cad 0x42c1378ba30c4d 0x10543598b4d020e)) (q (w 0x105c52385eb0bd2 0x2d861658293059a 0x42c1378ba30ca9 0x2d843288b4d020e) (w 0x17a41498417148e 0x105e16582cd0bd6 0x84416b8b9b02b1 0x2f04016820b189e))) (q (q (w 0x63c0c68bcf0192 0x160c37486f50b02 0x1ac5058824969b 0x1bc42538389169a) (w 0x1bdc32b8bf91732 0x105c2bf858312b2 0x17ac2f482930816 0x2041dd44178596)) (q (w 0xcc427d4a0b8126 0x104420a8664969b 0x19c4209878c96c3 0x106c3304b6196c2) (w 0x9fc16d4ba38ec2 0xeea5e1c2111753 0x1db25e3c2f905fa 0x26f25d1cb611746)))) (q (q (q (w 0x104c3354bd988aa 0x104c3c54c0d8f0e 0x14c1034c1b8cde 0x30c60e48c169853) (w 0x4d45a98955007d 0x2e0412b82591676 0x255643a840b0de2 0x3140b082f901c5)) (q (w 0x4cc0c58257007e 0x30244aa80ff1676 0xb5c16d8211042e 0x105c43a82cb0816) (w 0x2d4e199803e92ab 0xb6c45f8211042e 0x21d460484a70946 0x105c20589551867))) (q (q (w 0xccc23c84a892ab 0x40c01f82f705f2 0xb0c12b8b3b026a 0x84410b8c170582) (w 0x2cee43a82d705b6 0x1a8a632c5830d65 0x160c2c786b30822 0x105c2058b3b0d4e)) (q (w 0xa4c4aa82cd1066 0x20ce1608c16882f 0x20ba4aacc290415 0x305a59dc2f713ba) (w 0x1ac2614c28d0512 0x7741054c698b0a 0xe8a636c1e318d7 0xd343e443a385ee)))))) (q (q (q (q (q (w 0x13c46104c7585ee 0x28f60c98a3c98f3 0x234a63dc28f05ad 0x26643624c89810e) (w 0x7bc5dd4c8b835e 0x185a646c2ab055a 0xa3c50446018c02 0x323e10f8b808c2f)) (q (w 0x324637d838b0dd5 0x2e02027c04f00d1 0x107c42b4c93843a 0x8401f4c95894a) (w 0xacc09c8298992f 0x326e06d81349933 0x327607b80fd10c9 0x2fcc03382c102e9))) (q (q (w 0x12e264fc6f50416 0x130434b44b985da 0x1b0626086c08d2f 0x1f5225bc4c1096d) (w 0xfa42bc47d587de 0xf361e68c108af3 0x14a2608c0d11829 0x43c4294529898a)) (q (w 0x138e01884e2821f 0x3272429c2e915d1 0x444fb4ae981fe 0x21ee2f7887a93ef) (w 0x2afa49bc5f1126d 0x120c5874abf8916 0x327607e8a90982b 0x2ff2601cc0317f1)))) (q (q (q (w 0x130436f4bfd989a 0x274624289d08dbf 0x287a552c4871549 0x11f42064a1f8b62) (w 0x1fde24387f6881b 0x29da51ac4851469 0xcbc5644a778326 0x29e62458a789593)) (q (w 0x127253ac47f14e9 0x17e4304449d8bee 0x22f617e88bc8c13 0x29f24f9c47d13e5) (w 0x160455a4a7d8906 0x24062da8900956b 0x24924c3c3e3130d 0x17bc2f64925837a))) (q (q (w 0x32862f885c2989b 0x112a651c5f91515 0x11ec24c4ca58906 0x2c462438b10994f) (w 0x2fe2245c48b1541 0x14d44b94aa198b6 0x316e2968a5092e7 0x126a654c48907e5)) (q (w 0x179c29e4cab8bee 0x32b623d84968a7b 0x44e0898005022d 0x143c288805b0695) (w 0x27de0e189f6822f 0x1032552c5b11549 0x11f452c440d8be6 0x1fde16687f688fb))))) (q (q (q (q (w 0x29e24e7c483139d 0x11fc3044a59859e 0x24062fa89008c13 0x2efa4c3c45b130d) (w 0x144924a798016 0x2efe2d68c4c924b 0x27e223fc47f1945 0x17cc56b49f9890a)) (q (w 0x29ae0498a6a95af 0x316a550c58b1541 0x120c5554c5b8b5e 0x14f62ed853c8907) (w 0x302a506c52f1419 0x8445b84aab982a 0x19ec43a82db05ae 0x126c0d281a30cae))) (q (q (w 0x23420b85eb0bbe 0xa4c5fc80810c62 0xb408a4b718596 0x224c16d820b10ea) (w 0x63c0c680c905b6 0x68c56b4ca397f2 0x2e6c161867b0e02 0x18c42f5887505ae)) (q (w 0xb2c1088bfd042e 0x18c437d8b4f0526 0x105c2f582170432 0x2dc41498ca30596) (w 0xd8a5a7c2cb0de2 0x2c16080d70292 0x26401a803681af 0x1bcc35b86e70136)))) (q (q (q (w 0x67c05b8243041e 0x8445fe80d70cf6 0xa4c10b863117f2 0x2fe43f4806b0596) (w 0x2e7c37b40358526 0xc244a186fd106a 0xfdc60a80670696 0x313c12986ed1362)) (q (w 0x1bbc16b810d005a 0x17ac1608b4b0296 0x86410b86f5082e 0xd9c165821117fa) (w 0x2fe40c780e5031a 0x2f3c0ac40378526 0x63c0c683ef0133 0xd4601803717f2))) (q (q (w 0xb2c1498b4f0cae 0xdc55086ec806f 0xa4c32b80351806 0xb0404c40358596) (w 0xa244ac82d707de 0x63c165821117fa 0xa4c5fc87e9031a 0x37c2328c9e806f)) (q (w 0xb41c2885702b2 0x4545e789b1060a 0x105c2f583ef07ee 0x8445fe82170dea) (w 0x1fa40c682cb1332 0xa4c5fc818f01ca 0xc5450b4037806e 0x4346008af700ae))))))) (q (q (q (q (q (q (w 0x6343f480370dda 0xd43758825031e 0xa4c5fc8b4f0596 0x1bac5478448806b) (w 0x2bdc1e083c708b2 0x301418286ef026e 0x2ba407b83f507ee 0x19ec095870101ca)) (q (w 0xb0412b82c30dda 0xb5c2148435007e 0xd443a8c331812 0x179410b821117fa) (w 0x1bcc35b84170bd6 0xa4c5fc8b4f0596 0xde1e0833c806b 0x105c07283f51816))) (q (q (w 0xc2c18386f30d6e 0xdcc1b88c03016e 0x20942f485eb00d6 0xb6c44986ed1946) (w 0xb2c1498bf9006a 0xdc22b89bc8133 0x52433d86ef067a 0xc2c05b80990316)) (q (w 0x1bb41b98371060e 0x224c03588251806 0x17a401a82db1946 0x2fe437986b70bd6) (w 0x23ea01ac2cb0526 0x261c25240378006 0x1bec1cc86f1094e 0x82c10b82190c62)))) (q (q (q (w 0x2661c486f51332 0x26e10b82191755 0x2fe404c86eb0416 0x26601a82cb0526) (w 0xa4c01a809b1945 0x136c5ce40df8596 0x2ebc0c6420f8062 0x1bac1c28031031e)) (q (w 0xa4c5fc809901be 0x26601a83890596 0x153c06fc1e717f5 0xe3c37d82db133e) (w 0x2094040809b0c62 0x1bd401a83890132 0xd6165829317f2 0x142c04cc05b03ed))) (q (q (w 0x90e43c82068137 0xc1e13f827b17f5 0x21ea1b1c2f7121d 0x177c24943c18566) (w 0x131408b48358bd6 0x2a8626088fb85fe 0x2d3e26184c50a95 0x2fea5b8c3091951)) (q (w 0x2ea45cfcb4f133e 0x16241204ba9806a 0x906002802704e2 0x2c521b1c36309f1) (w 0xc246214bab8292 0x301663a88b6975f 0x16c2fe4c3394d6 0x327e2c180349887))))) (q (q (q (q (w 0xd2651c0571519 0x1ff43554ca98b1a 0xb342ef86af0d66 0x2ea664f8ba9082e) (w 0x43c1fb83090d89 0x1ff264fc0e5020e 0x32be13984170bbe 0x24c18388fb03ed)) (q (w 0x1b0416d82731752 0xa4c105820712aa 0x280a47dcca9006a 0x214c2524a038bd6) (w 0x32c60438be69753 0xd447d826b05b5 0xf7c1dd84a091f7 0x1a8a659c2f905fa))) (q (q (w 0x3fc0c54cb58b1e 0x32e616885d0996f 0x2f0265dc081031d 0x228265ec1070216) (w 0x24c4f6805b1112 0x32f40c7488992f6 0x24c01a8889197f 0x23ec10b862d1332)) (q (w 0xe2c10b8639059a 0x22261c488fb0732 0x33060498999197d 0x63c3f4810b0029) (w 0x1fa408586c49987 0x1d3a662ccc1031e 0x25b2663c63f071e 0x21c0c7818d04de)))) (q (q (q (w 0xe3c662496d806a 0x273c31e4cc39986 0x18ec32186490612 0x9ec13849cf871e) (w 0x41c58a8011019e 0x8044e787510d8a 0x105c6608cc3011a 0xd42c785890b1a)) (q (w 0x23ec108821712da 0x273e1e28ca492db 0x13441c24ca58bca 0x8b413881c50402) (w 0x305c13d83890bd2 0x18b41c786a10422 0x1acc27488fb042e 0xd42c686ab0b06))) (q (q (w 0x182a116c2cd12da 0x174a268c0910116 0x19d41618cc388d6 0x28e409e85631242) (w 0xe0c19d86a5194a 0x305c1c4841709a2 0x18b41c786a10422 0x222435388fb042e)) (q (w 0x1624358858d0d56 0x163c35185830d66 0x2226166896d006a 0x8b40728c150d49) (w 0x163c35886a31112 0x25b401a84170b12 0x24449c422d859a 0x24e616182d69113)))))) (q (q (q (q (q (w 0x1ac43598a391242 0x16342c485830d56 0xb341088c1704f6 0x25b647d8035082e) (w 0x255c3c58b0b0f1d 0xb2c20b85df0f96 0xd42c185890b1a 0x7fc0f98cbe8597)) (q (w 0x315a3e5c6c117d6 0x124a137c18f04de 0xb5c16182cb11c2 0x8b420b85eb0bbe) (w 0xba4287422d972e 0x9c2165c6c10f96 0x2340498201193e 0xd420b85eb010e))) (q (q (w 0x26c429547cb91f6 0x63c13780ff0596 0x9c2137c58f0b06 0x8043e5860f020e) (w 0x92c1378087011a 0xa4c11682d70586 0x16344b6853b11f6 0x445e04107806a)) (q (w 0x70c5f9800d0403 0x1f2c307422d8422 0x344fb8011045a 0xd42c6896d17e6) (w 0x9be47d8211020e 0x11343448a130ee9 0x159443e88631402 0x1e4c3cf87a11472)))) (q (q (q (w 0x17ac10886c704de 0x16242c688fb082e 0x41c01a858f0b06 0x34008860e820f) (w 0x189a137c21117e6 0x105c2ef860f0ffa 0x311c13985830b1a 0xd4083826b04da)) (q (w 0x41c1368c0712da 0x9ba135c96d006a 0x32bc136c79304f6 0xd447d858d020e) (w 0x1e8413d80108597 0x41c0ef826b0596 0x41e47d80350b06 0x1c00680110c4d))) (q (q (w 0x9ec141826b8f42 0xd242fe42cb83be 0x15943b7452b8006 0x330401a47cb8ed6) (w 0x1642c785fc8ffb 0x24c65487fd0006 0x1ff6049818d006a 0x1da43bd8a350f6d)) (q (w 0x1e9c20b858f0b12 0x8643fe87571952 0x258c01a88fb020e 0xd616688fb020e) (w 0x3142083c3ff06fd 0xc1c16d42cd8836 0x1a6c10c8b4f002e 0xac44514417806a))))) (q (q (q (q (w 0xb6c18383cc8ffb 0x105e20b8219169e 0x2fea47dc0510129 0xde42874957856a) (w 0x116443d49638a9a 0x2c2e234898092db 0xc1a53ec45914f9 0x15943d143078982)) (q (w 0x2fc2603c7a10f3e 0x44313883f0aca 0x311e6038007001a 0x6d2628c00502ad) (w 0x1304003800d0022 0x327e11589f698af 0x156a652c011035d 0x15943db4ca9895a))) (q (q (w 0x11643bf4caf8f76 0x11643be4cbf8d26 0x159437f4cc18d22 0x1ac2664c6fd198b) (w 0x84416a4ccb9242 0x1640ab4ccd851a 0x3052667cba5055a 0x291c3764cd181d6)) (q (w 0x2b84173837e948f 0x2c260488b0895c3 0x2b32669c1f11825 0x335617682e905e6) (w 0x2b9266bc01717f1 0x305a572c5eb0bbe 0xb5c16d82b5043a 0x332a66cc1a30c5a)))) (q (q (q (w 0x1ab2665c5890b06 0xac449b4cdb8aea 0x2a1e54386ac99bb 0x17a42f288d10a01) (w 0x140635a86ad0a36 0x234613f827b182d 0x337e01a80170d35 0x105465a48d191a2)) (q (w 0x105460a4cb58ca2 0x3074586857699c3 0x3c30545778a4e 0x8141034b0d8012) (w 0x336e5f58cda983b 0x305a671c58319bd 0x1ac44b686b5057a 0x19d435285890392))) (q (w 0xac4064814f04e2 0x1acc4688ba5055e 0x1a6c66f823519c6 0xadc34d4ce5806a) (w 0x25b43524ce7806a 0xac467186b30d6a 0x19d466f85890d62 0xce399ce)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,12550848575),(26,516155),(27,102265051635847),(32,93469830946951),(39,112163810410637),(46,3579064714900315496473),(47,8412728724089973784721),(62,11812397191),(76,128656485073067),(77,130305752514731),(84,8117508747569197695121),(93,3984978655114472972330),(107,815238954265763984),(111,1049464069919506608),(131,977399330599723210),(135,824246153117778006),(137,963870386419859607),(139,1062978719843991756),(148,5829873742162616893457),(177,121508115734677),(180,121508719665298),(196,716158662482223246),(212,1342130966025822218),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(219,262473513392650549699564290058),(220,873791246241448070),(221,873797843311214726),(225,13087703208),(227,1324114368224616454),(233,1035927981128999046),(246,174245177351909003295848051172846326054978),(251,128655344099466),(256,68915929865474763698290822),(258,1085466478122352670),(263,128106460790951),(276,11289920815357093109778),(278,125356406612110),(281,119309226336310),(284,71031328720402176262225950),(285,102266796662930),(286,1089973376620331187),(287,8929070911221921120426),(288,57128607994349596349423751),(289,128655344140454),(290,1026924630164873355),(302,38690090862208706373115943),(304,4243030392569445408806),(308,837771247530205330),(309,136351522816120),(310,1035929631403155558),(311,1035953270701826150),(316,8412566580757882339498),(339,8412557568058988847247),(355,1139544860908757149),(357,101717107941496),(358,4464634536725028732953),(375,846779545692643467),(387,124806986391728),(392,936862535436583047),(397,963883583378350214),(398,1035941177416278150),(399,69521130771167260737863874),(414,2028466290842674116885172300431366),(418,12175328513094859710474),(421,113263389532298),(422,128656552321162),(433,76171477288263968129597608),(436,96768365830279),(465,9298244509316563935374),(474,72846193301957052991029393),(480,4612231017210392829981),(484,12470404365078758055954),(485,12470512453668838203410),(486,12214329375),(487,117661972979858),(488,133055135768722),(489,133055269986450),(502,139104328573109),(509,9298244508215709925542),(515,896316391606640786),(518,563003285574426704),(523,16174530623),(526,138553297805468),(528,1085495618804785294),(529,68916704763853643288092819),(533,16711549081),(546,56221765636780341953028118),(547,127005405331591),(557,1026942225639678146),(570,138553499295900),(571,4169401061505165950993),(574,436896998114123801),(575,549501283456376894),(576,436879402505281550),(577,517964540790104138),(581,3210012709596625575950),(586,29319919523416564853637149),(590,4464548965584470278169),(599,106994436563929452900040786),(600,194621209395299),(601,1094503917571096746),(602,15100256345),(603,1859799),(604,16242262243),(605,125903880405126),(614,508963939410526278),(616,932331994083352606),(618,102815008792718),(619,114363102445727),(624,133056142303399),(625,109413622153383),(634,1117024664621465768),(635,1080992019110232232),(636,1117020816129196200),(637,1117024664621220008),(639,21270183535851543102898591488895836242),(640,5111766453827225198434244408721438),(641,12617867407),(657,9335169527061703000269),(658,16980074672),(659,1139544862251368636),(660,138554371817693),(661,8671005660219421343883),(668,14352071353534306369614),(670,2535603294400293739227754827317336),(684,4501528034769931788338),(692,12416393270),(696,5132066196407620016681475903127746),(698,4612208498113751015484),(699,76473708765688922161774772),(700,134706416558269),(701,9335133493863080468661),(720,113813011087499),(722,16711549097),(723,132502560841870),(738,9003105606939358675090),(739,1835103),(741,554645197788273402609268301841),(743,5132063721132041249219137427275970),(765,14351864145614343323654),(766,8486466158039661658246),(767,14942159955973048975366),(768,2711851),(769,129207784546474),(770,80273610948675),(772,508960090381475872),(773,711649014735487006),(774,11326598117525976858630),(775,1035908187906162790),(776,2028448957264014187361744988487686),(777,4612181467718820020255),(778,15052993570294320398402),(779,136901748301977),(781,1089951383434608754),(784,1080944184179867760),(785,8892357587952868163778),(786,702641815480746012),(787,1116972981198831736),(791,15705358563),(810,684627416971264024),(828,1053922586415644778),(843,2040035),(860,56523997397983206578798646),(862,102266662355002),(864,1859767),(865,130307833077937),(866,927821796849270862),(867,117659825143894),(869,761188061149233288),(870,76473265980763713637466300),(871,139100771786905),(873,391843406298734618),(875,508960089509019662),(877,414381198463688735),(879,1090000867430719627),(880,391845605254864921),(881,138550546071676),(953,8265100726655300206736),(993,126457662546031),(994,60480119693379),(995,596758131887771846590951170242),(996,113813011112078),(997,9298249001915302977622),(998,28413114347620815381717014),(999,9150666047626010296409),(1000,129206509478033),(1001,8264979067335235330075),(1002,778327),(1003,4722911482203815600216),(1004,1035930175721955355),(1005,8855148803293056737310),(1006,4722915984153504366654),(1007,15839617219),(1008,1026940026280878283),(1009,119311374639250),(1010,129205166981262),(1011,1080949679992873053),(1012,10671513742),(1013,1058439931279917086),(1014,87421443227783),(1015,138549069307934),(1016,15704998011),(1017,131956831281259),(1018,1044962122311188519),(1019,409860003831472142),(1020,3579024168757156331537),(1021,8965991420966902775942),(1022,16174743613),(1023,4612231016111619637304),(1024,4612231017210728341529),(1025,837771247731761298),(1026,1139543212648366288),(1027,1085497268139466959),(1028,1139543212648317130),(1029,563003285842886688),(1030,1121520012542247048),(1031,123709018415257),(1032,1974456),(1033,132506252411087),(1034,1139513522008596634),(1035,118208171548814),(1036,118208171557017),(1037,716157013415608374),(1038,716157013415608398),(1039,13892837530),(1040,963850593868234838),(1041,8302003194510626160776),(1042,819742552953045046),(1043,6715330995444975190070),(1044,851267201528725534),(1045,125909182128248),(1046,16174743721),(1047,132506252411081),(1048,14362591327),(1049,851272699154243614),(1050,436899747296051263),(1051,138550948356154),(1052,80273610948698),(1053,118210050646163),(1054,138552827412575),(1055,1134987379708313724),(1056,1008886590141939808),(1057,837749804301860922),(1058,1135009373028253852),(1059,9335079445721628926146),(1060,1040449725382910154),(1061,9335174022963675128002),(1062,9335079445721024839833),(1063,9335079445721964413122),(1064,14362075215),(1065,1026942225639629000),(1066,9298248997517256466510),(1067,8412728724089973891266),(1068,117659958763574),(1069,15369683039),(1070,64080595611984007657504902),(1071,1085491220020134095),(1072,129207784136843),(1073,16980418780),(1074,819735405792378934),(1075,824246153252077704),(1076,9150593984536427307062),(1077,963874235985084474),(1078,8302030238648714092574),(1079,113810125045899),(1080,113812004135051),(1081,139100771524732),(1082,12416393279),(1083,113811266027679),(1084,1053944579198640294),(1085,563016481593065532),(1086,138550546145404),(1087,14315123807345938333762),(1088,1035927981263085710),(1089,16980418748),(1090,837771247597330490),(1091,1080977170870689822),(1092,114363102060679),(1093,10671571083),(1094,87421510426771),(1095,102815008759955),(1096,139100771729562),(1097,118209916428351),(1098,842260551895662682),(1099,129205167063206),(1100,87421510402187),(1101,102815008735371),(1102,129207784038539),(1103,129758144315579),(1104,113810125045910),(1105,16174776504),(1106,716155913232826392),(1107,68010231755555856700014646),(1108,1134993976173994014),(1109,36876480672772091640733722),(1110,138555109933185),(1111,136355549806721),(1112,123157383282784),(1113,123708951339167),(1114,1135039057694302232),(1115,1035945575462789254),(1116,68917073707744516361486534),(1117,131956831969391),(1118,123708951339206),(1119,995414277253963912),(1120,1013410532143865992),(1121,954867036932235413),(1122,1080992564033478686),(1123,127005875323022),(1124,1035941174596984862),(1125,1053955573106466846),(1126,136350046027871),(1127,1035945575864721494),(1128,101715429285918),(1129,102816149520523),(1130,74962293209726508034556072),(1131,131957099716711),(1132,8486340030308973068315),(1133,102816619602090),(1134,132505715417264),(1135,396364600662482975),(1136,138553498763357),(1137,138554573168849),(1138,1080987070167130256),(1139,1103485275215413400),(1140,1013422628717961364),(1141,1040445877024571527),(1142,128655344214185),(1143,36876480528639309231087642),(1144,4612231017210795778098),(1145,4280162597888548659250),(1146,1139543212648317098),(1147,139100771778736),(1148,9298244509315087335593),(1149,7600770212331275804806),(1150,118761685803158),(1151,409860003831472150),(1152,4612231017211802509404),(1153,4280162592940209168439),(1154,102815008735379),(1155,1135011022429954204),(1156,1139543212648267957),(1157,1117027414004408500),(1158,131949046661206),(1159,138554371817676),(1160,7651246166),(1161,4464621029226829250616),(1162,102816753819802),(1163,963872037163901014),(1164,129205167063182),(1165,113810125037703),(1166,136353267253343),(1167,8892375592454631850127),(1168,9298275992726473170974),(1169,752161617823416390),(1170,6789163014883785252999),(1171,977373487780929670),(1172,13892837526),(1173,8053899350),(1174,16711041110),(1175,8053997654),(1176,544965794837291033),(1177,7651115062),(1178,38690238436167345779466269),(1179,563012083009683516),(1180,16980050101),(1181,4612235524110098776114),(1182,4464503913093844484121),(1183,6309335946452093329434),(1184,53197975487833860626407450),(1185,1053944578527314058),(1186,265742617940377622),(1187,36876480744837932821069866),(1188,9298244482926741102748),(1189,16242229475),(1190,38690238463189494440665117),(1191,4722911482202137485337),(1192,8892357580805304344770),(1193,113810125013127),(1194,11812520075),(1195,1026924631440097448),(1196,16710811702),(1197,4501523521823851372599),(1198,4243165518152532975642),(1199,15101239507),(1200,4243030392569445408790),(1201,72846488553454369823391887),(1202,1139531664621740211),(1203,11409891470),(1204,391843957598208031),(1205,1049409090042396728),(1206,4612231017210325729309),(1207,1053944578527420558),(1208,139104597278907),(1209,481935193277063182),(1210,1040449725315760270),(1211,11812552719),(1212,8412710712439907877058),(1213,114363102478495),(1214,74962293209726508034818248),(1215,9039931536143424225474),(1216,8412728726839155589314),(1217,1085497267669557424),(1218,9187505493132019597506),(1219,8412710712440109154446),(1220,4612235524110098907218),(1221,8412728725739174199490),(1222,138548934877277),(1223,71633577741666679998275676),(1224,1049399193229639718),(1225,129203757498507),(1226,113813011087519),(1227,1085491219147604166),(1228,13893132447),(1229,963850593868234847),(1230,15369617503),(1231,1482928),(1232,995412079573180603),(1233,927821796849270879),(1234,1116996073896181912),(1235,8892357587952331268290),(1236,87421510361227),(1237,113261912252470),(1238,113259898986520),(1239,15101264077),(1240,1117016417008984216),(1241,14362984543),(1242,87421577486478),(1243,1094477526070542490),(1244,15101296841),(1245,1974329),(1246,3468402267056396263453),(1247,4612194985664729038907),(1248,963856087936098331),(1249,117657945497624),(1250,131955757547615),(1251,131949650640955),(1252,11409694862),(1253,3210012709596625584153),(1254,123709823754385),(1255,4501523517975896342554),(1256,3948067152569081397327),(1257,132506990739625),(1258,4722884455657577889854),(1259,3468253615829677195286),(1260,129203757637771),(1261,5111781311226121239412233716990152),(1262,8412728726838417309849),(1263,134702725243050),(1264,2914864804417272758289),(1265,28412044422938897871511574),(1266,3468253615829677219862),(1267,4464621029226963206169),(1268,5756068777307792465944),(1269,563003285842771994),(1270,114363102093451),(1271,900821639964467334),(1272,936862535235395729),(1273,436896997308817433),(1274,28412671625748202878320657),(1275,125356406628520),(1276,576519582283063358),(1277,1139544862318485692),(1278,1085489020191482032),(1279,87420973473808),(1280,16980050077),(1281,3800425643785434161174),(1282,129205234262170),(1283,38690238350587407785787421),(1284,12550865053),(1285,8855378519866314317967),(1286,544997684231815238),(1287,55919313100224310939861132),(1288,7711315536895518933024),(1289,34760085716187645504610333),(1290,139104597278901),(1291,1035927981263011974),(1292,4722911475605067718681),(1293,4722929493302515032126),(1294,36875595084923771172569119),(1295,4612095880082298912797),(1296,9335079445721628868802),(1297,114363102478471),(1298,833236307928842344),(1299,4722911482202070376473),(1300,8634008583232654786698),(1301,15637807273),(1302,16174940329),(1303,109412078436487),(1304,16712081577),(1305,36875705900513246224801823),(1306,4243215057748501389391),(1307,130307229155533),(1308,544999334170386520),(1309,38689205319407381657133081),(1310,28412044404923949471973401),(1311,71032878368518053767520450),(1312,4766935778193287541307972288839874),(1313,316950433158321369041252646929),(1314,3468402267055859392541),(1315,9150548930945954291766),(1316,1139544312227045589),(1317,15101239504),(1318,102816283861146),(1319,102816283877533),(1320,4612235519711716819006),(1321,10671538315),(1322,436897548205604886),(1323,139104932823221),(1324,391843406298734606),(1325,990894733030301844),(1326,3357699264821437128733),(1327,626472622171585122908373622984),(1328,10671472667),(1329,8634116676221453066444),(1330,1053956675907190982),(1331,9298244509318241714380),(1332,990879339733221515),(1333,1053956125547028618),(1334,66498742214450520209424524),(1335,123708816728209),(1336,28412044296836458702094353),(1337,12507189738243388162054),(1338,508960090113040416),(1339,3357699268669660700697),(1340,1089973926375932043),(1341,2914864803867382726673),(1342,4612203982418153283610),(1343,4722911482203211227161),(1344,1540153),(1345,86869673861150),(1346,579425459516329135913662243016),(1347,1053929179525505054),(1348,1139544860908806301),(1349,4722915984152900263998),(1350,873795096142897298),(1351,2028466291749552967052931537059858),(1352,87421241925767),(1353,4612231017211802476632),(1354,4722884457307113766974),(1355,113813011087375),(1356,3210012709046534217745),(1357,38690238463189494776291388),(1358,1908905),(1359,4501528034770401583191),(1360,15772459214),(1361,9335151511563212128460),(1362,562999986703556637),(1363,1117024664621359272),(1364,1062978719844114637),(1365,56221765744885428398841878),(1366,12617965721),(1367,9335079443521531822237),(1368,9335169527061367455961),(1369,711637467111596062),(1370,8892393618398818992328),(1371,16174776465),(1372,132506990485703),(1373,132506990485680),(1374,1094504467595583690),(1375,396364601467789343),(1376,139100771664026),(1377,73450951463264434129584322),(1378,1089975025887764626),(1379,8929066404872709161106),(1380,1139543211440201929),(1381,4464621029226963197977),(1382,9298240006267967471818),(1383,8892357587952868188354),(1384,1139543212648308937),(1385,65289816507438526236926088),(1386,123708951314577),(1387,4612122919273658318877),(1388,16174743697),(1389,9298240006267967611082),(1390,1085496717980852429),(1391,626470506330048875623198916802),(1392,8486479672687237652682),(1393,38689205319407381120262161),(1394,4169401060403976577041),(1395,127006949064846),(1396,716156463526002742),(1397,1058460275534053515),(1398,9298244509318241714379),(1399,1058460275534569670),(1400,76473450479740094625972418),(1401,1117015867454570701),(1402,136901412306998),(1403,113812742332555),(1404,3357699267022003896351),(1405,8634044614779057307849),(1406,5111781311226121239412233716981960),(1407,132506990731433),(1408,1094477525197996179),(1409,129207784521837),(1410,806211411226935378),(1411,7379494858986439647366),(1412,127007486197895),(1413,68917073748281861346967709),(1414,107212988104734),(1415,4243174525351855054870),(1416,4243161012903637934105),(1417,8412728728488221728962),(1418,100615985512595),(1419,37783396492984789552783385),(1420,815237854552817804),(1421,138553566240924),(1422,8634053621978312048841),(1423,1135009371282956318),(1424,4243165518152532975645),(1425,9335174022963675136194),(1426,27505977261037230997348369),(1427,9335079445721091997890),(1428,1139544311153000629),(1429,1139544312226742453),(1430,596757225045801650684908077250),(1431,517946396431925270),(1432,75264044999737504878420162),(1433,16443211957),(1434,316950433158321369037293199377),(1435,8375366807148838051878),(1436,66498926812511039862808716),(1437,8892357587951592947865),(1438,113810125013137),(1439,118208171581587),(1440,7969844721339317035158),(1441,9150422813659485626426),(1442,100063947743286),(1443,1053942376617959478),(1444,129758144315531),(1445,6715331001493094449206),(1446,1117024664621293736),(1447,16175112368),(1448,6715330993793694294070),(1449,941344690761965702),(1450,38689205319406831364472861),(1451,129205167079578),(1452,4612231007314720849945),(1453,11141259406),(1454,124807925784691),(1455,11812323371),(1456,1117015863091470423),(1457,819723858168487990),(1458,4722803379867624931353),(1459,1058448728715903115),(1460,837769594638655542),(1461,123615100291544634567647238),(1462,8412728729037172129949),(1463,102816485294234),(1464,463919145969926223),(1465,6715330993792620306486),(1466,16175014089),(1467,846779545692659851),(1468,1094478076094881962),(1469,16175136976),(1470,4169401061505165942801),(1471,132502292406414),(1472,100067639099446),(1473,6899902026121131114550),(1474,16174629030),(1475,1058470171071824010),(1476,111611101757579),(1477,119311441322126),(1478,123709823770769),(1479,11812544665),(1480,11342651537),(1481,12617949337),(1482,12147990681),(1483,12349513885),(1484,819708464468508697),(1485,851280396406726710),(1486,1049465169229701254),(1487,16174678184),(1488,127005405561001),(1489,1117015867252736089),(1490,103366643761299),(1491,66498447057536491931697290),(1492,8412728726838685819080),(1493,100615985537171),(1494,36876185524866912287842330),(1495,279807698138988009812704501774),(1496,3357586662186302021646),(1497,139104597409853),(1498,6309335972843526832202),(1499,7158183480144260448407),(1500,67707778714526292569571424),(1501,873796744135131270),(1502,70730646787499309766131846),(1503,4612231017211601076286),(1504,873778601589293190),(1505,1499305),(1506,1135009373095329948),(1507,1080981022584717456),(1508,118208171458695),(1509,48060409819999336426815512),(1510,8855446083207178027152),(1511,963870386017198219),(1512,68917073748277462763585693),(1513,68917073748281311054282909),(1514,102815008792726),(1515,1040445877024710791),(1516,3579091738697908314141),(1517,8412728721340187795601),(1518,8855274911783164182555),(1519,963870935705796703),(1520,1135040155125456986),(1521,9187505490382569357407),(1522,1049465171377447046),(1523,87421711663243),(1524,64685169202236523451367563),(1525,1135039063265132714),(1526,102262634922038),(1527,133052786163728),(1528,1089970077145645170),(1529,125356406612103),(1530,1089970077749624946),(1531,8412589094907325849746),(1532,102266796490815),(1533,125356406603944),(1534,837769598330011711),(1535,1026919682362458202),(1536,6863008530825745580095),(1537,837769596048105535),(1538,579425459516324627911827079302),(1539,1135043461781430389),(1540,10671562887),(1541,102266795933759),(1542,8634085116382599127127),(1543,38690238458685343916318749),(1544,133055739748507),(1545,873801694353686698),(1546,517963990832963606),(1547,98967322083358),(1548,569500175364061186509813252126),(1549,8929233021562488823895),(1550,8892141384930560294942),(1551,34156102417216049057505294),(1552,1135039612953886896),(1553,842260551761551502),(1554,873797844183695503),(1555,38689205319407381053177873),(1556,136901614092318),(1557,102816753819818),(1558,1035929631335964806),(1559,12416532649),(1560,824257699063775262),(1561,579425459516324605921594523782),(1562,87421510402183),(1563,8486335539904827965599),(1564,1080977166776803345),(1565,9298248963432396005392),(1566,8264857502583775559738),(1567,96768164618375),(1568,72846340947976033335263408),(1569,69521130766643865874161798),(1570,5030641769895663112414069523923122),(1571,9298276038910189830261),(1572,837763549405339794),(1573,8264979100320718872634),(1574,4612235524109763330110),(1575,136904499994759),(1576,711654513434509447),(1577,118209983070266),(1578,1139543212648366256),(1579,15235186856),(1580,8486322014260860928139),(1581,563012083009699902),(1582,977351496004698168),(1583,103366643671179),(1584,1135030815652741276),(1585,6493956555211755569288),(1586,100615918125086),(1587,12550865077),(1588,127004197142558),(1589,128104917180558),(1590,15637749902),(1591,6789199049178161004692),(1592,842274296663621662),(1593,102815008669835),(1594,1053956125748215946),(1595,102816686669981),(1596,9298280541963685331113),(1597,16711647385),(1598,819754099503513663),(1599,102815008710798),(1600,1058470171071963274),(1601,91819892392071),(1602,1058448727440736391),(1603,129207784521915),(1604,102816149659787),(1605,6161928673233353097294),(1606,7158183480143924879494),(1607,1085467577835462710),(1608,8855364996965891448886),(1609,819754100107386934),(1610,68917073743778261719703746),(1611,900812294585450633),(1612,37783433147766762685849629),(1613,7969822201690302128264),(1614,87421443252359),(1615,1026923531660058792),(1616,4612235521361185701980),(1617,873795095136190603),(1618,68915929865474765376012422),(1619,4722803382617142591520),(1620,4501523526773063172146),(1621,4464548966684519170080),(1622,4722803382617142657056),(1623,9298249016208954138736),(1624,10671595659),(1625,72543851184605551442641040),(1626,6752219983289825042462),(1627,100615985512601),(1628,1139544861982531761),(1629,10671538321),(1630,7158160946752423837834),(1631,1116978477884440669),(1632,1089956880120168541),(1633,1139544861244358813),(1634,9150404784419448447030),(1635,8265069165717538734161),(1636,9150675031733708955702),(1637,1135007722015465502),(1638,16711647401),(1639,7490224873471770607772),(1640,4243161012903638130713),(1641,1058452577677959344),(1642,138554573152451),(1643,12215107647),(1644,56524071180425108685832221),(1645,343044507280425036443085346884538459455518),(1646,851249056633938012),(1647,100066161844254),(1648,4464630029828476837910),(1649,1135011020549906462),(1650,765698807937097758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577934,get4 s2577934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6c67182bd1861 0x23ea618ccdf006a 0x305c10984d1004e 0x1a6c15e8a8d041a) (w 0x2c366728b0d006a 0x332c20b8cdb0d5d 0x30c41388b0d0d6a 0xac466f88d10d82)) (q (w 0x2c3601a869b055e 0x84c3508baf0c59 0x1aac351806b09a2 0x16342c7820d040e) (w 0x327c0e48c1d0d5e 0x33942f585e90d52 0x1a6c5868cdf0456 0x15d435745eb806a))) (q (q (w 0x15d62b282b1082e 0x17ac586c8d105ad 0xd8e1b18c208bd7 0xb6a5d7c58919bd) (w 0x2c3415a8c1703ae 0x2c3646880350d36 0x3e4618ccb51471 0x163435584170d5e)) (q (w 0x337c2c189210d66 0x182c0818c3081f3 0x1abc15c892101f2 0x9c45d786b1082e) (w 0x163435580350d36 0x234458685830d66 0x3e646882d719be 0x1a6c07c829f05ad)))) (q (q (q (w 0x3e62f588d1006a 0x1ad42c485750d61 0x15c66f82ab0572 0x1a6c07c81f50d5a) (w 0x1aaa2bac5eb006a 0x7ac2c685770a02 0x3e40fa84170d5e 0xa7c66f822b046e)) (q (w 0x15d401a869b0bd6 0x3e666f8c650b26 0x260a0fac4151471 0x2a4c357422b843e) (w 0x105e43d86b2846f 0x1fac280c2111741 0xa2c3284575918a 0xadc33a81a119b2))) (q (q (w 0x1aaa2f5c2b5182e 0x1abc2ba88d18a5e 0x1ab40f88c1c8aeb 0x77427786ab0a66) (w 0x774508854e83bb 0xa4c2f58575043e 0x17cc2e382b5182e 0xae435a86a708c2)) (q (w 0x1a920eec2b70cea 0x17cc2e380f91436 0x1a9c0ee82b90d6a 0x128c0f088be83bb) (w 0x7c4280457585b6 0x30ac6178c568bd7 0x284615e82aa9307 0x2c3601a80170cb1))))) (q (q (q (q (w 0x214c243897b0ca1 0x198c4d689c3084a 0x270a5d7c49f0cce 0xac443d4c1d8b16) (w 0x319625385c69863 0x19ba5d7c5c7175e 0x32d643d8c9f8b0e 0x9cc2cc8565193d)) (q (w 0x177465a82b105ae 0x19cc2c0867109d2 0xe94427866d1386 0x30743348baf0742) (w 0x171c226865d0cce 0x4345e54baf935a 0x14c44524bcb87de 0x340088654914b))) (q (q (w 0x307633380070cce 0x4400680070cf1 0x1c0d84c9f8f2e 0x1c3624cb58022) (w 0x332e3a88011001a 0x1a1266cc0350535 0x5fc3fb8cdb8272 0x6bc0d88b8499bf)) (q (w 0x2e1616181af8386 0x1c671c219169d 0x4aa672c2d70586 0xfc21d8af70232) (w 0x1524110849f0772 0x218c45b80e30b56 0xc0426184c5169e 0x3417d84c705fe)))) (q (q (q (w 0x16042bf82c5170a 0x339416b82c30b06 0x152424f847281c7 0x130c26288630b56) (w 0x4426382ff0602 0xb5c16182c501c6 0x1c3424a870a81c7 0x23ba21dc5c70cfa)) (q (w 0x51c66d44958b72 0x38e51880e2916f 0x340088007035d 0x38c1468289098a) (w 0x6bc65c854a835f 0x38e07185a30b3e 0x17420d7c2b90551 0x2d3c5fd459f8572))) (q (q (w 0x16e42da87148b47 0x3d4073866091df 0x32e62fb8498970b 0x189442084551071) (w 0x336e0068011000e 0x339631281a30029 0x339e0d181a10c51 0x5d40b8804d00cd)) (q (w 0x98601a826099d3 0xa4675c1f70411 0x51c33a4ced8006 0x121c3504cef827a) (w 0x4ec33e4cf1890a 0x195c07486ec99e7 0x66c31f4cf5970a 0x3400a4cf78332)))))) (q (q (q (q (q (w 0x17dc2e3849299f3 0x183a67dc48f0836 0x1e4c0068011000e 0x2fc60088bf099fb) (w 0x123c383838d0875 0x10ee33e86330346 0x26fa67fc3a90a9d 0xd414c49bf806a)) (q (w 0xce18280328533 0x6c2680c0270315 0x11c2681c0fb020a 0x1960b8816d00ca) (w 0xfa682c0350bd9 0x2772051c3330146 0x1d8c34184690e4a 0x85c16c4d078852))) (q (q (w 0xd400b87069a13 0x34361f2843c9a17 0xdca2d3c0810b4d 0x129a687c3090a6e) (w 0xc42688c4d70652 0x5f2188c857011e 0x345601a8d1399ea 0x208268bc06b0fed)) (q (w 0x62a68cc18d0296 0x346e0a68bb7976e 0x223268ec14f1041 0x1fc4754d1f8292) (w 0x3486040818c80ff 0x822691c1470ebd 0x115465c4d2583e6 0x234e03c88d29973)))) (q (q (q (w 0x1d2a693c2b105a5 0x52c4d44a8b9516 0x34ae15b8d1a9a53 0x1d7a696c2150d8d) (w 0x129a50ec035143a 0x119402f4d2f874e 0x34ce2538d318946 0x1a8a69aca6f13ba)) (q (w 0x4dc4504a1d943a 0x220409b893e9a6f 0x34e601a818f031a 0x62269dc0571041) (w 0x26cc2f6418981ee 0x34fe07289609a7b 0x324104807d1a75 0x51c68b89409a77))) (q (q (w 0x86438485b3006a 0x244429787690ebe 0xb6268bc6a30aa6 0x14bc3b48d418432) (w 0x345c15885531222 0xd4626892e9a2f 0x350e41885530b66 0x5fc14d806b16bd)) (q (w 0xa2c363429b806a 0x35165ca82db16bf 0x2e826a3c1d90d8d 0x33a243cc1cd10f2) (w 0x1ac0bd4d4984a6 0x250601a894082f7 0x25026a5c1c5040d 0x345c6a1417b82f6))))) (q (q (q (q (w 0x169436349418e12 0x350e48382da9a2f 0x16cc50e4d4d9a8a 0x353e10886c6943b) (w 0x34546a2cd45172a 0x51c50e82b30d06 0x89c351875f1062 0x2876384876b0dda)) (q (w 0xb626a8c2c10d8d 0x250450e4d439a86 0x1a0c6a286609283 0x1a0a50ec1970336) (w 0x6640ca8661172a 0x84410b863b0d8e 0xb642e08d4c9aa7 0x353635189411aa6))) (q (q (w 0x81c6aac1eb19b1 0x35440ec85b31a46 0x353433081930d06 0xb6415882db0e12) (w 0x25064a086a31aa6 0x353629785850ec9 0x2cd62e38b350ec1 0x20743f48c490419)) (q (w 0x26fc4d988510126 0x35342c28c0903a6 0x8643848b950ed2 0x207610886c71282) (w 0x171c3b68ba31955 0xe642be88518ec2 0x309469c4c498ec2 0x85c2d9872501ae)))) (q (q (q (w 0x34e62c282110d8e 0x6343f48be902b1 0x26fc58d89b30126 0x312469c85c117d3) (w 0x1da410b863b1a9a 0x1c244a0881d0432 0xc444d989be9a73 0x63c23281150606)) (q (w 0x35c4d88c2519d2 0x1a0c6abc28904a6 0x34e415882b305ae 0x1c2439287631892) (w 0x84436382170c76 0x250410c87691a9a 0x7144ec4c49903a 0x39407b89451042))) (q (q (w 0x1d2c049891b031e 0x2d3428684e49a73 0x34fa584cb09041a 0x1a0c5cb818f04e6) (w 0x34fe1138035143e 0x1d7a521c5f11485 0x14c43a580931a7e 0x1b1c10c87691282)) (q (w 0x1bb4624876b0422 0x17c459a4d3f8e12 0x7140728944966b 0xacc4e08298928b) (w 0x35662d98b950d06 0xa245cb4d5b8e12 0xe6434188511abb 0x26ca59ac761166a))))))) (q (q (q (q (q (q (w 0x11942f683030622 0x26c40c78ce9022a 0x35c1448253184a 0x1c943b18d51172e) (w 0x2cd45f48d5f8d8e 0x16cc2e080351ab6 0x1b1c10b863b1282 0x8643b485f10422)) (q (w 0x1bb4624876b044e 0x233a59acd3f0e12 0x31260498be98b0a 0x23544ca850b19d9) (w 0x16142be84e303a6 0x3124104820b17d2 0x35343b48763037a 0x312410544e39282))) (q (q (w 0x138c16d86c703b2 0xc9c18d44e39282 0x153c28484e517d3 0x76461781e715fe) (w 0x14c43b387690d8e 0x2343a588cf0a6a 0x351c1054c498126 0x312616d899f1892)) (q (w 0x2142676cb351282 0x34f2428c761071a 0x82c3b680930bde 0xd46a881d9051a) (w 0xb2416c82db0b66 0xb644cf85c11a7b 0x2cd4384894119da 0x33b610c8768966b)))) (q (q (q (w 0x2222271cd4d09c6 0x454203802d1612 0x6340c78d390192 0x1d943a580930afe) (w 0x14b429785310ece 0x1bb410c82110ed2 0x138c3b582271892 0x138e4a086ed0e12)) (q (w 0x1d846a88d57172d 0x19840cf81a50d06 0x1c243928763103a 0x18ec2718b351282) (w 0x1da410886c7042e 0x357c3b0481d8432 0x19840cf81a50d06 0x1dac1138d590c76))) (q (q (w 0x1da436385f1103a 0xd410c8211042e 0x250438485b30dda 0x1c2240ec4e3166a) (w 0x138c4a085c11a7a 0x138e40e899f05b2 0x326240ec39b13b9 0x1b1a4a0c5b3006a)) (q (w 0xb6416b82110492 0x1d2c428863a9613 0x2cd6067818a90a3 0x153a624c4ef18a9) (w 0x128a64cc3390666 0x16fc3af4d3993ba 0x4ac01189269a7b 0x34fe1288257025e))))) (q (q (q (q (w 0x4e42e38d3d0535 0x34f60148b9c8537 0x1d926a3c1eb1a95 0x16e46824d4b8a5e) (w 0x188c21784a29a9b 0x63c69d818c9aaf 0x35661f381749a77 0x17a24ac0350929)) (q (w 0x356e25184a50862 0x63406489ed02b1 0x2e8c23b4d5f831e 0x18ec10c87691a8a) (w 0x1d842e38d53042e 0x17d45aa875e9ac3 0x1d841cc85c70eda 0x32e43af4b558ed2))) (q (q (w 0x35845aa86829973 0x86410b863b1aa6 0x1f245e6838296ab 0x174c1618b328f93) (w 0x2f3610886c70586 0x11ac4e08b931a25 0x354c5aa8bcd1062 0x1b1c16180350d46)) (q (w 0xd940ba4b558422 0x95412985d719d2 0x32e21b2c2c31402 0x1db41b286830346) (w 0x18ec3b083990b8e 0x19840d2849c86cb 0x113431d83991a8a 0x12745718682893b)))) (q (q (q (w 0x1d841cc8365089a 0x18ec10886c70b8e 0x8643b485f5042e 0xe8468843658eda) (w 0x16fc01a87691516 0xe846af449d8ebe 0x213c24e89b30126 0xb5c12a85d308d6)) (q (w 0x17d41618b5506ca 0x86410887690d8e 0x1dbc38487250ec6 0x34521b2c76d09c6) (w 0x3154476449d9a46 0x351424e45d783ce 0x1d8450e85c70e12 0x2874158829a893b))) (q (q (w 0xd9424e86830ec2 0xa6e1b282d90e12 0xb5424ec2550ba5 0x175c16d4a1d8586) (w 0x20404988509517 0x1b1c16d8d3b0516 0x1b1c5c786610342 0xd9414d86a3143a)) (q (w 0x138c3b782c50d06 0xa6e1b282d90ec2 0x214609c80351479 0x198416286830e12) (w 0x1dbc16186c7171e 0x2876376836509c6 0xd450e85e302f5 0x33d438481390562)))))) (q (q (q (q (q (w 0x1a8c16286830326 0xb0c3638b8f0cc2 0xb641b284e30ede 0x282c105417b86ca) (w 0x2e3c0ec85d71362 0xb6c4dc84a50d8e 0x1dbc14d817b133e 0x28ea0bdc36509c6)) (q (w 0x1a0c5c786611746 0x113416182c50d8e 0x1db43b085f70b8e 0xd94271876f05b2) (w 0x24fc617429b82f6 0xb6c158893f806a 0xb0c363875f0b7e 0x11ac38489c106ca))) (q (q (w 0x5ec271876f0536 0x345a0bdc36505b2 0xa6e1618d4f0586 0x1b1c1b2c28905ad) (w 0x5ec14d89c1999a 0xc0a0bdc4e30ede 0x153446e829b86c2 0xa5e01a829689c7)) (q (w 0x336246ec22119fd 0x26142534a0b8b66 0x11942348857143b 0x261251ecbe31477) (w 0x2b8e25284a708d2 0x174a5aac2c30d8d 0x14742a6456d8ada 0x2f8e1db84a4979b)))) (q (q (q (w 0x138a65cccf50d45 0x102c25044e387c6 0x158406885c499ff 0xb5c5c98b5e8b8b) (w 0x34461d2854e96bf 0x175a1d7c3af0769 0x1ac0c743b5842a 0x344e01a87dc8baf)) (q (w 0x12d643d84b51471 0x345628e85210775 0x128a68bc4f30605 0x12941d68d23930a) (w 0x34ec1d9884e9a77 0x269c5714d3b9646 0xecc4074d4f88ca 0x6f469f82709aa7))) (q (q (w 0x9fc3634d3f8496 0x5ec6b0c27b1abf 0xb6c10e8b549ac7 0x1e926b1cd6305ae) (w 0x1d623f9c7f311ae 0x1de246bc7b10a6a 0x1df26b2c5af0b62 0x18341144d678b5a)) (q (w 0x1f04229877e8453 0x35a615d8b808c1b 0x3052177c1ef05dd 0x238424b4d6b81ca) (w 0x1ac436986fc9adb 0x35c6048820a9adf 0x35ce16f82e307f1 0x2fe0d580bf0451))))) (q (q (q (q (w 0x23420d5c091088d 0x2afa114c6af0b0a 0x2afe1e288d18816 0x359a6bac08b12cd) (w 0x16b43d84d678b62 0x16144644d778b5e 0x1efc2db87809af3 0x35f6048820c9af7)) (q (w 0x1d5a6bfc52d0ef5 0xfa6c0c5350a5a 0xe2c32343398672 0x35ea61ccc390c72) (w 0x11845724d7b9ace 0x2b962d7878688c3 0x1e226c1c4110efd 0x3ac3284d858be2))) (q (q (w 0x32d26c3c3ef19ea 0x55a65ac1c3001a 0x1ec26c4c011001a 0xfd26c5c5b70b76) (w 0x110624b817d0882 0x1d525f8c79f17e1 0x1e1a6c6c74d0b76 0x114c6534d8f93f2)) (q (w 0x2ace55986b4994f 0x1dea6c8c05102ad 0xaba6c9c68f0276 0x18526cac9f7196a) (w 0x156222ec45f08ba 0x4f414c445f8bc2 0x18562d987808ab3 0x12f625f84bd0b2d)))) (q (q (q (w 0x12fe3af80f50ddd 0x114424c834f0891 0x1de42da877c8b2f 0x54468e4d8b9b16) (w 0x365e208880a9a3b 0x2b2628c00318a1 0x4467c4d998076 0x51c3724cf9800e)) (q (w 0x18562df86149b37 0x1dc26cec40b1829 0x27e437c4d9f8b7e 0x368e28d8ca09b43) (w 0x35943c085bb0f69 0xf8c1f5812c9acb 0x2d1e5a386ee9b4b 0x1dea6d3c2310555))) (q (q (w 0x18926d4c7bb0b62 0x36ae00680070022 0x3400380110c41 0x36be2df86a49b5b) (w 0x36c63da84530ef1 0x363e3a78d8f0ee1 0x156a6d9c19714b9 0xd0c2254db58bb2)) (q (w 0x27aa1a1c5bb028a 0x78c65a49eb8676 0x36e60cb867c9b6f 0x23bc38c85bd0f61) (w 0x36ee2da87b491df 0x36f6208830911bd 0x1ed43d780e30f65 0x370636788f69b7f)))))))) (q (q (q (q (q (q (q (w 0x18aa6e1c2c318ad 0x1dfa6e2c197033a 0x1dda6e3c7b30b76 0x1c526e4c7a50b76) (w 0x16bc38e4dcb8b66 0x17cc3dd4dcd8b7a 0xb0c5c94dcf8bf2 0x3714094862c9ba3)) (q (w 0x374e2dc86b08253 0x20da6eacbb10e15 0x375433e46158c2a 0x36be6d7869a906f) (w 0x37562dc85b30f7d 0x375438e85ad0e31 0x375e0ca86869bab 0x36d61e284ad1b69))) (q (q (w 0x1dd26ecca5d0d19 0x2d143804ddb8b62 0x37760ca8bb0968b 0x377e2db85bf0e31) (w 0x377c38585b90ef9 0x198c2df86589bbf 0x1bbc2df86e49bc3 0x104c07484409bc7)) (q (w 0x2ffe0088bfe8883 0x37960cd81970c9d 0x379432881a10ce9 0x379e28e8afe9bcb) (w 0x1e9a6d6c79b1b59 0x106c3ad4de98612 0x16ec5d64deb8cbe 0x1dfc0a3871a975b)))) (q (q (q (w 0x2ffe3ba8bfe9bdb 0x18ea6f7ccb5035d 0x33e26f8c661034a 0x6943154df38c82) (w 0x36aa673cce70c9e 0x1dba6facc1d0342 0x36b26fbc6730826 0x8742d24df98442)) (q (w 0x37ac1c587ce9bf7 0x1f3e24784970932 0x37ae0ce81a50ca1 0x37ac316819b0c51) (w 0x20b613f882c9bd7 0x37f632f81a10d01 0x1a3a6ffcbbf17e1 0xab2700c66d0342))) (q (q (w 0x6843444e03829a 0x1d4a6facdf5183a 0x197c3ad875713ce 0x5cc1f580e093cf) (w 0xb045f840e182da 0x372e6e68dca82e7 0x1c52702c2c117fd 0x36ec3df4e0791fe)) (q (w 0x372c3da4d779aee 0x51c3c04dbb9b9a 0x37fc1354dcb8e3a 0xe343244dcd8dc6) (w 0x136c2a74dff8eb2 0x174416284729c13 0x70c0038ca488e7 0xb0c4b24ca5801a))))) (q (q (q (q (w 0x1c1c2df874c92cb 0x271e4e387169c17 0x3082625cc4b0e15 0x383e10f8e0d89de) (w 0x33e2708cb951b59 0x6746e28641172a 0x37166ea85ec99f3 0x1a12709c21d1b55)) (q (w 0x1b8a70ac9e511fe 0x38665f88e178b5a 0x384a6d5c6891b55 0x1a2416b82db056a) (w 0x333c28b4e139412 0x303660687669c37 0x1c2270ec14b10dd 0x1a0a70fc6590826))) (q (q (w 0x1c2a710c64f0826 0x37f2711c67d12da 0x37f624b8e0108fe 0x1342051c01f0145) (w 0x4045e544d18126 0x361e12d8d869797 0xa726fcc21d1bf1 0xd450f429d806a)) (q (w 0x9be3c9826e943f 0x15ea244c4891a1d 0x11ec5ec457b84a2 0xd0e243834297b3) (w 0x28fa3e3c2ff0f8d 0xa41204a3f85e6 0x2cee1788b3a8483 0x25322bac28b0ae9)))) (q (q (q (w 0x11ec521494d8be6 0x23565a788d49487 0x337a659c3dd1965 0x94469f4cdf806a) (w 0x34fe2fb859a9a1f 0x2c3a700c5ef0b31 0x16d4654447b88f6 0xc4617c8310961f)) (q (w 0x7b2654c53514a1 0x16b452841ed897a 0x1f1e17987c6897b 0x2582528c2fb1675) (w 0x12145d64961806a 0x14f62f0853c9677 0x32a2271cb4f09c5 0x13144fb4bad8b5e))) (q (q (w 0x236e46d85110552 0x25323b9c2f90ee5 0x1b8c6238dab0a36 0x25366bb8c9f1b5a) (w 0x9ec654c9f71bdd 0xae444182d704fe 0x389668286bc9bdf 0x389e31981a50cb1)) (q (w 0x13fa714c27b1271 0x29f434544ff8b5a 0x29f646c87770f5a 0x18f2715c5b90cb1) (w 0x2102716c6330b7e 0x292c21e4e2f9a52 0x26c41dd843d894e 0x38ce5a187089c63)))))) (q (q (q (q (q (w 0xb6a71ac2b312d9 0xa04460818f0142 0x116433e40a181fe 0x284c38d4e378e16) (w 0x3892509c77f197e 0x28401f4cbf9baa 0x2944460818f003e 0x1f02050c82d01fe)) (q (w 0x63a509c6931426 0x128a712c10b0482 0x198a6acc4651ab2 0x38e6352863d0332) (w 0x32fa315c1990c55 0x27a43284e3b84fe 0x1ad40c9869493d3 0x1abc0c9868e9c7b))) (q (q (w 0x390615a826a9c7f 0x2792721c2b517e1 0x27742534e458326 0x392616082d29c8f) (w 0x18ae4f481930c55 0x392e25184310c45 0x1dda726c58d0f51 0x393e1fb8c150612)) (q (w 0x242e251890b0ba5 0x213c42388571639 0x2c7421e4e5188c6 0xe3c2444b1d894e) (w 0x2c764d88b1c9ca7 0x1e1272acd730e45 0x1e3c3c587891526 0x311c1668c1c9caf)))) (q (q (q (w 0x236e0f888da859b 0x1c5c31984770e19 0x10443864e59806a 0xd472c8e5b8e12) (w 0x10446a587689cb3 0x352e6ea85ed1ada 0x1dc43868c0f0d0d 0x352e6a5878f0f16)) (q (w 0x1f0c3d385370ead 0x7c466a8c128f87 0x39762088c149adb 0x19ca72fc56503e9) (w 0x397c3894e618aca 0x1c2438e87190e2e 0x35dc6828e5f8cb2 0x2d0c5494e638fe6))) (q (q (w 0x1c7438c87170e26 0x1c6a384c0350e12 0x29f43b24e5f9cbe 0x29f66ea87dd0f52) (w 0x19b45ee8a990d5d 0xd453e87690c8e 0x118433e4a7d9cbe 0x1c7438b870d0c66)) (q (w 0x7c45f54461806a 0x3754682871a9533 0x397e3dc87ab0a5e 0x311c3718a9b1b59) (w 0x35dc15882b5193e 0x1c6a732ce631aef 0x1acc0748e4113ca 0x39943b686930ce2))))) (q (q (q (q (w 0x399454c8a7c9ccb 0x14cc3d44a7d9296 0x14cc3d64e658f62 0xd8c46a4e678f6a) (w 0x1e1429b874e86c7 0x39ae29b875c9cd3 0x22c264ccc99007d 0xb2c3f98dcd059a)) (q (w 0xb5c46d827304f6 0x35da46dc2111296 0x84446d8d779532 0xb346e648db9296) (w 0x9fc458826b0fe6 0x267c16d8a9904e6 0x28e2166c94b11b6 0x253445848db8822))) (q (q (w 0xb5c10882b51532 0x252c166828105b6 0x21f43ff8dac859b 0x77c165826d1746) (w 0xb64556827304f6 0x163416682b705ae 0x32fc2978dac859b 0x2536108827b04da)) (q (w 0x118472b8ce71a95 0x11865d182171cbe 0x4a431f8dd70d4d 0x32fc72c8d4a997f) (w 0xb2468780ff1cbe 0x1634230828105ae 0x9ba230cd43042e 0x36b41358c471472)))) (q (q (q (w 0x2e8c4a682d70582 0x352e2c6821108c2 0x9ac62388db04dd 0x35145ca8e111162) (w 0x1184108858d1a96 0x14bc3c98bfa88c3 0x38ec6d6858d11b7 0x11844cf82db04fe)) (q (w 0x10543ff42cd859a 0x21f460e8dad0d8e 0x9cc13d82cb04da 0x8446bb821105ae) (w 0x1134480426d9296 0x9b62c6826c8597 0x252c54c8a9b193d 0x8446d68e190562))) (q (q (w 0x844623858d056a 0xa0416b82b510fa 0xc1c6bb426d84da 0x9b416c82db04fe) (w 0x16343848dc484db 0x14ac5e0430784da 0x22ec3e180930fd2 0xb5c7318e25060e)) (q (w 0xc1e136858d129a 0x1f7434581930d55 0xc1c53e89e91c7e 0x1c2410882171baa) (w 0x9b42c6894d05ae 0x1ef4509876c860f 0x7d2183c26d060e 0x30746d6826b188e))))))) (q (q (q (q (q (q (w 0xc1c1608d5104de 0x1634108894d05ae 0x2a4c38b41f584da 0x14aa183c71d0e32) (w 0x2f7453844618116 0x1f7434786470d5e 0xc1e6ea8307006a 0x14ae2538b530269)) (q (w 0x1aac46c803514e1 0xc1c34586430e26 0x40c07f852b0816 0xb2412b8d0f01ca) (w 0xa0416b82170422 0x311c25a8bf08207 0xb04708887d04de 0x163410882cd0206))) (q (q (w 0xa0416b82b104da 0x6544f1410383ea 0x1a4c07280ff0d66 0x192c01a82c11a1e) (w 0xb5c0818bed04d6 0x84410b81f50502 0x36b2081c26d04b6 0x9b413f8e3b11b6)) (q (w 0x163408182db133e 0x20b410c8b9e8207 0x1dba081c10303eb 0x1c4a136c78f0822) (w 0x1a32140c7150a66 0x40a166c68b0a66 0x38fc33641038b12 0x12d60c98686860f)))) (q (q (q (w 0x311c2cc84e919f9 0x29d438347099b5a 0x14540ff838291b7 0x278e229853c929b) (w 0x284e33781930d21 0x1d4a13dc27b172d 0x39ac3d64a718a6a 0x40e2c781028f5b)) (q (w 0x213c2ea4a7d9bde 0x2d4e60c86b29537 0x16fc3bb4b9f8d5e 0x67c3164bdd8e26) (w 0x18ae31589e90cea 0x27a638b852f0e25 0x2fb63c4852f0f09 0x1b1c13584111161))) (q (q (w 0x311e6e9869a9833 0x343e35e85b917e1 0x344a6a2c5b90e25 0x16e438b4d139a1e) (w 0x35de2dc871a9a97 0xb6a6e2ce5b0e35 0x344c35e4dcd8422 0x2f0c6d68cfd14fa)) (q (w 0x29f62c481031c52 0x1c32689c4550efd 0x16f43c348db91b6 0x7144a14dd38e1a) (w 0x33bc45b86a49baf 0x38465e18dac9bdf 0x242a53ec1f514f9 0x1752485c46b058a))))) (q (q (q (q (w 0xb1425282d90d86 0x163453e4e1988d6 0x389610e82d294fb 0x38ee3dc852f0f55) (w 0x2faa692c0791a49 0x21c6394e578362 0x1884297860e98e7 0x396e4cc8bc09cb3)) (q (w 0x189268dc2bf1a35 0x1d3272fc153029a 0x20e2731c7070f9a 0x4aa735c8430b7e) (w 0x1dfa493c12f124e 0x189a736c71b0b7e 0x19e2737c15302aa 0xc0a738c60f0a66))) (q (q (w 0xd5c4be4a5f94be 0x29941bf82f705fe 0x39d6405871c9ce7 0x39de38985370e0d) (w 0x39e6194832d0261 0x1d523d2ca710f49 0x1e963d285330a6e 0x29c602c80510bf9)) (q (w 0x251a73dc3790695 0x12343a649478676 0x250a246ccf10d4a 0x215c5114cf18122) (w 0x254a73ec0090b8e 0xc41889b317be 0x1ddc24386aa97bf 0x1e0424386b49cff)))) (q (q (q (w 0x1aa424387749d03 0x1ddc24287529d07 0x1dec24287568ea7 0x21542428be09d0b) (w 0x2f7a743c59b17c3 0x24c72d4bdf8b1e 0x182c24388389cb7 0x1dec24386ae9d13)) (q (w 0x198c24386509d17 0x171c42784a09d1b 0x1aac11b86b09d1f 0x8dc243877c846f) (w 0x8de7458e7f1526 0x2a4e3bc84870d59 0x1ac2748c1c512a9 0x20c2749c77d090e))) (q (q (w 0xba41bf4e958b1e 0x301c3eb4e9785ce 0x4c74447d78bba 0x29c40c64e89801e) (w 0x2f7e74a808917be 0x2f7c3ea810f1251 0x26ca5efc58f1d2a 0x297a5efcbdf0b1e)) (q (w 0x2bb274ac41f084a 0x276a576cafd0986 0x3a524edca670986 0x276a533c3a5084e) (w 0x39cc186897d06c2 0x3a6625285c695fb 0x3a6e26184c50a91 0xe9474d8a671d1d)))))) (q (q (q (q (q (w 0x88c4794e8f8b8e 0x12143854e9d855e 0x12143ae4e9f8e0e 0x2245754ea18f02) (w 0x1a04242868495d7 0x26041ae8ab09d47 0x2f7a752c4a3084e 0x102c4894bdf8b1a)) (q (w 0x3aa613989609d4f 0x1f5e3c987d70f35 0x2f7c34c84870ddd 0x10a44a78e8c890f) (w 0x171c2ee885f0816 0x1594243848d1062 0x8da4a7ce93119a 0x171c4a7858b19fe))) (q (q (w 0x23ca11bc8cd1062 0x13a425684cf04ba 0xe94745858b1cfe 0x179c2ee8a93046e) (w 0x121c24688310b8e 0x97674988cd0aca 0x133e17483471301 0x3a2211bc2371d01)) (q (w 0x107c26789811cfa 0x3a0c24688310b8e 0x3a0412e839b0946 0x160424685c7046e) (w 0x2474442379062 0x179e4c0884684bb 0x97411b88f38736 0x171c74c88311d06)))) (q (q (q (w 0x361c65c4237891a 0x8dc2c38830929f 0x1e843a28302846f 0x1e8265cc427084a) (w 0x1c260e081bf0e12 0x29fe6818a7f175d 0x1e8c6038da30f2d 0x368a3d1c5e30f36)) (q (w 0xd545314c078aca 0x171c1d28afd1092 0x3a0c2468831046e 0x39cc186884e95fb) (w 0x8dc2e383a515fa 0x162c12e8e83091a 0xb2c11b4afd9062 0x213c2338afa8597))) (q (q (w 0x8dc2e382cb1d02 0x974741848d1062 0x301c74042cb9526 0x3a2c165839b1ca2) (w 0x171c2f18a9315fa 0x3a0c2468237089a 0xb2e74988cd04ba 0x171c56e89811025)) (q (w 0x12dc12e8e83091a 0x214c2534a939062 0x8dc2e3884f15b6 0x166257dc25d1d06) (w 0x109425345998bba 0x12dc2e38afb15fb 0x2bee41882cb1526 0x14642048a7f0a21))))) (q (q (q (q (w 0x1594650834906ee 0x211c1ef8e8115b6 0x13a457d849f10ae 0x39fc1658a931d16) (w 0x177474984b70b16 0x8dc22685c70bc6 0x121c741848d1062 0x2eba11bc8cd04ba)) (q (w 0x97620584291432 0x16044188587046d 0x4c4d142379062 0x2a42165c009001e) (w 0x5245364377821a 0x102c2ee8e86890f 0x14665ef89aa891b 0x178e3aa84850ef1))) (q (q (w 0x2ad43a987ff1d09 0x260475083610b16 0x24741658277109e 0x3a645d78519133a) (w 0x31942e3840b0852 0x20c6608818a8a33 0x26ca466c4150cbd 0x266411b45198a32)) (q (w 0x292c1ff88b89433 0x22e628c85c7094e 0x2ebc13b8e9b0e11 0x298c25384a50852) (w 0x22e417f87a10dea 0x14645ef85c70bba 0x2c9c2e347098b0e 0x22e638485191432)))) (q (q (q (w 0x13a4253825d0949 0x298c74787930f36 0x22e417f87a10dea 0x2f7c2e385dd0e12) (w 0x102212ec5191432 0x8dc18b8709821a 0x146426781069173 0x244c3c941078b8e)) (q (w 0x199c6d6858b04ee 0x6fc3d086f51d36 0x102c21481070382 0x9745ef85c718ca) (w 0x288c0448820820f 0x223c42982370706 0x8dc2e3843d094a 0x5ec42d8c650a32))) (q (q (w 0x41e08387d517be 0xf444d183130e11 0x26cc21282f9046e 0x12143be425d8b8e) (w 0x2bf44d943138eb2 0x171a242c5c7020e 0x2eda28cc10715fa 0x2bac4cd81531342)) (q (w 0x5ec4dc8311163a 0x2f7c2e3880f0a32 0xbe417b82f1046e 0x12143ea810705f6) (w 0x12160da8e56820f 0xb6a28cc069015d 0x16044d9470983b2 0x214c2bf831e901f))))))))) (q (q (q (q (q (q (q (q (w 0x1f544d9885b0e4a 0x129c2528433084e 0x8da083c1070b8e 0x79405149139116) (w 0x40440b8823025e 0x41c2e3849f046e 0x63c01584089047 0x3a72511c237021a)) (q (w 0x268c0aa818d00a6 0x240c74f883b1446 0x213c1818be107be 0x26ac165899d046e) (w 0xd6c2e3849f17be 0xc4c256891d020e 0x162c3a985e30b0e 0x20c420445e39366))) (q (q (w 0x41c2e3849f046e 0x21c62c89129063 0x42412e823717be 0x162c2f183271062) (w 0x41c4d982370b0e 0x128a12ec9b30b02 0x3a9c74245e38852 0x171c13b8acf0946)) (q (w 0x26ac165899d1366 0x171a481c91d17be 0x4344d145e38bc6 0x244e4d982370212) (w 0x1d4c2f189031359 0x160412e89b30b16 0x1f5c65c425d9366 0xe6c205841f1302)))) (q (q (q (w 0x41c2e383a50b16 0x240e25185c68faf 0x128c34183e714b5 0x2406480844d08b2) (w 0x296e0a981550c41 0x298e0498bbd0319 0x6c253fc23717be 0x6343f48a1702aa)) (q (w 0x8dc5ef809314fe 0x1e8c42b83df1172 0xe943eb8903089a 0x161c2c585c7020e) (w 0x2f2453f47a384ba 0x13142cf82370126 0x28643d185e7098e 0x171c12e839b0b16))) (q (q (w 0x2404488459f820e 0x5ec3af876d046e 0xe944e2876717be 0x171c12e885b10ae) (w 0x20f408387d50e4a 0xac458447a38b3e 0xf7c1f489370ac2 0x270a3ebc7d5089a)) (q (w 0x102c4ee87ff04ee 0x164431787d70946 0xe6c41e87a30992 0x1d9c5ef88590eda) (w 0x216c42b83a5138a 0x167c39285c704ba 0x211a3d1c1070faa 0x1e8c4278aa307ca))))) (q (q (q (q (w 0x167c42d872510ae 0xe841d2839b0faa 0x167e08385c704ba 0x167a3d1c1ef142d) (w 0x28f42e347d78b02 0x1fa408a818e8fff 0x24dc15889c090b3 0x27143b3875f08b2)) (q (w 0x1a0c08385c7074a 0x167c42d87250ffe 0x1ffe3eb87d504ba 0x1ffc3b7884f0ae1) (w 0x167c3eb885b0e4a 0x9741cd83a50742 0x97608385c70faa 0x15c63cd873d0605))) (q (q (w 0xc4a2cfc5871365 0x3a8c2cf82b310f6 0x45a189cea1089a 0x2db41d888e3096e) (w 0xb2c48e8e9f0626 0x171c12e89b3133a 0x2fea189c10706b6 0x1ffe4cf87d78b4a)) (q (w 0x240a189c80f0625 0x9dc2cf8be118ba 0x26b418985dd123a 0x128a2eecbdf1356) (w 0x171c4d985dd084e 0x22740c643138626 0x288c4d185dd90c2 0x13a474289a707be)))) (q (q (q (w 0x162c25b87530b32 0x41c2e3849f1076 0x26744d9825d046e 0x2f7c4d582770596) (w 0x166424689028b33 0x26ac48e827717c2 0x167c1898bdf135a 0x4242424313901e)) (q (w 0x22e41bc8349031e 0x128c42b83df15b6 0xe9412e82371432 0x2602246c1070b8e) (w 0xe6c11b848d1332 0x2172246c5c7020e 0x24a41a48109021a 0xc0426287310a1e))) (q (q (w 0x97411b84b7091a 0x171c18983a10736 0x1f540bd848d820e 0x21c411b459997be) (w 0x203e04987e88ea7 0xb43f2485b846e 0x216c4cd808f12a6 0x161c11b825d0ea6)) (q (w 0x254a42dc5990626 0x54c40f485d821a 0x16643a982371042 0x22e63ea848d0626) (w 0x23c41118c310551 0x23c612e84ab0a1a 0x23c42728a9d1699 0xe1c016868308b2)))))) (q (q (q (q (q (w 0x23c18c895309aa 0x1dac2c8876d1172 0x20f43af8bdf10b6 0x16643ea848d046e) (w 0x41c18985c7074a 0xa8c62782d6811f 0x54c4cd88e30a22 0x1a5c5668379031a)) (q (w 0x1d4c2468763011e 0x166411b839b0faa 0xc4c08385c7074a 0xfac411408f84ba) (w 0x171c08389a7159e 0x26bc1a58ada8627 0x62c02884b70bc6 0x171c214825d031e))) (q (q (w 0xb2c18982370202 0xc4e04789b3133a 0x10242c38c110bc5 0x40440b818b06f6) (w 0x8dc04781070852 0x1212246c3130b8e 0x5ec392888f0ea6 0x23c5ef891b091a)) (q (w 0xc4c1d2825d046e 0x23e3ea81070b8e 0x41a189c51d022d 0x123604785c71d4a) (w 0xc9c41885dd1225 0x167c246884f096e 0x23c08382370b8e 0xb2c4ce89b304ba)))) (q (q (q (w 0x42415181588597 0xde41a48929031a 0x13142e8850f0a22 0x286442384c1098e) (w 0x41c11b849f08d6 0x974165808f0b8e 0x218c4798106846f 0x171c04782370596)) (q (w 0x240a11bc2cb1432 0xe843928763109e 0x23c2e382cb020e 0x25c212ec7d5046e) (w 0x215c427825d07ca 0x8dc392876302f6 0xe840478bdf0faa 0x23e08385c70596))) (q (q (w 0x267c14841078bda 0x17d42f787ba846f 0x1d7459d878084bb 0x14c43d742cb8f6a) (w 0x23c70a448d9b02 0x17bc2f887b88b33 0x604038863c8b3f 0x23c731808f0f9a)) (q (w 0x178e0478a328b8f 0x37ac3328cf70d4d 0x1d4e67c88b08bdb 0x26fa3afc08f1489) (w 0x23c24b47cd811e 0x1f564178b6c892f 0x11c2411c0e711fd 0x309a418c2f705f2))))) (q (q (q (q (w 0x13c460b483d811e 0xd6c4fe485b8a9e 0x1d3429b87769173 0xd6c1b0897c91e3) (w 0x2406515854a91e7 0x240e5188d5d1161 0x244e6c0848d0ea9 0x341248ec3b3094d)) (q (w 0x34a433c4937811e 0x9a6065826892e3 0x12624cdc25d0f81 0x8442d24499811e) (w 0x1d341c5877a933b 0x26ae1458dcc9347 0x5f23e7c08f0f9d 0x3ec096417d811e))) (q (q (w 0x147455d49ad81aa 0x1a841c586ae9367 0x178e2df85e2937f 0x1d5a4e0c08f13ad) (w 0x1dea4e1c75b0bea 0x9aa4e2c77f0bea 0x1aba4ebc8b10bee 0x524fec6b30bea)) (q (w 0x17d43d34a19832a 0xe3c3254a238f56 0x34242f64a338bea 0x2916212884e947b) (w 0x5fa2cfc59f1335 0x31b427d417f811e 0x5440a781b489f7 0x29fe1458c769337)))) (q (q (q (w 0x1e3a548c1ef0361 0x18ca549cdcf1b0a 0x36843774a9d80e2 0x279e4f3874e9547) (w 0x27da55ac9e10c61 0x6bc60982310422 0x2aee15c888303e2 0x60242ac8550eb5)) (q (w 0x23c1f94181811e 0x126e047849a87e7 0x11220c1c08f0305 0x23c2494449811e) (w 0xfde04783f68927 0xfd21fcc08f07f1 0x23c22543f5811e 0xdc604783708897))) (q (q (w 0xdba1b9c08f06e5 0x23c1ba436f811e 0x11de047847686eb 0x2792566c08f177d) (w 0x23c62649e5811e 0x2b5e0478ad695f7 0x26f257ec08f1a99 0x23c62d49bd811e)) (q (w 0x275604789d4964f 0x2a525d7c08f1955 0x23c66f4a95811e 0x286e0478a1a977b) (w 0x2eb2428c08f10a1 0x23c25e4bad811e 0x165e0478596897b 0x27d25dfc08f1ae5))))))) (q (q (q (q (q (q (w 0x23c22049f5811e 0x1f7604787dc8883 0x393a455c08f1155 0x23c7224bdf811e) (w 0x281e0478a0697c3 0x3952603c08f1bf9 0x23c27f4c11811e 0x29f60478a7c89ff)) (q (w 0x2df2081c08f0205 0x4dc225408f811e 0x309e299810696fb 0x17cc3db80e30f7d) (w 0xd5c5424c4d8bf2 0x31661d2854d063e 0x28c462dcd5d17e1 0x319609c817e98bb))) (q (q (w 0x8644cf8a3117e1 0x33d44a7869898ef 0x328607583f6929f 0x31da655c30906e9) (w 0xcec1b74c778afa 0x77c29485509973 0x15465de88368a53 0x20de104802903a5)) (q (w 0xfda5dec3091941 0x150408b4cdf8612 0xa245fd4cff8756 0x34f41044d03851a) (w 0x23fc6794d05840e 0x36246ca4cf382fa 0x36b42f886e29a7b 0x35ce14682891a9b)))) (q (q (q (w 0x386a6c0c9f50ead 0x114c3be4d8583e2 0x36560cc81809b0f 0x42430d4da180e2) (w 0x373e5f3818f021a 0x1e2a6fec109031d 0x138c2534e158c12 0x39166c384989c37)) (q (w 0x1842727c3810eb1 0x186a05cc3db0172 0x186a1edc18b0292 0x124a728c07b00ee) (w 0x186a72ac5f70822 0x269272bc0fd01ee 0x28041628c4f093a 0x1e7c2268d870f7e))) (q (q (w 0x1fc1c48cfa989f 0x1d642fc87dd0f52 0x37ec62d407f88fe 0x2adc3db807f0f7a) (w 0x1c6401a8ddf0cde 0x2fc203fc18d029a 0xb040b286cb8d96 0x84627807f02cb)) (q (w 0x394430d818d0216 0x395c33781a50c92 0x324690407f9962 0x19bc0d2864900fe) (w 0x2b6203fccb11cae 0x1ef2085c221141e 0x2c421583891caa 0x1df40268455042e))))) (q (q (q (q (w 0x395c03b876b031a 0x68c33786490202 0x1fe03f86910342 0x2fbc056812505b5) (w 0x36c3654a0f8c92 0x14450741218242 0x1b2e324866f00c6 0x1d62507c28717e1)) (q (w 0x384c0ad4c4f88fe 0x316e10e8bf1050e 0xb4c67dc28b141d 0x9c010816518b6) (w 0x19bc06486cb0c36 0xb6a365c6910c92 0x28040324c5b99f6 0x5c41f18691091e))) (q (q (w 0x2fc406d82c11936 0x33ec62d821d014a 0x8746cc40658d22 0x4840b682c117e2) (w 0x2c62032c69100ca 0x27410e8bf101b6 0x1a44365806518b6 0x6740cb866f0c92)) (q (w 0x19603f86b10336 0xc0c3db839f189d 0xd419783af1baa 0x1c6409980b5058a) (w 0x87453f803b05a6 0x1e7c06e80db17e2 0x5ca03fccfb0e82 0x1fc095816d0076)))) (q (q (q (w 0x38945f8407f99f6 0x33ec06d81670243 0x2947248bf08267 0x1fc099812b0076) (w 0x65c324869119f6 0x1940c586b1033a 0xec5ca8bf080ff 0x48201dccfb0256)) (q (w 0x33ec01d816101b6 0x6740cb86490d22 0x186a01dc07f00ca 0x63c0288149011a) (w 0x2b6423f87b6814b 0x1c646ef803519f6 0x20c728875902a6 0x29434881a30c92))) (q (q (w 0x1fc01d86b1031e 0x39440c7403b80ca 0x1a4403fc18b0292 0x6940d086b10c92) (w 0x19401d866f0336 0x274168816c8077 0x2762fa810680cb 0x186c01081651a11)) (q (w 0x1fc040818d0fd2 0x2fc203fc6b11a52 0x3424160816503ca 0x237c019861a814b) (w 0x2fc411e81d901a6 0x5c403180a70582 0x2a41f383dd02de 0x1dac20584a500be)))))) (q (q (q (q (q (w 0x17d453e86fd1302 0x29bc69989850f7a 0xec3c5879f0e82 0xcdc10b80b28067) (w 0x294019849f16da 0x5dc2fa8a7d0226 0x26143de807f1302 0xec3c58a6f1a66)) (q (w 0x10f2019c79f0e82 0x8841db80b3066e 0x26144c080330f6e 0xec3c58a6f1a66) (w 0x1292019c79f0e82 0x8841db806389c6 0x2d40b582d8814b 0x2a609b8182814f))) (q (q (w 0x8745f8825300ca 0x10f42528337014e 0xf34337876b01d2 0x29f4019806b00fe) (w 0x260405287b70bea 0x29bc69989850f7a 0x1e7c3a0803b0f16 0xf9c054816e80cb)) (q (w 0x19402f809f08b6 0x1dac074803300d6 0x17d453e83cd0cde 0x1ef44c080a50f6e) (w 0x1d045378d33130a 0x1fc01d878b0f3e 0x1ef404e87b68067 0x17d453e83cd1af6)))) (q (q (q (w 0x14c450087bd0f6e 0x34cc4c283a70eb2 0x1d0401d878b14de 0x2fc2032c7b70f3e) (w 0xcdc053821d172e 0xcc032843d094a 0x34cc4c08985014a 0x1d043cf8a6f00fe)) (q (w 0x1c62019c03b0f16 0x1fe15b8065926e 0x35c61284d500c9 0x35ec53e807f134a) (w 0x1ef4235853b04ba 0x12943cf874115c6 0xcc32481990d62 0x19601d878b0cde))) (q (q (w 0x19429884d70eb1 0x1e7c2528b6d0652 0x1ac401d878b0e82 0x19bc01986490332) (w 0x1f4160822c80cb 0x32f41f3811519d2 0x215c3f4818f17ce 0x1fe22d80930736)) (q (w 0x2766ae899d17e1 0x1fe197807f1c61 0x2341af84870c35 0x373c4c0841f010e) (w 0xec3c5809d00fe 0xcc32481990d62 0x19422d853b0cde 0x41a032c79f0e82))))) (q (q (q (q (w 0x76461f407f9bbe 0x2fc430d821f05b6 0x33a45d382c10292 0x188c4d883e714d2) (w 0x31743a0879f159e 0xec3c580650f6e 0xcc32481990d62 0x87c27140338cde)) (q (w 0x2fc410c899e813b 0x1edc019849f013a 0xec3c5874100ca 0x17c46bd81068067) (w 0xec3c5846b0f7e 0x29f2032c7590a62 0x1c6400b809f8b06 0x1edc2f88065006a))) (q (q (w 0x2db43ea87bf0742 0xcc25184a708d6 0xec3c587410f3e 0xd400b87188067) (w 0x160c052c10700cb 0x29e6b387590a62 0x29c052ca7d0149 0x29e3ac85311ace)) (q (w 0x1d043cf8b230149 0x292054c03b0f16 0x17c23184a3085e 0x1e2c3a0879f0152) (w 0x1a440cf86490076 0x1efc298866f0066 0x174c15c8dde814b 0x17c23184a307ca)))) (q (q (q (w 0xec3c587410f3e 0x19bc348819f0c92 0x394405740a98066 0x2edc62f815300d2) (w 0x119c19b8ddf0572 0x2a425384a5109e 0x1e7c05387bf014a 0x1ac401d878b0e82)) (q (w 0x1a440cf86491426 0x2963ac866f0066 0x17c43de8d3b0f7d 0x1e2c3a0879f0bea) (w 0x2f6c05240a78076 0x1e2c3a0879f014e 0x192450986b10076 0x19bc0198691033e))) (q (q (w 0x129c04e8bf0814b 0x8841db8be3133e 0x67c32480a50f6e 0x1d0433780330d22) (w 0x1532019c03b0f16 0x12944ee83610432 0x1e2c3a0879f094e 0x14aa052c0330076)) (q (w 0x33ec053c12f01fa 0x1a440ca86b10aea 0x10c42518b6d07d6 0x2941db89a70c92) (w 0x1e2c3a0879f14a2 0x2d9a052c0330076 0x7ec2e440a982aa 0x7141328275036e)))))))) (q (q (q (q (q (q (q (w 0x336414c8225041a 0x1bf407286dd0f3a 0x17d402180ff00ca 0x35ec3df80a50f6e) (w 0x116427e80331cae 0x52c02b86910efa 0x1c64445813700a2 0x3dc56282b10152)) (q (w 0x1efc07f8cfb05ae 0x1ec2021c0331cae 0x1943df8043164e 0x2943db803301fe) (w 0x10c1618bf48087 0x33ec16b82db0f7a 0x29a021c03301ee 0x15d445f81690156))) (q (q (w 0x10c21b84a3094e 0x33ec16b82db01ee 0x10e01d878b0066 0x129c2ba80a3117d) (w 0x7c58340a58946 0x2a65f882570256 0x6f40f088c30255 0x29421a84310152)) (q (w 0xb5c021818f0316 0xec3c58cfb05b6 0x51c3be403b8066 0x29667d80328087) (w 0x1ac4348819517dd 0xee05282db0076 0x2e54054c21117e1 0xcc05282db0076)))) (q (q (q (w 0xee29881068067 0x2c65140a58eb2 0x2be2c181028157 0x1ef2069c3531cf5) (w 0x48620880ff8afe 0x1044099c58b0ed5 0x17dc62687bc82cb 0x5a6035837482cf)) (q (w 0x6ca0b5c413092d 0xfe20b9cd7d0116 0x28a41c341b7878a 0x8960f88a1683f7) (w 0x8f60f789670019 0x41a12ec03103f5 0x13bc52f42758b6e 0xbdc17e83ab0f8e))) (q (q (w 0xebe68b8ade873f 0x273a21ec2510ba5 0xd541a54487867e 0x1b2e09b829c8b93) (w 0x80600680070401 0x310a36ec5df13e9 0x1e760fb80030116 0x81a461cc2b047d)) (q (w 0x89c2ac4837906e 0x15843608c448ab3 0x148e23385228d83 0x128a509c05f0949) (w 0x24745104a2988d6 0x1b7607486dc94bf 0x2882241c33f0905 0x1f7c39c4a21905e))))) (q (q (q (q (w 0x99418287f494ff 0x2b7e2c087248feb 0x16662cc8cf30e15 0x2c6628e87df0d99) (w 0x2d9e2878353022d 0x6a61a286010351 0xfe21a2cce10e35 0x1806225818306da)) (q (w 0xb6a5dbc3a90a99 0x7c410c8c1304f2 0x34b45d086c684f3 0x2e4c3304bdb83e2) (w 0x2e3c4ab4bf5833e 0x1db42f78102987f 0x8843b782db0506 0x129a081c17b1ac6))) (q (q (w 0x1d841db8be3013a 0x1a0c14586610342 0x267c16d82b70d8e 0x40c3928221156e) (w 0xedc70d8be2813b 0x17c44ac8a7c8207 0x358c141c25b0ede 0x27604e876902f6)) (q (w 0x1a8a621c217133d 0xadc34181931a42 0xb6c145866105b2 0x27462186c7043a) (w 0x208403d80ac988b 0x31140aa815300d2 0x64c3b086a31362 0x79434186610342)))) (q (q (q (w 0xb6416d82b70516 0x310c363821d0b4a 0x62468c407b813a 0x68c341819d0d46) (w 0x1ec3b08df10c76 0x62615b82ac813b 0x1440298cb702f6 0x1a8c68f809d1042)) (q (w 0x18ec0d18683033a 0x14e03d87611be2 0x5ec43381611559 0x62c0c7814d003e) (w 0x1a0c351805301fa 0x1d840d18df1033a 0x2822029c07b0c76 0x29f40bd82b71672))) (q (q (w 0x188c1af87690bea 0x2774683876d094a 0x1d8c39284370862 0x1b1a04ec15d00a6) (w 0x14c5ca809d0aea 0x1b1c14589248ec3 0x23040bd8b5f056a 0x1a8c07e818f003e)) (q (w 0x18ec3b08683032a 0x13523b0c05300f6 0xb5a26ac14d1a02 0x13540bd827b1abe) (w 0x67c34181990d46 0x1ec31d87610cc2 0x354413f824084f7 0x5ec087818f04f6)))))) (q (q (q (q (q (w 0x66434186a309aa 0xc3b08661033e 0xa0a087c07b0c76 0x19840cf8683058a) (w 0x14c03d863b1182 0xb6c0f0882d0ed2 0x2742ba424184fe 0x6540cc86830cc2)) (q (w 0x1ec31d82410d46 0x167c057409d80a6 0x1a8c33080a10b06 0x2d543418195033e) (w 0x1ec31d809d1aa2 0x358416b405380a6 0x380c351405380a6 0x32d40cf81990d06))) (q (q (w 0x1d8c14782890cc2 0x14c0bd807b0c76 0x27616c82d703be 0x43c4478b771041) (w 0x347415640a182f6 0x28435181950d06 0x18ec3b189a5196a 0x14c0bd810f00f6)) (q (w 0x27416c82d703be 0x62c06b8114813b 0x1a0c0cc8d1d0d46 0x2741438bf50cc2) (w 0x43c03d863b05ae 0x2e3a04ec05302f6 0x1b1c0cf866110d6 0x27415b82b50d06)))) (q (q (q (w 0x18ec029817b0526 0x2db4725405380f6 0x1ac0bf407b94a2 0x286277854e813b) (w 0xc6a057c3990931 0xad4363410f8056 0x9ee2d781068483 0x16bc13fc5f1020d)) (q (w 0x2ba141c2b90ede 0x2c9c3b740af8bf2 0x356c6a9884e89ab 0x198629681068c77) (w 0x5ea3b0c1d11af9 0xfb448b482d802e 0xa0a433c2d705b2 0x20b40bd87670a5a))) (q (q (w 0xa0c43384d48507 0xa0e29d8767105a 0x14bc59b44d582f6 0x2aec3b28beb125e) (w 0x7c429d85530b0a 0x1d960bd872509aa 0x9045f585eb1295 0xaa2416c1f10572)) (q (w 0x7c43b2882d1612 0x13560bd853b09aa 0x4dc35182cf02fd 0x1b1c5028ba5184a) (w 0x81c035821110d6 0x14c39281f10fca 0x7140bd82930dda 0x333465a44d589aa))))) (q (q (q (q (w 0x93e293824f0aee 0xa0e0bd84d50505 0x139226ac5730a4d 0xdee105854f06f6) (w 0xaf615e89df0ba1 0xa0c3b482190a49 0x13b4620452582f6 0x43a276c84f08c6)) (q (w 0x28410584e5064e 0x24aa050c4ef039a 0x904609410f8992 0x1c940bd85430aef) (w 0x39ea376c2830ed2 0x145c2a28919113a 0x1d960f885110c06 0x153a416c28319d9))) (q (q (w 0x20b45d086ed0eca 0x1da40bd81f10a22 0x289445146ed8506 0x383461084e70482) (w 0x17bc3e586ed105a 0xa0c3b4817b021e 0x1642087c5250ede 0xdc2376c10f0b26)) (q (w 0xde419d874b119e 0x153c03585170712 0x20dc682820918f2 0x340c12082d48e97) (w 0x8643b181f118f2 0x1bb43b682190e96 0x1494141876902f6 0x20b42bb410f821e)))) (q (q (q (w 0x252c5ed81bd0e4a 0x12e40f882830ed2 0x28aa087c17b021e 0x9041418769043e) (w 0x16141b1424182f6 0x304c0f38d0303e2 0x1d8c39282191146 0x5ec08782830ed2)) (q (w 0x9e2087c2410a4a 0x14940878c210ec6 0xa0c3b4882d0e4a 0x54c04a410f82f6) (w 0x5ee10480ab151a 0x1be2120c8a90d65 0x1bf437786eb090e 0x1ab424386b08507))) (q (q (w 0x1bea16ac6a10d4a 0x121e37f85f51a82 0xc4a292cab9109d 0xae454545779296) (w 0x1bec1618c8f1702 0x1bfc2f787010bea 0xffc7394487890e 0x5c37246ed8b16)) (q (w 0xd54542474b806a 0xd541bf431f863e 0xf5c02486108ec7 0x165c4de86db017a) (w 0x4e40be817f0036 0x6e24c84970646 0x1bfa05ec56905b5 0x2eea191c6f70afe))))))) (q (q (q (q (q (w 0x165e3f28b57005a 0x32d2308cc150ddd 0xb6416b876583be 0x1c042f98a068edf) (w 0x1bec07187008f97 0x217a416c5f3090e 0x29e443248679302 0x21ae2c3810d0212)) (q (w 0x7bc53c85851101 0x24c2c28c329153 0x17f429989469183 0x16d415781eb0dee) (w 0x21ac5dd88c10dfa 0x24c45485970df2 0x16d63748b831142 0x16d42bf8a470c21))) (q (q (w 0x165c57488c10dfa 0x39443588a9021e 0x24c3748b831142 0x161425c84e48b2f) (w 0x17f66368b4c8b6b 0x18462bf84e50a8e 0x357437b84870fb9 0x378c0ac86110df6)) (q (w 0x7c4286821917e6 0x1d2c6be838714d6 0xb4017807d1112 0x1400180930dea) (w 0x21ae049818f103e 0x23060498ae7142d 0x24c1c283830132 0x7dc02b888a8133)))) (q (q (q (w 0x233e43585971182 0xe1c1a98af70699 0x165c0498099119e 0x2df440f409990d6) (w 0xcec3778de3078a 0x162c1c386fd021e 0x24c50b88c10b0a 0x26d22cbc86b0b2e)) (q (w 0x165c0f988650126 0x24c0c6886b0132 0x165e22a875e8133 0x43a435cce10dfd) (w 0x16142c588610506 0x378c106888109be 0x6340c7813700ae 0x233e3f488650132))) (q (q (w 0x233c5c188a91135 0x1c02454c7e910ca 0x1f941f686f9164e 0x8640ac86fb0e96) (w 0x1bd4016807d17e6 0x63445480050006 0x233e22c8b3a9153 0x1452454c8a9031d)) (q (w 0x1bec37c85c90a8a 0x2d4429a84a3094e 0x1c0248bc6eb0466 0x121c2f882891272) (w 0x8645c086fb020e 0x2640ff89170422 0x21c43281531bc6 0x245e454874b011a))))) (q (q (q (q (w 0x24d2495c74b020d 0x16142bf86fd1992 0x128c25386f7114e 0x24ac1198b510a6e) (w 0x1b9433d80990dd6 0x21940a98de30dde 0x229e454808d010e 0x24ae37a87ff090d)) (q (w 0x2ac249ac537020d 0x128c25289b91a2a 0xf1414189bd089a 0x229a141c6ef0dfa) (w 0xa0a453c9171256 0x1c02141c13d0b7e 0x161437e8283181e 0x1bfc3758cdf0dee))) (q (q (w 0x62c07286ef090e 0x1b945ab8aa28507 0x1bac2438a470506 0x1d2c040867b0132) (w 0x43c57486e91776 0x2194453818b0212 0xa0e454808d010e 0x102c253838906e5)) (q (w 0x1bdc29b830907ee 0x42408782830afe 0x264375818b01ca 0x234043886500d6) (w 0x21aa141c8a71152 0x35c5c082110b4a 0x2ba432b80e51a42 0x21940c58109021e)))) (q (w 0x1bbc0c6808d1116 0xd7c0b7486b8506 0x337a453cba7094a 0x16142be86f7148e) (w 0x43c43586fd1153 0x21940728ae90212 0x634445818b011a 0x435c0990dd6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,12550848575),(13,11693373580233399237672398403521001191384495153181),(25,16241279009),(26,516155),(27,102265051635847),(29,576527830096666686),(32,93469830946951),(33,1089933785946120219),(39,112163810410637),(41,14362001441),(46,3579064714900315496473),(47,8412728724089973784721),(49,8892344072755134087344),(50,133053121708095),(61,8892357587951122882713),(62,11812397191),(63,1089973372995878974),(71,508960090112647185),(76,113811668590646),(77,130305752514731),(78,644048833722179610),(79,1499264),(80,72846304045474638944665769),(81,114910240563337),(82,73147612721771263569043518),(83,557138306461838824963996549264),(84,133052988006514),(85,106664440324235),(87,508960090381090833),(92,16617236399593237087901235419493253126),(93,3984978655114472972330),(94,11812413494),(95,282270278373146871828672757766),(105,114912589373578),(107,815238954265763984),(111,1049464069919506608),(112,56826155056903920744022156),(113,16980582641),(124,10603716638),(127,133056410091634),(129,1085491218274975889),(131,70376932360254),(133,8892019777293851410572),(135,14362787926),(137,963870386419859607),(139,1062978719843991756),(144,8929264525868018638935),(148,711654512695975969),(153,133056410042454),(177,121508115734677),(178,8929264529717450252377),(179,133049564938337),(180,644075225155715142),(181,4722803382616873762841),(185,62569069307995462026018959),(189,510089935987702993344093356166),(190,279240771163602966),(191,279240771163602958),(192,279240771163570190),(193,279240221072211982),(196,102815746990234),(212,32039412254177978139107338),(213,127007485984903),(215,139100771729578),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(219,517963990765715478),(220,873791246241448070),(221,873797843311214726),(225,13087703208),(227,1324114368224616454),(233,1035927981128999046),(238,1008910232930467870),(246,21270163250965454503833656164096737346),(250,1974455),(251,128655344099466),(253,1053956125546889354),(256,1026927379749339278),(258,1085466478122352670),(263,128106460790951),(274,8671005645374336647302),(276,1094506661450473502),(277,1085497267669557417),(278,125356406612110),(281,119309226336310),(283,9150418326558371807384),(284,71031328720402176262225950),(285,102266796662930),(286,1026923531458429067),(287,8929070911221921120426),(288,1135043456143466526),(289,128655344140454),(290,1026924630164873355),(295,626470808745980227214359552171),(302,8634008563437687357575),(304,517946396499173414),(308,102266997989527),(309,136351522816120),(310,9298167937122211668057),(311,126455918239846),(314,576523981604741182),(316,1085496718114963643),(317,576529479163011134),(319,563017031214809150),(320,1053968769125048378),(321,1013409982388076598),(331,549472143847866410),(332,549472143847866394),(333,8744783633163631526082),(334,549471593488007194),(339,8412557568058988847247),(350,1139540460647653546),(355,1139544860908757149),(357,9298212968720438624282),(358,1053968767111782428),(362,599233708775341703043404251162),(375,103366643654795),(387,8855148809893817745441),(392,68917073685222669061185671),(393,9335137998015013961932),(397,963883583378350214),(398,1035941177416278150),(399,579425459774610575093317304514),(401,100063612026934),(412,1049431081818857606),(414,2028466290842674116885172300431366),(417,481935193410887691),(418,614074478779321708958525366294),(421,113263389532298),(422,128656552321162),(433,76171477306278366437310632),(434,16711647413),(436,96768365830279),(439,495439944778072134),(440,495439944778072078),(441,495439944778039310),(442,495439394686681102),(443,118208171483271),(445,72846340961487381637496998),(463,5132063720829809794315479663788201),(465,9298244509316563935374),(471,5132046387855612801634709605466281),(474,1139543209359646889),(480,4612231017210392829981),(484,12470404365078758055954),(485,12470512453668838203410),(486,12214329375),(487,117661972979858),(488,133055135768722),(489,133055269986450),(493,73145878858448118838509682),(502,139104328573109),(505,48384350765126),(506,48384350765078),(507,48384350666774),(508,47834259308566),(509,9298244508215709925542),(515,896316391606640786),(518,563003285574426704),(523,74959230550247482564509726),(526,138553297805468),(528,1085495618804785294),(529,68916704763853643288092819),(533,16711549081),(541,62266542601589535667847226),(542,1139544860908789941),(544,316941969865882273801390252057),(546,56221765636780341953028118),(547,127005405331591),(548,549489738181591066),(549,549489187821797402),(557,1026942225639678146),(558,123314123386407213708361757),(559,4280162600086766542898),(560,1058472370632253579),(569,76473561164705937755898060),(570,138553499295900),(571,508960090112655377),(573,4243188036150737166358),(574,436896998114123801),(575,549501283456376894),(576,436879402505281550),(577,4243233072696968011855),(578,76171182131329593450250374),(579,136351656714294),(580,463918595744325646),(581,3210012709596625575950),(582,1080992567254704207),(585,576514084792107088),(586,517946946456313882),(587,576514084792107040),(588,576514084792041504),(589,576514084523606048),(590,1139531664621772981),(599,106994436563929452900040786),(600,194621209395299),(601,1094503917571096746),(602,8264843959342521901081),(603,1859799),(604,16242262243),(605,125903880405126),(606,563013182924111934),(607,963870381855465495),(614,508963939410526278),(615,71032804631086303169601739),(616,113809252540446),(618,9335174029561348718773),(619,114363102445727),(624,133056142303399),(625,8892326058356624605360),(630,626470506182456906985476997296),(634,1117024664621465768),(635,1080992019110232232),(636,1117020816129196200),(637,1117024664621219982),(639,316950433269082905423695798354),(640,15503540393),(641,12617867407),(652,62871669594184056575180936),(657,9335169527061703041229),(658,626470506366924347722572554434),(659,1139544862251368636),(660,623994626214584623076549796009),(661,557138306461838821665126088838),(668,14352071353534306369614),(670,309521584070648515997811310680),(680,6862891391048831197198),(684,36876480659243698424832029),(692,12416393270),(694,1139544311153205436),(696,1080980472493310064),(698,123709555024025),(699,76473487400253688972427468),(700,134706416558269),(701,1139542662825058485),(715,436899196600541213),(716,6862891391048831197206),(719,138555110064257),(720,113813011087499),(721,132503232184488),(722,16711549097),(723,132502560956561),(730,1053969871657287846),(738,9003105606939358675099),(739,510087516549130302358051610646),(740,121509860958346),(741,554645197788273402609268301841),(743,5132063721132041249219137427275970),(747,10671538191),(750,129207784169611),(753,414381199000559647),(755,76472970819351034407256258),(757,129208119943337),(758,1008893188151312417),(765,14351864145614343323654),(766,1117024664621293710),(767,14942159955973048975366),(768,2474679303029815929396326717145110),(769,129207784546474),(770,80273610948675),(772,508960090381475872),(773,711649014735487006),(774,1135043453593067613),(775,1035908187906162790),(776,69823804952427337207824526),(777,4612181467718820020255),(778,16912957563),(779,136901748301977),(781,1089951383434608754),(784,1080944184179867760),(785,8892357587952868163778),(786,702641815480746012),(787,1116972981198831736),(789,711654513233231905),(791,15705358563),(797,9335079445720152088721),(810,684627416971264024),(816,576527830096896062),(828,1053922586415644778),(843,2040035),(860,56523997397983206578798646),(862,102266662355002),(864,614092012926716688527108096178),(865,130307833077937),(866,927821796849270862),(867,117659825143894),(869,698125016411553834),(870,76473265980763713637466300),(871,139100771786905),(873,391843406298734618),(875,508960089509019662),(877,414381198463688735),(878,38991067771842581175148561),(879,1090000867430719627),(880,391845605254864921),(881,138550546071676),(886,74962293200712161082081487),(900,11812544679),(933,12214329398),(937,67706487482974628923842591),(943,414381198463688733),(944,127007485935751),(945,995409880751382726),(946,1026922431947088043),(951,125356943507627),(953,1008923428546789520),(974,8634112172072002601131),(977,8486344547101800751238),(978,128658297176175),(982,1135033563760001135),(993,131956832059503),(994,60480119693379),(995,8892389116998885998797),(996,72543814313632103021019278),(997,76169041687462014273978397),(998,68727060938811),(999,614090802635468669987398058016),(1000,129206509478033),(1001,8264979067335235330075),(1002,72846193360510446021918877),(1003,136904499953840),(1004,1035930175721955355),(1005,8855148803293056737310),(1006,576527830096863294),(1007,15839617219),(1008,1026940026280878283),(1009,119311374639250),(1010,129205166981262),(1011,1080949679992873053),(1012,10671513742),(1013,1058439931279917086),(1014,87421443227783),(1015,138549069307934),(1016,15704998011),(1017,131957100691567),(1018,574474002032747303366912565270),(1019,409860003831472142),(1020,3579024168757156331537),(1021,8965991420966902775942),(1022,16174743613),(1023,16711975088),(1024,4612231017210728341529),(1025,837771247731761298),(1026,1139543212648366288),(1027,1085497268139466959),(1028,1139543212648317130),(1029,563003285842886688),(1030,1121520012542247048),(1031,13892837523),(1032,1974456),(1033,132506252411087),(1034,1139513522008596634),(1035,118208171548814),(1036,118208171557017),(1037,716157013415608374),(1038,68917073730263064254103705),(1039,13892837530),(1040,963850593868234838),(1041,3357573164031870754841),(1042,819742552953045046),(1043,6715330995444975190070),(1044,851267201528725534),(1045,125909182128248),(1046,819726058198409270),(1047,132506252411081),(1048,138553499295945),(1049,851272699154243614),(1050,436899747296051263),(1051,1035927981665894568),(1052,80273610948698),(1053,118210050646163),(1054,4722803382616336891921),(1055,1134987379708313724),(1056,1008886590141939808),(1057,837749804301860922),(1058,1135009373028253852),(1059,9335079445721628926146),(1060,1040449725382910154),(1061,9335174022963675128002),(1062,9335079445721024839833),(1063,9335079445721964413122),(1064,265742616665235481),(1065,1026942225639629000),(1066,9298276038911934242894),(1067,8412728724089973891266),(1068,7896026206101245640838),(1069,75264524538501884481355806),(1070,118211392823431),(1071,1085491220020134095),(1072,129207784136843),(1073,16980418780),(1074,819735405792378934),(1075,596756016009297069663049056450),(1076,9150593984536427307062),(1077,1013409982388060214),(1078,8302030238648714092574),(1079,113810125045899),(1080,113812004135051),(1081,139100771524732),(1082,12416393279),(1083,113811266027679),(1084,1053969318881394857),(1085,563016481593065532),(1086,138550546145404),(1087,14315123807345938333762),(1088,1035927981263085710),(1089,16980418748),(1090,837771247597330490),(1091,1080977170870689822),(1092,114363102060679),(1093,10671571083),(1094,87421510426771),(1095,102815008759955),(1096,139100771729562),(1097,118209916428351),(1098,842260551895662682),(1099,129205167063206),(1100,87421510402187),(1101,102815008735371),(1102,129207784038539),(1103,129758144315579),(1104,113810125045910),(1105,16174776504),(1106,5866749241205663326232),(1107,68010194627865137105731722),(1108,601703543339343634069516107798),(1109,4501523518525920698394),(1110,138555109933185),(1111,136355549806721),(1112,123157383282784),(1113,123708951339167),(1114,1135039057694302232),(1115,85765866643483),(1116,132505983885488),(1117,131956831969391),(1118,123708951339206),(1119,995414277253963912),(1120,7637848362908569034886),(1121,8929070911222122463402),(1122,1080992564033478686),(1123,127005875323022),(1124,1035941174596984862),(1125,1053955573106466846),(1126,7600743172038122463310),(1127,4612167953620597448730),(1128,977328953398583327),(1129,102816149545099),(1130,9150670557827942449320),(1131,1089999766509469807),(1132,8486340030308973068315),(1133,67707446794709261122748448),(1134,132506722099345),(1135,396364600662482975),(1136,138553498763357),(1137,138554573168849),(1138,1080987070167130256),(1139,1103485275215413400),(1140,1013422628717961364),(1141,1040445877024571527),(1142,128655344214185),(1143,133056611958907),(1144,126457662529626),(1145,74962293182703810289180872),(1146,1139543212648317098),(1147,139100771778736),(1148,9298244509315087335593),(1149,7600770212331275804806),(1150,118761685803158),(1151,409860003831472150),(1152,132506990280873),(1153,1121528813400072288),(1154,102815008735379),(1155,1135011022429954204),(1156,1139543212648267957),(1157,9335169527060628930717),(1158,131949046661206),(1159,138554371817676),(1160,7651246166),(1161,131957100494959),(1162,102816753819802),(1164,129205167063182),(1165,113810125037703),(1166,123709555286161),(1167,8892375592454631850127),(1168,9298275992726473170974),(1169,752161617823416390),(1170,6789163014883785252999),(1171,55616786497414924738887814),(1172,13892837526),(1174,16711041110),(1175,8053997654),(1176,544965794837291033),(1177,7651115062),(1178,576527829425578046),(1179,70376932360251),(1181,4612235524110098776114),(1182,4464503913093844484121),(1183,6826056482683796021274),(1184,562982392370028573),(1185,1053944578527314058),(1186,752184154858643506),(1188,9298244482926741102748),(1189,16242229475),(1190,8707921663066442907825),(1191,963870386419859479),(1192,8892357580805304344770),(1193,113810125013127),(1194,11812520075),(1195,1026924631440097448),(1196,16710811702),(1197,4501523521823851372599),(1198,4243165518152532975642),(1199,15101239507),(1200,517946396499173398),(1201,72846488553454369823391887),(1202,139102986346675),(1203,11409891470),(1204,391843957598208031),(1205,1049409090042396728),(1206,4612231017210325729309),(1207,1053944578527420558),(1208,70728027219216661935603818),(1209,481935193277063182),(1210,1040449725315760270),(1211,11812552719),(1212,8412710712439907877058),(1213,114363102478495),(1214,74962293209726508034818248),(1215,9039931536143424225474),(1216,8412728726839155589314),(1217,124807120625834),(1218,9187505493132019597506),(1219,8412710712440109154446),(1220,4612235524110098907218),(1221,8412728725739174199490),(1222,138548934877277),(1223,71633577741666679998275676),(1224,1049399193229639718),(1225,129203757498507),(1226,113813011087519),(1227,1085491219147604166),(1228,13893132447),(1229,1022419930287661190),(1230,2039977),(1231,1482928),(1232,995412079573180603),(1233,1080977166776877137),(1234,1116996073896181912),(1235,8892357587952331268290),(1236,87421510361227),(1237,1384601),(1238,7969961800084342595720),(1239,15101264077),(1240,1117016417008984216),(1241,1139543212648112304),(1243,1094477526070542490),(1244,15101296841),(1245,1974329),(1246,414381199000559645),(1247,8855364983771751915550),(1248,265729972281491478),(1249,1117024662808698958),(1250,136355549028442),(1251,131953878589552),(1252,11409694862),(1253,3210012709596625584153),(1254,123709823754385),(1255,4501523517975896342554),(1256,3948067152569081397327),(1257,132506990739625),(1258,576523981403512894),(1259,1117015864971165825),(1260,129203757637771),(1261,623996742093032377856596476104),(1262,8412728726838417309849),(1263,134702725243050),(1264,2914864804417272758289),(1265,309521584070648515997811302488),(1266,265729972281516054),(1267,614090803521236687583271567416),(1268,1080990366889271354),(1269,914299450343251994),(1270,114363102093451),(1271,900821639964467334),(1272,936862535235395729),(1273,436896997308817433),(1274,2914864804417272725521),(1275,125356406628520),(1276,576519582283063358),(1277,1139544862318485692),(1278,1117024659587473438),(1279,87420973473808),(1280,16980050077),(1281,3800425643785434161174),(1282,129205234262170),(1284,12550865053),(1285,562982942729912346),(1286,544997684231815238),(1287,1089972825924771954),(1288,1139513522210095258),(1289,8412728728488221622417),(1290,139104597278901),(1291,1035927981263011974),(1292,44131105699797611298676765),(1293,576529479162880062),(1294,9187505493131415617730),(1295,562999985160208413),(1296,9335137994166656237762),(1297,1117024664419311718),(1299,4722911482202070376473),(1300,139103322177693),(1302,16174940329),(1303,109412078436487),(1304,16712081577),(1305,9150233649832362909775),(1306,4243215057748501389391),(1307,130307229155533),(1308,544999334170386520),(1309,75264044999739703767351453),(1310,1008909681228447777),(1311,8671005660219488985293),(1312,4766935778193287541307972288839874),(1313,4612194978517701885969),(1314,76472970819354333613318338),(1315,9150548930945954291766),(1316,1139544312227045589),(1317,15101239504),(1318,102816283861146),(1319,102816283877533),(1320,132506252288153),(1321,10671538315),(1322,436897548205604886),(1323,139104932823221),(1324,391843406298734606),(1325,8855279415932480438384),(1326,3357699264821437128733),(1327,9335079445721628819601),(1328,10671472667),(1329,70730646882077102776246406),(1330,1053956675907190982),(1331,5132046386344455527119172654457026),(1332,990879339733221515),(1333,1053956125547028618),(1334,66498742214450520209424524),(1335,123708816728209),(1336,8486466158036507517062),(1337,12507189738243388162054),(1338,508960090113040416),(1339,3357699268669660700697),(1340,1089973926375932043),(1341,2914864803867382726673),(1342,16644497536),(1343,15839289450),(1344,1540153),(1345,86869673861150),(1347,1053929179525505054),(1348,1139544860908806301),(1349,1139543209359573161),(1350,873795096142897298),(1351,2028466291749552967052931537059858),(1352,873801143523885190),(1353,138554573062273),(1354,576523981604872254),(1355,113813011087375),(1356,1135039063265132731),(1357,76473265980772509730488508),(1358,6862837357200896417807),(1359,4501528034770401583191),(1360,15772459214),(1362,562999986703556637),(1363,1117024664621359272),(1364,1062978719844114637),(1365,56221765744885428398841878),(1367,9335079443521531822237),(1369,1134993974026280990),(1370,450653698544249363225538453530),(1371,16174776465),(1374,1094504467595583690),(1375,8006404891980710993951),(1376,139100771664026),(1377,73450951463264434129584322),(1378,1089975025887764626),(1379,8929066404872709161106),(1380,1139543211440201929),(1381,4464621029226963197977),(1382,563016481593212990),(1383,8892357587952868188354),(1384,1139543212648308937),(1385,65289816507438526236926088),(1386,123708951314577),(1387,563003285104230429),(1388,16174743697),(1389,9298240006267967611082),(1390,1085496717980852429),(1391,16711704662),(1392,8486479672687237652682),(1393,9187505493131415535773),(1394,1053965466496622688),(1396,716156463526002742),(1397,1058460275534192779),(1398,623996742093032377856596467912),(1399,1058460275534569670),(1400,76473450479740094625972418),(1401,1117015867454570701),(1402,136901412306998),(1403,113812742332555),(1404,3357699267022003896351),(1405,563017031751680062),(1406,70376462598203),(1407,132506990731433),(1408,1094477525197996179),(1409,129207784521837),(1410,806211411226935378),(1411,7379494858986439647366),(1413,68917073748281861346967709),(1414,100065759191064),(1415,517972787932577842),(1416,4243161012903637934105),(1417,8412728728488221728962),(1418,100615985512595),(1419,37783396492984789552783385),(1420,76473450479740094089068732),(1421,138553566240924),(1422,74962034905761082764812440),(1423,1135009371282956318),(1424,4243165518152532975645),(1425,9335174022963675136194),(1426,27505977261037230997348369),(1427,68727060914238),(1428,1139544311153000629),(1429,1139544312226742453),(1430,596757225045801650684908077250),(1431,517946396431925270),(1432,75264044999737504878420162),(1433,16443211957),(1434,98416962224275),(1437,481935743771074586),(1438,113810125013137),(1439,118208171581587),(1440,7969844721339317035158),(1441,9150422813659485626426),(1442,138550679920694),(1443,128655075270710),(1444,129758144315531),(1445,6715331001493094449206),(1446,1117024664621293736),(1447,16175112368),(1449,614087778549924109351291125790),(1451,129205167079578),(1452,4612231007314720849945),(1453,11141259406),(1454,124807925784691),(1456,1117015863091470423),(1457,819723858168487990),(1458,4722803379867624931353),(1459,1062978719844016334),(1460,837769594638655542),(1461,123615100291544634567647238),(1462,8412728729037172129949),(1463,102816485294234),(1464,463919145969926223),(1465,6715330993792620306486),(1466,16175014089),(1468,1094478076094881962),(1469,16175136976),(1471,132502292406414),(1472,100067639099446),(1473,6899902026121131114550),(1474,963853886832238615),(1475,1058470171071824010),(1476,111611101757579),(1477,119311441322126),(1478,123709823770769),(1479,11812544665),(1480,11342651537),(1481,12617949337),(1482,12147990681),(1483,12349513885),(1484,819708464468508697),(1485,851280396406726710),(1486,1049465169229701254),(1487,614090803520939407124495532062),(1488,127005405561001),(1489,1117015867252736089),(1490,103366643761299),(1491,66498447057536491931697290),(1492,8412728726838685819080),(1493,100615985537171),(1494,563012083009577022),(1495,544988887132012576),(1496,3357586662186302021646),(1497,139104597409853),(1498,6309335972843526832202),(1499,1085497266461343889),(1500,67707778714526292569571424),(1501,873796744135131270),(1502,3800425643785434095641),(1503,5839020054),(1504,873778601589293190),(1505,1499305),(1506,1135009373095329948),(1507,1080981022584717456),(1508,118208171458695),(1509,968361341193633816),(1510,1139543212648169648),(1511,963870386017198219),(1512,68917073748277462763585693),(1513,68917073748281311054282909),(1514,102815008792726),(1515,1040445877024710791),(1516,436899197137412125),(1518,126456320450662),(1519,8486020236247892090902),(1520,265729422391451670),(1521,132506252443793),(1522,1049465171377447046),(1523,87421711663243),(1524,963885233048445062),(1525,1135039063265132714),(1526,1080990369439408224),(1527,133052786163728),(1528,133052987932786),(1529,125356406612103),(1531,8412589094907325849746),(1532,102266796490815),(1533,125356406603944),(1534,837769598330011711),(1535,12080971866),(1536,6863008530825745580095),(1537,837769596048105535),(1538,579425459516324627911827079302),(1539,39881018436209064592321521976013946942),(1540,10671562887),(1541,102266795933759),(1542,8634085150470546735193),(1544,14361845782),(1546,517963990832963606),(1547,98967322083358),(1548,9150593984536293736537),(1549,8929233021562488823895),(1550,98967322034200),(1551,34156102417216049057505294),(1552,1135039612953886896),(1553,842260551761551502),(1555,576527829694210110),(1556,136901614092318),(1557,102816753819818),(1558,1035929631335964806),(1559,12416532649),(1560,851249057170874460),(1562,87421510402183),(1563,8486335539904827965599),(1564,1080977169931051089),(1565,9298248963432396005392),(1566,8264857502583775559738),(1567,1026924631440097433),(1568,72846340947976033335263408),(1571,1089973375009251358),(1572,9335137998015349260457),(1573,1008908581582118970),(1576,86871888846983),(1577,118209983070266),(1578,1139543212648366256),(1579,15235186856),(1580,4888640139939974756698420328022192),(1584,1135030815652741276),(1585,6493956555211755569288),(1586,2287661995112265916430),(1587,12550865077),(1588,127004197142558),(1589,128104917180558),(1590,15637749902),(1591,6789199049178161004692),(1592,842274296663621662),(1593,12550660235),(1594,1053956125748215946),(1595,16712081522),(1596,9298280541963685331113),(1597,16711647385),(1598,819754099503513663),(1599,102815008710798),(1600,1058470171071963274),(1601,91819892392071),(1602,1058448727440736391),(1603,129207784521915),(1604,102816149659787),(1605,6161928673233353097294),(1606,7158183480143924879494),(1607,1085467577835462710),(1608,8855364996965891448886),(1609,819754100107386934),(1610,68917073743778261719703746),(1611,900812294585450633),(1612,8892123369431062618246),(1614,87421443252359),(1615,128654941421674),(1616,396364600662482969),(1618,125356406538407),(1619,4722929486155488034848),(1620,1139536062601134248),(1621,4058747614811778531342),(1622,4722803382617142657056),(1623,9298249016208954138736),(1624,10671595659),(1625,8855450582408893153424),(1626,125356406562984),(1628,914291202865094726),(1629,10671538321),(1631,1008893188419747873),(1632,1089956880120168541),(1633,1139544861244358813),(1634,9150404784419448447030),(1635,8265069165717538734161),(1637,113261778632782),(1638,16711647401),(1639,7490224873471770607772),(1640,4243161012903638130713),(1641,1058452577677959344),(1642,138554573152451),(1643,12215107647),(1644,549472143847800858),(1645,8412724202895408595037),(1646,851249056633938012),(1647,463919145969901590),(1648,4464630029828476837910),(1649,1974501),(1650,47153494062834282639663137),(1651,702645114417979425),(1652,8117486230120816607376),(1653,1053944579198402698),(1655,711654509138894875),(1656,8634008573884658434183),(1658,963870386016215063),(1659,1008885483583037465),(1660,6198795138680744058911),(1661,133053323354226),(1662,126455918166118),(1663,72846451650959024357777614),(1665,136904499994800),(1666,1049465169229775018),(1668,1540241),(1669,113261912113215),(1670,9150688561780017922200),(1671,1089973376486015099),(1672,1085495068646301872),(1673,1116958684795871261),(1677,1139517370903290013),(1679,87421711753363),(1680,10671571089),(1681,9187505493132220924098),(1682,129204428611723),(1683,12349472829),(1684,87421711687819),(1685,106665178554525),(1687,123709555335313),(1688,68917073725759463754014865),(1689,8412728726287990104209),(1690,8412728714190879137937),(1691,113810125013019),(1692,8412728728487684751513),(1693,9335174022963675021457),(1694,8412557569709195903132),(1695,544999333096521784),(1696,1974460),(1697,138550948790428),(1698,1035930177131929702),(1699,11811512359),(1700,66498447197165125025112208),(1701,1080966173405634672),(1702,1135039059573670017),(1703,75264524628598619060584605),(1705,123708548259985),(1706,770182610516664346),(1707,9187564041576979857602),(1708,1013427026764472460),(1709,8412728728487013326993),(1710,16711590045),(1714,16913350779),(1716,6973711533059362496566),(1717,680106771759169623),(1718,9298240006265417195696),(1719,73146727413159314472566810),(1720,113811265994887),(1721,1135044011402666113),(1722,113810863366283),(1723,1116994970424639603),(1724,1094487969752801310),(1725,16913416315),(1726,113810863341703),(1727,131948845293658),(1728,594273482669042598636180127761),(1729,1116946039942357079),(1730,8670987631525918654620),(1732,8412526037914063437979),(1733,16242262139),(1734,128656685883470),(1735,8634085146070889529406),(1736,711654513434574991),(1737,1080949679992332315),(1738,2287535890473804767246),(1739,4612231007314721300512),(1741,6863008500583537827867),(1742,977344347165614102),(1743,123153557487675),(1744,2914864803867114258449),(1745,4612235521361185693788),(1746,995412625906122888),(1747,1094478076094881946),(1748,138554572234864),(1749,98967322066972),(1750,131953476305008),(1751,102265185591326),(1752,1135035756072149085),(1753,3579078225698190778397),(1754,38992100915650535166238770),(1755,1049464069583937707),(1756,6862891410292029530143),(1757,138554170097787),(1758,36573806509518714615291935),(1759,1053910490579599466),(1760,139100771713177),(1761,139103456174248),(1762,9150593984536695742522),(1763,136355146326136),(1764,128658296496230),(1765,1135009369000501275),(1766,1507497),(1768,16980025497),(1769,1053965470590263392),(1770,138554706968699),(1771,1053944576916668455),(1772,579403090403642558215566393375),(1773,15368953979),(1774,3357586661636411891726),(1775,16241868923),(1776,102264782938136),(1777,102266796204086),(1778,711654513232846881),(1779,1139543212648358057),(1780,8855473044873370263623),(1781,711652313672720417),(1782,1116994970222583835),(1783,86871888060443),(1785,98967321968656),(1786,6641584557044945133601),(1787,9298122867041077305433),(1788,98967925956720),(1789,16711491729),(1790,118208171499662),(1791,8929151952371149709393),(1792,563016481660272696),(1794,103915124400218),(1795,70729023113682817101586454),(1796,8892371089404491858087),(1797,113262180917326),(1799,1135039612953878697),(1800,131953677729904),(1802,73148276741502573050716192),(1803,1135006073419161715),(1804,139103926231197),(1805,8892344074954157342896),(1806,113810125070475),(1807,7896044216647773003834),(1808,7895909108658951888924),(1809,56220806559247735596744762),(1811,6862873421734660751393),(1812,16980041909),(1813,837753101829955608),(1814,102264246067216),(1815,67705712670180088998838368),(1816,614090803336724210853124178064),(1817,9150548933144977547322),(1818,4612231017210325721117),(1819,837755300987248698),(1820,711652313672663073),(1821,1117024664419237999),(1822,9297870667660967288857),(1823,8855148809891132743705),(1824,1116996623987441784),(1825,1089975026223218802),(1826,73144735016180566809247776),(1827,8412728721890614984857),(1829,8892357587952868016281),(1830,133053188816998),(1831,73147686842055714153578574),(1833,4169428079254035374094),(1834,544988887400505424),(1835,8928940288138948984946),(1836,8855473063568490938479),(1837,932332543839125638),(1838,4464630033127280664598),(1839,6899798441129537486876),(1840,9297843626821280489496),(1842,1089999768120082543),(1843,1135035764393869423),(1844,1035951073422860384),(1845,837749804301860987),(1846,136351925100664),(1847,9150427321111833264248),(1848,8634112134683976319087),(1849,74962293200719307437891782),(1850,76169189261416255499747360),(1851,1035941176476033082),(1852,7416487435122425118868),(1864,11812298791),(1866,42041866001036290677757897717763932354),(1867,13960339651),(1869,16175112400),(1876,833229156942012438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8a454c8a9021d 0xf141fc8ce10612 0x43c45486fd0647 0x63c32b80e5021a) (w 0x2d2c0468c090dde 0xa0c04c86eb10d6 0x1bac19186568507 0x17e441643238132)) (q (w 0x2d2c5ec867a905b 0x2ba40c5486b878a 0x1bc4604886b1116 0x21aa454c6ef0506) (w 0x3940c7818b011a 0x1bc437788a90646 0xc8c377486b8506 0x2e0c0c5832381ca))) (q (q (w 0x63a454c86b0dca 0xc8e454808d0646 0x1b941918c090d71 0x424413432390d6) (w 0x1b9235cc18d0316 0x20b435c8b8315fa 0x1bdc29b82830de2 0x1bac191810f0b16)) (q (w 0x2345e446b98132 0xc8c08786b910d7 0x15f443483f68647 0x1bdc18482830b0e) (w 0x26437586fd0b0a 0x264235cc3231266 0x86c105854f038a 0xe341c586310df6)))) (q (q (q (w 0xa0c378838916e6 0x161437b83090a6e 0x24cc04c86eb0dfa 0x39465d40998646) (w 0x2d2a48bc6b91153 0x62c0c7867b011a 0x245c318849b0346 0x21a435c80e50132)) (q (w 0xc8c37e85870afa 0x26614186f1105a 0x21fa141c51d113d 0x214a191c393072e) (w 0xe0c1c283938652 0x1764224877a872f 0xe5c3ab836b089a 0x63425284a7026e))) (q (q (w 0xdae03583890f36 0xb6c4cf81d91969 0x191c10b82090416 0x1ae6035879b00e2) (w 0xe142528393094d 0x1e6c35c87570706 0xe241b586af00d6 0x11ac571859e86d7)) (q (w 0xe4e252879b0e7a 0x1cf42138a450b3d 0xc1c24546b98f36 0x122a416c4370cda) (w 0xdac0bb85df1c7e 0x2f2245c3890726 0x65407a86471bf2 0x364c6e8817f0306))))) (q (q (q (q (w 0xe4c347848b0cda 0xe241b585df0b3e 0x177c41684a6817b 0x2f41c4836b02ee) (w 0x1e6c39e80bd15c6 0x1ae425340bd8712 0x2ef43ab436b894a 0x1bec2bf87a715c2)) (q (w 0xdac20587690b06 0x26141aa84370cda 0x1294253879b0e7a 0x1ae67148e108917) (w 0x1c5c16d813d127d 0x36b415882b90422 0x20b62cf85d9134a 0x1edc2c28cdf0f4d))) (q (q (w 0xfb438b813d12ba 0xe2426b8757105a 0x19b437d80eb0b3e 0x213c4ee83290d72) (w 0x1dec245859f08ce 0xe4c226840b0d1e 0x2f435784a5094e 0x1e6c39e836b0ed2)) (q (w 0x336205ec7890712 0x177c04f436b8562 0x122e5fb82068727 0x112235cc8c5020d) (w 0xad45c9482d8276 0xcc52c489f9a7a 0x1c5a48bc6fd0d62 0x2e82495c77b028e)))) (q (q (q (w 0x10546504933842a 0xfb43b288c29273 0x1d9615c82d905ae 0x125a49fcb270f7d) (w 0x26463b589478822 0x145a099c0f50265 0x1ef24dac34903e6 0x17c42f787b718ee)) (q (w 0x2896568884e940f 0x1982167c2cf01f1 0x1c6401a87b111de 0x23be29883708cc3) (w 0xb5c0ef825517e1 0x78c4024a2b85b2 0x24543b74805979a 0xafc1568a01122b))) (q (q (w 0xf45694a85829a 0x2a8e23584a4807b 0x2e9410c83ed17ed 0x2ab615c81af19a6) (w 0x2ac60f887410f3e 0x1f9455cc4df1295 0x8240eb87e49577 0x2ac46ef4ad383e2)) (q (w 0x2e1a558cd7b1b16 0x26cc58c4ae79296 0xb5a584cbcd1367 0x252c6404b199186) (w 0x377c0f88aac966f 0x1ca43ba8d8b1af6 0x36422dbcab10b6e 0x9243b74aad819e)))))) (q (q (q (q (q (w 0xcdc4bc4ab185ae 0x34a4bcc12b025e 0x10d42e7405580aa 0x116c27140d38862) (w 0x138e28e8a7e8863 0x19a259cc5b7020d 0x2d4635587850336 0x2d5633985ad0cdd)) (q (w 0x2d7e5b68a6f1a45 0x13a0dbc309036d 0x30543a6404f86b2 0x2acc353435997be) (w 0x30e466387889567 0x2dde0f8851096e7 0xc0a587c3c5161d 0xecc1d387510e42))) (q (q (w 0x2e0e74b872096fb 0x1ba4375885715c5 0x2f6e10b82da977b 0x2e8427285090b69) (w 0x2f7e57f81cd09de 0x60e0bb82cf0305 0x17632c8e1f00b9 0xbc5e080571181)) (q (w 0x96c40f818f0192 0x3e44ca80931332 0x303e12d801697eb 0x210c609c02d12a5) (w 0x210a612c0350692 0x207c0c78059005a 0x3522619c093006a 0x207c0ac8b970582)))) (q (q (q (w 0x83402d81f7068e 0x24c388822d1866 0x30ce4078035042e 0x207c09b84490e15) (w 0xcec2f28c33089a 0xc453545e5806a 0x82c01a8c251086 0x24c2f2820900b6)) (q (w 0x3e45fa8c0f101e 0x62a2f2c25b1a16 0xe4c3a54bf581ca 0x2ac40f43938bca) (w 0x29c22f2c999042e 0xe4a538c057118e 0x27e2ef809f079a 0xe4e17382e9070d))) (q (q (w 0x30961c383530709 0x9aa2b5c56b0a4d 0x1b8a619cdad0bea 0x1efa61cc26b0bde) (w 0x2b244274a07940e 0xe9474d8847094a 0x310e1d28b831593 0x3a6a622c5ef0eb5)) (q (w 0x13cc62c4c4d874a 0x313e04f810689e7 0x1eca278c4f10a9d 0x131465a4c598822) (w 0x87414582d298b7 0x1dbc10c83ec98bb 0xae40d782d91106 0x20fa62fcd650fe2))))) (q (q (q (q (w 0x123264dc6790b5e 0xbf43e3448d86ce 0x32860aa8e5e8f8f 0x2aa1d6c3ad16f9) (w 0xd463240ab801e 0x17de2fb8a7c96fb 0x25f2218cb4f0861 0x220c366497d9d36)) (q (w 0x2ee05d809e8d9b 0x27a60fcc1f013d 0xbc41884a039406 0x23ce17b88f28623) (w 0xeba294c1e70a51 0xbfc1cf43af837e 0x31960e18200873f 0x34a376c5810dd9))) (q (q (w 0x14453840d3886e 0x11060cd844094e3 0x2ef2050c2150141 0x7c41274bbd8dea) (w 0x6e01a801a849f 0x20e1d380830705 0x17da651cd730b3d 0x16b449d45f78b26)) (q (w 0xc4617d83109277 0x23ca65bc5f50fb9 0xbcc1cf48f385fe 0x29c60018a70873f) (w 0x8f265ec3a519fd 0x1b4c087423d810e 0xa2c14380069993 0x2b96572878e99db)))) (q (q (q (w 0x33ce39b85bd0e05 0x1b0636082ed0ac1 0x33fe39485bb0e71 0x1ab2680c6d30dfd) (w 0x2e543b74a839506 0xd5e1ab85d49a0f 0x1dfa05eca330179 0x28ce349864b164a)) (q (w 0x2c9632685ef0c95 0x30ca594c2c31651 0x7d42cf8e291786 0x220c65441f594fa) (w 0x12c0704a7d8572 0x1acc1e2893a81c3 0x654342493b8d4a 0x1a4c2fa868e9787))) (q (q (w 0x1c5c2fa871a9953 0x34562c181f49a17 0x345e34a85f10d1d 0x1c322e3c0350b8d) (w 0x198a68cc78f0b66 0x12642098df708a6 0x199268ec3ef0936 0x335a25acde5096a)) (q (w 0x22745694d239a2a 0x26ac5a84d2d9902 0x15346db85489aa3 0x1526301851f16ce) (w 0x357e33180e70ddd 0x1a843a681470e0d 0x358e411865e9ac3 0x359e002800b0129))))))) (q (q (q (q (q (q (w 0x1c026b9ca931b1d 0x335c34c86ef0c26 0x6e22a801a8c27 0x2fe22a4c5490625) (w 0x358c3834bf99a2a 0x335e350874d0dd6 0x1b5e1b886d7198d 0xb1a663c4530eb9)) (q (w 0x331c3a642c78ade 0x331e10a89f68adf 0x358e3ad85370f55 0x1e5a6bdc5870b6d) (w 0x8326c3c7750b76 0x2e5465f417382e6 0x145a6c8c5ed1b1f 0x34ba62dc50f18b6))) (q (q (w 0x2c6c1d380831752 0x25f421284a08107 0x21dc04d854a9753 0x184204dc0931232) (w 0x14422a5c50d03fa 0x15142a5820d09be 0x135c21089950136 0x33043df409b8126)) (q (w 0x14466f487568843 0x1d022a5c1c50419 0x1c02660c7050b72 0x116c5964b6996d2) (w 0x345408743e387c6 0x1dd42df8710965b 0x19cc2d986589b33 0x1d242d987049b6f)))) (q (q (q (w 0x3f400f818e9b9f 0x13c610a84f09bbf 0x37a631985b30c99 0x39b46f8c57d0b6d) (w 0x1c0088e6a9bef 0x26ac2f64e03801a 0xa7c617812a9c1b 0x1ab2063c0cb018e)) (q (w 0x2692708c0f9164e 0x384435a4e139a2a 0x1fac6174e118d5e 0x7640f383fb1c22) (w 0xad410b8bdb182e 0x105466f47eb8526 0x387e351894f1c23 0x2d7a3f5c2b90fd5))) (q (q (w 0x34225afcae30766 0x113420b47eb8fd6 0x354c4294e258d62 0x38a656a8d2f1ab6) (w 0x194271fc1d10419 0x26e44bf4e1f9c3e 0x34c24bfc46b1452 0x29be537898b1302)) (q (w 0x90250fc227143d 0x8a413f4c7798ee 0x3e435c42298d5e 0x1ad435785f110da) (w 0x1ae6354869f109e 0x34c61e289bd0d35 0x1a6c43d82b10471 0x8e4111893a8473))))) (q (q (q (q (w 0x1acc71a858b0d46 0x19d4352844d0afe 0x1ad42c286b116da 0x1ae4354869f109e) (w 0x16142bf8e248473 0x1aa434f884f0d6a 0x38962c5810e8d73 0x8e435c82b11a81)) (q (w 0x1acc61882d88473 0x213c35a844d0432 0x2e7c354869f0d62 0x1acc11c865104ee) (w 0x1a7c42789210482 0x1ae634c86b10d52 0xb625cfc0f90fb9 0x305a618cb93040a))) (q (q (w 0x30c415a8205171e 0x1a6c35c8b9f0d5e 0x1ad4352886d1c6a 0x8e43558b6d0cea) (w 0x1a7c42782410d66 0x1ae668a86b10d52 0x3e4357852f04fd 0x1a7c42786b510da)) (q (w 0x9fe11c86ab0d52 0x1a6c5188c2918e1 0x160435183c5137a 0x2db433a86a5089a) (w 0x1ae435886a90d3e 0x2324083427f84fe 0x28c62be827e8d73 0x31dc43680f90d71)))) (q (q (q (w 0x154c354869f109e 0x25f235cc23904fe 0x1ae41d28a4b0536 0x28c411c869f0d52) (w 0x21b435a827f0452 0x1a7c35480f9109e 0x8a6297879281f3 0x119c231884f0ae2)) (q (w 0xe5c48e42399176 0x8e41d082fb010a 0x20b4355429b8f86 0xbec19488468d73) (w 0x1aba194c7c30472 0x1e4e347877b1762 0x2b22194c2e70651 0x1492416c32905ce))) (q (q (w 0x20b43d2851d1542 0x2892194c2e70652 0x13f428e8aa114fe 0x1ae434545258f4a) (w 0x310a35cc5e10eee 0x1e4a292c52506ce 0x11ac22686b90a5e 0xdfc19d84d70bd2)) (q (w 0x8e41d0838500d6 0x1ae629287c30652 0x135c35c884d0c55 0x8e414d82fb0742) (w 0xca429287c31176 0x2864312423988d6 0x3c009869f0537 0x65434443298012)))))) (q (q (q (q (q (w 0xca442686a90c82 0x85c05845258c56 0xe9c0428ad5009e 0x41a027c46b0a4a) (w 0x29f463e85f51b32 0x64c3338d151056 0x6fc35486890f36 0x2c611c846b0382)) (q (w 0xb0c10b89ab17f5 0x1e403445259a12 0x17c0f280b3016a 0xb0c292865d183a) (w 0x11ac684821717b6 0x2c40c9846708c6 0x11ac33f863a80d3 0x1694708869280f3))) (q (q (w 0x85c07482c31b56 0x14c03c864f1a12 0x1a2c33f805f1316 0x118c23580690d02) (w 0x1a6058804f08ce 0x2f6c6148e1f0d65 0x17c4c5863b1a2a 0x1a84233869f08c6)) (q (w 0x2c403486ab009e 0x37cc0ca8daa809f 0x18ac4d58dd1182e 0x213a027c46b009e) (w 0x6fc14589dd007a 0x119c231846b037a 0xcc42a384f6807b 0x1e600181fa80d3)))) (q (q (q (w 0x2c638b852d0e29 0x2ce1568aad0551 0x19f205ac0711bb9 0x213a198c13b19de) (w 0x149623586890cfe 0x1ae63888705109d 0xcc645b83310e15 0x1e4e32281950d19)) (q (w 0x5f407a8ab50dd5 0x20b62fa87bc9057 0x21b668a82c51349 0xebe28e8a49075d) (w 0x1bba45bc1471aa9 0x31445634a199b36 0xcfc4774a25800a 0x2a9c5a684a691df))) (q (q (w 0x292668a80169463 0x10f253fc0350b31 0xba428b443d84aa 0x1dba550c1f105da) (w 0x2a9e15582ad0462 0x2bba556c28918cd 0x15b21ffc98107fe 0x2144358456d88da)) (q (w 0x2be22680ae956b 0x83450b803100f1 0xc9405c40798126 0xc9625b85168173) (w 0x2b5628581ff12c5 0x2d5a577cb6d0949 0x2aa41894b9f8ff6 0xad46d343138a3a))))) (q (q (q (q (w 0x2de615a8b789553 0x178a0f4c1e90671 0xd242d04339878a 0x1594113845e8bc7) (w 0x30c62298e549763 0x112a223c08d088d 0x10445d74c43828e 0x319e1ee812c975f)) (q (w 0x13d427c83351025 0x13d620883f2866b 0x2d4a49dc93b0d69 0x5f43584b539242) (w 0x2c462058b1098e3 0x319a4a8c9511ce5 0x367c3864c6787c2 0x198c2d8867298ef))) (q (q (w 0x2d261a48b4898fb 0x1e8e001808b0f45 0x1a12677c30513e5 0x17dc0e94d998b7e) (w 0x1f326cdc02303b6 0x162c3454d9f8a5e 0x2ec43424da78a5e 0x16343454e118d06)) (q (w 0x19f4708867b0a5e 0x15942d68a9e9c23 0x7c45f584ab0d0a 0x1a346d386831c22) (w 0x1a4c29d84bd0a5a 0x207425144bd8b82 0x4243134683894a 0x69400a481d821a)))) (q (q (q (w 0x2a7e084810d1796 0x15325e5c1eb0539 0xe741a3851f129a 0x25361608010873b) (w 0xcf430e8567095d 0xd061a0833f0bfe 0x634445808d1085 0x177c0d0816a895f)) (q (w 0x3f401b818682d7 0x68c24b4187811a 0x21d42ef8bdb0c66 0xd4229816b0cb2) (w 0x159e2bf8dc482d7 0xfbc247803502d6 0x1c4a0b5cd15002e 0x345401a816b002e))) (q (q (w 0x43c5248c5282d7 0x5ae68a803502d6 0x15942cd825f1829 0x123c2ef871b1b8a) (w 0xd468a86e5021e 0xd438c857f04bf 0xd452487130b0a 0x63c0868c008b37)) (q (w 0x2cfc2578c030296 0x5ac2cd8a490cfa 0x5ae68a8d23006a 0x2f2450b81f31085) (w 0x12be68a80351806 0x20f22cdcdfd1a45 0x27c22985df0346 0x187459f867c8c3b)))))))) (q (q (q (q (q (q (q (w 0x12bc2cd80810c66 0x5ac2648d23006a 0x1876244809e8b37 0x17a41b7840d0679) (w 0x28d219ec09f0612 0x1874037833d081e 0x1ffa037c09f071a 0x97c0378633042e)) (q (w 0x1c4438786bb02d6 0x34542cd810f006a 0x1c240e9406f816e 0x345410b80810416) (w 0xd402e425f800a 0x20d42be8dc480bb 0x1c6412f8633071a 0x114c2478d2300de))) (q (q (w 0x5ac2cd80350992 0x7a42d5406f813e 0x95c12c8187026a 0x10ac16b822d1aba) (w 0x20d4388840b1b8a 0x25c1c6805d10ea 0x1b94229848f1a46 0x166c0878309006a)) (q (w 0x1bc601809f02d6 0x267c35e405d9a2a 0x34941058c010396 0x300c02e8633042e) (w 0x17668a803500de 0x8b45f58b791295 0x1be0f889190432 0x17668a801700b9)))) (q (q (q (w 0xb5c5c98893179d 0x203438d40979a2a 0x19f468a811512da 0x259c0a58b1b007e) (w 0x95c158821703e6 0x2ac116818f012e 0x348c0c687e91086 0x17452487110e1a)) (q (w 0x162c02ec0350b82 0x292401a85850e32 0x35741a28658812f 0xdc604810f02d7) (w 0x25c03e8bc917e6 0x1c4468a85850e32 0x29240c780e5031a 0x5aa04bcd23006a))) (q (q (w 0x1f45f980371812 0x3940c6871100ba 0x25c257810f031e 0x348c01a8a490fd2) (w 0x2d0c501405d9a2a 0x22040f981b11812 0x43c02e87190afa 0x39404b8713095e)) (q (w 0x1c1468a818f0fd2 0x17669180351492 0x25e10c8e530e2d 0x2d0c0b5c0eb1405) (w 0x25c16d88750cb2 0x16143898587021e 0x3454372809f0afa 0x196204bc0350c66))))) (q (q (q (q (w 0x224c43a810f162e 0x345404b87190dca 0x1740358d230102 0x388a0c3ca49006a) (w 0xb5c10882b1129a 0x1c4438d818705b6 0x345460180970e32 0x1740358d230102)) (q (w 0x2b9a0c3ca49006a 0x21c1b381ff0afe 0xcf62bf883683d3 0x25c0c381e90ffd) (w 0x1c4402e806b0102 0x27c69180351492 0xa341448bfc80bb 0x2ff20c3cd15012f))) (q (q (w 0x43a0f4cd151b9a 0x337416b43458b02 0x1c5c0f48d5d1c6e 0x17438a81871022) (w 0x29842244187806a 0x307c0358b971c6e 0x84410b86bd0c66 0xcfc69185b105b6)) (q (w 0x27c01a805d0e2a 0x7a4408871683d3 0x25ac61041e9806a 0x103613985c10432) (w 0x21d402e88ed046d 0x12be0f481871a2a 0x1fa410681d10229 0x2ec03581eb031e)))) (q (q (q (w 0x12bc10b8633183e 0x1c5c28d8a030e26 0x38cc32c80eb081a 0x7a44498875021e) (w 0x1b9438a81870e36 0x345469185df006a 0x345400b805d80ba 0x61e61f82d88177)) (q (w 0x2d3c16d899f01bd 0x7a62e080df9842 0x2b1a206c5f3194d 0x1d62257cd150016) (w 0x1eda28dc77d13f2 0x2824348459b8076 0x2343588d2314f6 0x1d840e88759041a))) (q (q (w 0x138453d8e4e8be7 0x264c3588d2311c6 0x55402880590dbe 0x17cc4cd81b50d22) (w 0x2e941568bef026e 0x17ac4c18e431ada 0x17ce54c894b03e2 0x186a30ec1530c35)) (q (w 0x19235dc08d010e 0x345437e40659a2a 0x203612482d68dbf 0x16dc41ac065020d) (w 0x25ae56b8690907b 0x186a4b6c1e105b5 0xd943b74a358632 0x2986129816c86cb)))))) (q (q (q (q (q (w 0x1ef43c5884b0f7d 0x1e7c2fa81670be2 0x2bc45104a7b8e82 0x11ac51585d295af) (w 0x2c5e21b857495cf 0x10dc6e8857517e1 0x51c0c686b09803 0x35bc3b54c03826e)) (q (w 0x2a061588a80983f 0x1292031c0631025 0x362c41a4c3f9c36 0xf6e72b83da98a7) (w 0x329e2db81671069 0xac44d58a0f05ad 0x1aec642861a941f 0x1d62642ca0502a6))) (q (q (w 0x13944bd8a311c2a 0x834284850b0c22 0x101c086802d0b22 0xcc3db86bb0c36) (w 0x14c403f44079a2a 0x194203880f0eb2 0x1edc3de85f5089a 0x1d642988b3880ff)) (q (w 0x1fc0c78093080f 0x174414487bd0bea 0x77c4738bf10ba6 0x321468a82d705b2) (w 0x283c3db82b100ca 0x222c55c886080ff 0x226203fc07f13b2 0x162c26f8bcf10c2)))) (q (q (q (w 0x27640018d15142e 0x2fa44cc08703e6 0x184205fc019052a 0x1d8447583870a1a) (w 0x2440d5831903a2 0x18460b2849a852b 0x15fc3de85db0066 0x23ae3db852f0f52)) (q (w 0x1dac1ea841103d9 0xe1418783150606 0x14fc32480850fa2 0xe241cc83950722) (w 0x1d043cf873f11d6 0x14c43ac85db0b82 0x14bc3d4857f0f7a 0x91c05f41ed8f6e))) (q (q (w 0x47408f8263008e 0x19439f89170da6 0x1ac437e80f50066 0x2fe37e841504ee) (w 0x244405f884d0cdd 0x1ef40f6878b0b1a 0x14bc3ac87a90afe 0x1edc3a0879f0a62)) (q (w 0x32c41ed40bf80fe 0x7bc25741ed9812 0x231c2c58118848f 0x8541bd42639cca) (w 0x7a218ac4ef039a 0x86c3db41e98432 0x13942a387b68437 0x235c732852d1112))))) (q (q (q (q (w 0xb401787b10972 0x9c3f2437b80fa 0x3245ab4391805a 0xe443a0861b1776) (w 0x21821edc247072b 0xe541ed80511576 0x4dc0aa8c70872b 0xf6e072803300ca)) (q (w 0x235c045818d04c5 0xf6c0f7800b072a 0x20d45608a0684c7 0x362c0f783db04c6) (w 0x224450341ef872a 0x1ec4032851a84c7 0x186c0648263072a 0xf6e3a081ef1776))) (q (q (w 0x324131839518a5 0x1d040f78bbb0c36 0x1edc18a8e4284c7 0xf6c1318e650a5a) (w 0x7bc30d80c9191a 0xe543d884b90e82 0x7bc1ca837a83df 0x1eda131c39518a6)) (q (w 0x8b410c84d5105a 0xae4013879f00fa 0xe540f78263140e 0x17d40328406804f) (w 0xa543d441ef8f7a 0x1940f785b7196e 0x276430d42638f7a 0x25d2131c2630222)))) (q (q (q (w 0x7cc0f78a170692 0x44430d81150d76 0x41a131c263005a 0xc543db437b940e) (w 0x1ec446b8bf10a5a 0x2df218ac1f10972 0x38241c2439580d6 0x101e09e877c87b7)) (q (w 0x7e402280610351 0x1160af8cd90892 0x63a030c17f0d61 0x24c030415f84c6) (w 0x129a030c06500d6 0x24c60f41a9872e 0x2db41d081a91316 0x94c0f788e919d2))) (q (q (w 0x8443db8bf10512 0xb5c68486910432 0x282c15882b305b2 0x7e63a0879f1a2a) (w 0xac416c82190b35 0x16cc03287591416 0x5f2131c5c1140e 0x3912257c0650266)) (q (w 0x1edc1cc85c1140e 0x7e43c5821917de 0x7344cf8bf08a37 0xb043848bf08a7f) (w 0x350c030820b05b2 0x146c13185c10526 0xf6c1c4861084c7 0x235c73280610416))))))) (q (q (q (q (q (q (w 0x135c25786b087b7 0x39940e784db0dfa 0x2f342a7824311ae 0xe941ed878a8487) (w 0x26cc07187bd11ae 0x86415882430f3e 0x98c3df829319b2 0x16dc1b58d408487)) (q (w 0x2fc41618ae686d7 0x28545f843db8422 0x135e13187bf0422 0x98c3df82c31455) (w 0x25ea26dc21117e2 0x2cec19d87590742 0x213c41186b10892 0x136c26b877d089a))) (q (q (w 0x1d043cf8dd10cde 0x8445f88d150dfa 0x1ec46c582630f7e 0x1e2c0b3866089af) (w 0xdac3db829309ae 0x1ea40b2847689af 0x15cc3de8ca70a5e 0x8445f882c30ba6)) (q (w 0xdac3db82630f7e 0x1edc3c580af17de 0x2ad2057cbef06d6 0x1a442db8cd900fe) (w 0x2bc6e883db0cde 0x84437e8bf109ae 0xdac13187bf1a2a 0x1ea4297883c80ff)))) (q (q (q (w 0x1edc53d836b0f6e 0x3bc30040af86d6 0x10c38c4165878e 0x7c418a8e64878f) (w 0x7c40fc8718862b 0x16c0fd41f983d6 0x1ac48b43db870e 0x136e104887709af)) (q (w 0xe12275c4eb1841 0x86a107c20b041e 0x86e1b38dff0716 0x13864ca84e10a2d) (w 0x138419d85970ef9 0x1eda28dc093041a 0x1d6429885738432 0x146e653851b0b2f))) (q (q (w 0x15ce3d8852d0ae5 0x329a28dcca70a36 0x35c0af459b8ae6 0x85c1168d5d0f6e) (w 0x1e7c0498d150432 0x146c34881ed0b36 0x165c019807f03d6 0x1d8430e407f994e)) (q (w 0x14bc3ac87a91142 0x7c410c87b70a62 0x35e013889b194e 0x22840a98a3503f5) (w 0x35c46b8e650126 0x35e65380271136 0x1fc0afc137103d 0x126a28dc0d70e32))))) (q (q (q (q (w 0x306c28d87590436 0xcc07b81090ed6 0x165a10dc167091e 0x4dc653821b1142) (w 0x86e06b871900fe 0x4dc10d86bb0319 0x1fe06b871900fe 0x52405781ab0c35)) (q (w 0x1c640f981eb026e 0x1fc40f887703e2 0x1efc05f8cd881af 0x1a4420382630486) (w 0xcc0f8871901ae 0x21dc0f585e102ce 0xdaa05fc07f194e 0x187445040d7880e))) (q (q (w 0x153a10dc0271912 0x57c1b5420f841e 0x6ac3db821b0e32 0x2fc3d88e650a5a) (w 0x1fc653887703d6 0x57e26c8c54817f 0x86e0328bf504c9 0x71410d827701fd)) (q (w 0x1d6429b87a90cde 0x28207fcca7017e 0x79c4e980a18a12 0xb6459f82db129a) (w 0x3fc10389550c36 0x1edc46b807f0f3e 0x1d6429b87a90a62 0x393207fcca7017e)))) (q (q (q (w 0x86e65387590a6e 0x81c06bc1eb01ad 0x1bf407f869100fe 0x1d6429887b70436) (w 0x1fc29f8ca7017e 0x329c3ac85370f52 0x1f461a40ff817e 0x1efa07fc07f01fe)) (q (w 0x57c6ff814912d6 0x7ac10385a7151a 0x1d0407f81370486 0x1fc2f081670066) (w 0x1ea429887b711ae 0x329c05f87590a6e 0x2340bd818a81ff 0x9c48c81f10102))) (q (q (w 0x2fc46b80ff0e32 0x2fe03f8ca70e82 0x235a07fc0270315 0x7c4105803103f6) (w 0x54c54686bb0c36 0x329c3a08c8901fe 0x7ac121403180fe 0x235c29688770f6e)) (q (w 0x17840b380330f62 0xc438c807f194e 0x2ac72b892881ff 0x12620bdc0bf00fe) (w 0x7ac103815f0842 0x14dc3db87a90486 0x5ec3ac8dff0a62 0x2ac72b8cbb01fe)))))) (q (q (q (q (q (w 0x17840b38033026e 0x2fc0f6807f194e 0x1aea0afc0310e32 0x1edc06b8209111a) (w 0x1fc65387590a62 0x1c6405f81ed0d22 0x395a06bc15f0062 0x35c43b88a103e6)) (q (w 0x1fe0af80bf00fe 0x1c6403f840701fd 0x2fc0f686910062 0x1c64021836a8063) (w 0x114c4c8404383d6 0x13ac3be858b0f7a 0xc541178a110f7e 0x1ac40b380330086))) (q (q (w 0x1ec429687b70062 0x235c73281ab0c36 0x48452a4043994e 0x1bf43b583050266) (w 0x16c0e7858b070e 0x1ac402189550116 0x329c73288d70062 0x73c26d89108087)) (q (w 0x39942998043040e 0x10e65387b111ae 0x6040358919078d 0x244437e80f50da6) (w 0x1ac401980650b1a 0x16e26480430062 0x7ac3be8147015d 0xc4358820900ff)))) (q (q (q (w 0x16c3d485370eb2 0x2e7448f40bf994e 0x225c48c8c870052 0xde4682854e8053) (w 0x1fc28b40d795aa 0xa438c80bf01ae 0x1d644a580310d62 0x1ea429787b70a6e)) (q (w 0x10e0218ca700b6 0x10c2c185f70f79 0x7ac05787188087 0x1d6403082091232) (w 0xcc3d48e650a6e 0x16e6538043026e 0xcc2c684af0df9 0x4dc03fc0310d62))) (q (q (w 0x864021c05b0086 0x14bc03f87a880b7 0x16e653805b0f6e 0x2814157824b0151) (w 0x16c09b804303e2 0x16c01886b1078e 0xc60218ca70ae6 0x35ba021c4c91221)) (q (w 0xd1c4bd86b1028e 0xcc3a0879f10ae 0xc43c5877d05fa 0x1ef42fa8d15014a) (w 0x10c2db871900ca 0x1fe503883c80b7 0x1eda02dc57f00b5 0x137c10640a583de))))) (q (q (q (q (w 0xcc60181f917d6 0x2a6018878b0f7e 0x51c358809303dd 0x15428a81f9015f) (w 0x1c643db80330152 0x129c47187bf0afe 0x112054c0310f16 0x2c6c09e8e3106ce)) (q (w 0x2fc416086910842 0x2f6c5f782110562 0x277401982db05ae 0xc43c587410f3e) (w 0x10841598044817f 0xd9c3df80330d22 0x116c03081a8808b 0x1d043cf804519d2))) (q (q (w 0x7bc018878b0066 0x9441298bef042e 0x7e46178bf1133e 0x375405f87bf0066) (w 0x10c1f784fd0e32 0x1edc02d80a90afe 0x300a022c0310f16 0x1edc38c8045015e)) (q (w 0x1ac2022c77d0afe 0x16e09b8147103e 0xfbc01988591add 0x10c3cf8741109a) (w 0x184018878b0b1a 0x1c6414a805b0066 0x1df42bf80a5008a 0x186c15c8ba4808b)))) (q (q (q (w 0x321c26e85a100b7 0xd2402d406183e2 0x1140f8829500c2 0x18615c804480b7) (w 0x8fc02c85c912c9 0x7c40308a050552 0x16e02d80450b1a 0x1aec30d846b1449)) (q (w 0x8fc5d2805112ca 0x1e2c0f88a050552 0x137c3f282b90062 0x1142c6805b190e) (w 0x334a022c0450be6 0x24cc72187410432 0x2b5a02dc04503e2 0x344405040618a46))) (q (q (w 0xb6c61784ef15fe 0x10c1f782c117e2 0x11410c80310f16 0xb246248bf0814b) (w 0x294022821900b6 0xb640228219133e 0x1862bf806080b7 0x116022821900b5)) (q (w 0x241202dc4310fa9 0x255435d81f7004e 0x9e022820b040e 0x267c01381cd17e1) (w 0x14fc26b820a804f 0x9e01380431a2a 0x19416b82c3127d 0x8643db80450f62))))))))) (q (q (q (q (q (q (q (q (w 0x296013821117e2 0x1fd41fb40a984e6 0x1ef451880eb082a 0x29467d82890cde) (w 0x84437e8bf10152 0x1e2c0328d150432 0x11425c80430062 0xb0c54d4027804e)) (q (w 0x1edc5f88b270f7e 0x1e7c36182190422 0xc43c580650e82 0x32dc3db40438f62) (w 0x2fc42d283b50f7a 0x9c3d480650572 0x11616d899f05b2 0x10c6c5806506f6))) (q (q (w 0x1e7c427837a8087 0xc43c580650e82 0x1e2c02184a51b16 0x274449740438062) (w 0x29601387a90efa 0x1ef42fa8b750f6d 0x1d043cf84a71646 0x2a6018878b140e)) (q (w 0x1edc3ac85f50149 0x2a41c483b10742 0x1e2c3d8804318a6 0x17341b240438062) (w 0x22644dc8b87022e 0x300433786dd0d62 0x281c2fa87bd125a 0x9c4a580330f3e)))) (q (q (q (w 0x1d641d887b705ee 0x1e2c1d986490742 0xce021883d0062 0x20bc4c584330b21) (w 0xc43c587410f3e 0xcc17b825b004e 0x287465b87bc814b 0xcc05287b70b6e)) (q (w 0x1943a0879f05ee 0x9c3d480310f16 0x1ea40328cb68067 0x2b3c2c84065804e) (w 0x1e7c13c8d4316da 0x1e2c019825b0e82 0x86402180270062 0x2f3465e8c54814b))) (q (q (w 0x9c4a580310f16 0x1943db80a50432 0x10e2db85930086 0x1141088a5717e1) (w 0x1e2c3a0879f109e 0x1ef4019807f0062 0x2f92019c5b70086 0x147c285837f1316)) (q (w 0x34442a680911a0a 0x1d043cf8219041e 0x1d641d28e6504b6 0x1edc018878b0a6e) (w 0x9c3d480330a5e 0xc62a18d04804f 0x632013c0270dbd 0x398451c403381c2))))) (q (q (q (q (w 0x19741ff40438b9e 0x313a022c65f0cce 0x19b42fa866b0a66 0x1974333865f14ce) (w 0x35ec33484270ce2 0x19cc2d78afa80cb 0x19ac299809f00ca 0x162c21386710cd2)) (q (w 0x1fe2c3802680cb 0x197c42b804500c9 0x11620f86670cba 0x19743338043004d) (w 0x109420585870ce2 0x10e2138669083e 0x269c479851f1751 0x260421380430cda))) (q (q (w 0x162c20f86670cba 0xd452486588087 0x11429a810700cb 0x19c433685f5008b) (w 0x19ac2c38d8b084e 0x162c74a40a58086 0x107c05289a7084e 0x112052c6670cba)) (q (w 0x17bc021866b0b5e 0x109c33880a50ce6 0x11610c8c208087 0x19a4335853304f5) (w 0x19433986710bde 0x161c5aa8106814b 0x19433886730bde 0x9c4c78b7680cb)))) (q (q (q (w 0x217c2c384b7089a 0x1942f085370cbe 0x17bc3348043014a 0x204a032c6730ce2) (w 0x24d432f40a58086 0x19c433985ef014a 0x19646db8669006a 0x28842c5858100ca)) (q (w 0x196021865d0cce 0x2a62052c58b0cd1 0x368c335858b1296 0x19b40138b550aca) (w 0x113403285870ce6 0x10e02186710946 0x10c15c83ed1349 0x10e2c08d1500ca))) (q (q (w 0x9a054c13d0929 0x19a4297858715fa 0x17d402186590b16 0x160433880650cda) (w 0x9846a382968087 0x16140134065844e 0x52c0a481b0815f 0x35e60a8026817f)) (q (w 0x386227845110fd 0x34a41bb8b3f0ca9 0x4862be802681ff 0x63c68a858b1101) (w 0x195403b818d00ae 0x42465d413386ee 0x19946f2813302bf 0x59e60a86628267)))))) (q (q (q (q (q (w 0x5ee31880710dd5 0x73e32580710eb5 0x86410883ed14f9 0x8fa0f6c2b905b2) (w 0x220c2be8d150ede 0x7be15c880d0572 0x220c0f783650551 0x9cc4b441ef8572)) (q (w 0x19b407586fa83f3 0x198c20a877e8437 0x8be1fb83f9078a 0x29145674243860a) (w 0x17bc3a2424b9442 0x6fc61c42618e92 0x30545ff42638382 0x31143ae427b81d6))) (q (q (w 0x16ac03484a6862b 0xd2616b82db0af2 0x16aa1b5c21f1201 0xb5c1a4857903c6) (w 0x167c2bf8ca305b6 0x19342f8864686f3 0x1c042f886fa86f7 0xde425143c79a2a)) (q (w 0x1aba1bcc59f0afa 0x1bfa1ffc6b50be2 0x101e68a86fb0bea 0x108633985ef0ce1) (w 0x4c473c8025007d 0x15f406b44318812 0x1c042f786fe81af 0x114607380428867)))) (q (q (q (w 0x34541348b351005 0x12be65182da84d3 0x30e2219cd150865 0xe9403144d7933e) (w 0xe0e1d2838280c7 0xb9c17489970e41 0xbe4195895089b3 0xc14272432b89f2)) (q (w 0x13be2f8877a89b7 0x13e66d685f91161 0x30ca284c13d1389 0xdc42c450b9666) (w 0x14fe14785aa8a37 0x30ca293c50b0a4d 0x2e5c6a645738586 0x6fc6a645799946))) (q (q (w 0x15fc1a445978382 0x1fa40ac818c8b37 0x1c5c2f8871c8b43 0x13be27787808b4f) (w 0x1cf22d7c5f50cd9 0x1d1413085f509c6 0x2b0c01344e389fa 0x40e11081028bb7)) (q (w 0x15062a08543187d 0xb6a2d7c5af0ce1 0x214420345ef9d52 0x17ce10f8b8e8be3) (w 0x2eda2fac28909f1 0xa342fa45f78442 0x17e66a088ae8beb 0x86410883ed1865))))) (q (q (q (q (w 0x844293460185b2 0x142a293c2d90432 0x142e16c82190422 0x32a46e885f10b5d) (w 0x180468585d308d6 0x84461985f90a16 0x288a2d7c2d90432 0x257401385850912)) (q (w 0xd2c05e8325021e 0x1ac0ff80931386 0x16bc4fe88990b42 0x119c2358ca9027a) (w 0x142c2e989c5089a 0x85c2478d150a4e 0x17e41088c331ba2 0xb6410c86011a16))) (q (q (w 0xd2e2288b84817b 0x36aa228c0e309a9 0x2f466684511452 0x333426a84f888a3) (w 0x305226ac0bd01c6 0x9ec08744f9929e 0x9ee5c0840b084e 0x2ffc09e895d0689)) (q (w 0x9ec22884a3089a 0x9c60e8a7d0d7a 0x31ec16b856b0512 0x38c6668d1509aa) (w 0x154591427b817a 0x70c1168cb50a2e 0xa2468185f518ae 0x220c05e80e3199a)))) (q (q (q (w 0x1bba05ec2d704f6 0x2574087427b888a 0x2ffc2c08027027a 0x16942be8dab0d7a) (w 0xae416182c51a2a 0x35521a2c0bd089a 0x32a4222cc2f0a12 0xb1415885d90ae6)) (q (w 0x11461a280bd05b6 0x2d3c1da84ed11a9 0x135605e85cd0572 0xae426a84511a15) (w 0xb6c05e85cd0fbe 0xed44574451868a 0xb6c1a2845113ae 0xd1605e82b90586))) (q (q (w 0x22ba228c55d004d 0x218c5fd82b91516 0x135605e82c3068a 0x379c11583af0aed) (w 0x218c5fd839f0a3a 0x138c05e82c3068a 0x111416d44d589aa 0x176426a8ca91a16)) (q (w 0x2fec15c82c50562 0x2f4161834510c6 0xd1443187d6888b 0xd1622280bd0586) (w 0x15f45ff80a9004d 0x15cc6d58b810d7a 0x34541a282190422 0xae416182c50562))))))) (q (q (q (q (q (q (w 0x2c3c5ff40a9817a 0x16042bf810f04de 0x9c0548c9f1a2a 0x86410885730afa) (w 0x9c11380bd0586 0x86410885730afa 0x36d467e426f817a 0x16042bf810f17fe)) (q (w 0xb0c0548c9f1a2a 0x89c2be8027017a 0x16921a2c57d004e 0xb6a1a2c34504de) (w 0x168c2b9444584de 0x111226ac0bd0586 0x2a405e82b911da 0x2a6137834509aa))) (q (q (w 0x9be68a80e3090d 0x84413785a5080d 0xb0c68a80a91702 0x267435e40a9817a) (w 0x2f415c80a90586 0x9bc5458d0a84df 0xae405486bd0422 0x8aa054c0bd0586)) (q (w 0x22b41308d110a82 0x2f6054859f0432 0x8ae05488110b3d 0x2fc02d80d902dd) (w 0x30bc0468d430362 0xfec13182611882 0x1143e380670416 0x153c1db81d912aa)))) (q (q (q (w 0x167c10c822b03ce 0x3682022c0a9115a 0x2c9402282410696 0x8ac0f3854f076e) (w 0x2e3c21080bd062a 0x167c10c8433115a 0x135a022c5df0152 0x114054859f0432)) (q (w 0x29a05ec42b008b 0x353421b8c7b04ae 0x84410b8a9307fe 0x2a414780bd0432) (w 0x166c25140a7808a 0x35a05ec0450afa 0x109c08780eb0816 0xf1c68a80451526))) (q (q (w 0x328c05e84ef0152 0x2a410c8a930422 0x35e28d818c817b 0x2a410c80bd1169) (w 0x169419e40a7814e 0x29c05ec0451a2a 0x3662bf8044814f 0x5be10c8b4f0ffd)) (q (w 0x2cbc2d3422b808a 0x328c1e382d7056a 0x33d405e82111a9a 0x8ac5498437084e) (w 0x345405380450152 0x8ac05485788483 0x112130c0bd0422 0xe542d342638afa))))) (q (q (q (q (w 0x6546a682b50a96 0x85c1bd82611a2e 0x98c0138241014e 0x8ac05e82110152) (w 0x2a41158ca305ae 0x3d45f088b48483 0x277c0878c7b0b4e 0x34542d5858104b2)) (q (w 0x328c1e380a7008a 0x345c05e82111a9a 0x904054822b04c2 0x1a41a484a8814f) (w 0x3641318241014e 0x2a4c05e82111946 0x1a602280a90456 0x8ac05483791525))) (q (q (w 0x1b8406b83fe814f 0xb0415a8d170b4e 0x10dc45a8d15021e 0x2a402280a71526) (w 0x2a411584ae817b 0x7fc05e82d681af 0x328c0348211196a 0x29c54984270b2e)) (q (w 0x2a406b8219008a 0x2a645938c9e808b 0x29e022810680d3 0x2e3417f830108f1) (w 0x7c41ed40838106 0x309a054c3170122 0xd9c04f87b31b16 0x1ee205ec0450b0e)))) (q (q (q (w 0x2ddc2db85450fba 0x2a3425b8587017a 0x27c3d587450152 0x2441c2800506ce) (w 0x254a054c045062e 0x14001815b103a 0x27c04e40a98152 0x285a04ec6b306ce)) (q (w 0x1324002809d1a2a 0x192a04ec153026e 0x654338878d1c52 0x1d143d08193032e) (w 0x1acc04e80bd8d26 0x1db204ec14f02a6 0x1eac2c5858d1a02 0x53c35980bd013a))) (q (q (w 0x340204ec13702a6 0x544538876d017a 0x39bc313858b0d66 0x340206bc1370ec2) (w 0x1eca06cc1371a2a 0x9c4a589d5190e 0x27c02c87a30b12 0x56e02287ab06ce)) (q (w 0x189c05480d90ed9 0x81a054c0d702b6 0x189c3d0809d054e 0x35e4b38d750122) (w 0x99c07380c70ce1 0x27c5d282af0446 0x71404986b306ce 0x244313809d03b6)))))) (q (q (q (q (q (w 0x72437f8d7512ce 0x2dbc13540c781ae 0x276063809d01af 0x2a206cc0c701ad) (w 0x31c13582bb017a 0x274054415b813a 0x66410b864a8153 0xb4011812b0ce2)) (q (w 0x2a405e82ef0c4e 0x31c1358249049a 0x56c1548173151a 0x2a604e874501b2) (w 0x13447378c130419 0x27406c80a90d66 0x2c043a2848a813b 0x2a63d08b6f055e))) (q (q (w 0xadc34981951465 0x74c0eb88d30c96 0x8f435982cf0152 0x2dbc04e875b0f42) (w 0xc4db86ff055a 0x64c0e781808153 0xadc72086930082 0x1acc33880e7013a)) (q (w 0x3902020c6ff059e 0x1e840208bf3171e 0x1064db82ad16de 0x104046896704d5) (w 0xabc5b780a90ff6 0x345456240418e8a 0x2a615680050082 0x11404e8d63020d)))) (q (q (q (w 0x8d400b80410b6e 0x10412380a90c4e 0x260c16d4041855e 0x35a054c1f1042e) (w 0x17ac02040c783e2 0x2c62020c1f1018e 0x31e2c681f10b0a 0x1e8459b823117ed)) (q (w 0x1041508cd3019e 0x31c0f8809d0e8a 0x31e02080510542 0x359c54682b517e5) (w 0x2743a287a1012a 0x31c154804100a2 0x23473740c783e2 0x31c0548c80819f))) (q (q (w 0x33c0f8809d00a2 0x27e43bf40418082 0x2a63ad8a490f66 0x31e02280410126) (w 0x362a067cb8f0ce1 0x2c0028c5f0ff6 0x366580802681af 0x2a2083c04513f1)) (q (w 0x32d2054c0450082 0x8d4138828504fa 0x3d407486ff0ce2 0x1eaa074c0e50f42) (w 0x3a43b6858b184e 0x31c3598a490f66 0x189c06b809d0406 0x1d14054808b0122))))) (q (q (q (q (w 0x33a020c0450082 0x60432586b30332 0xaec16c408b8d66 0x22c65a8181017a) (w 0x27404281ff0082 0x292406386b30152 0x286a020c06b0f42 0x286a045c0450a62)) (q (w 0x17438e40a9808a 0x2f601a8c0b00bb 0x10aa063ccf9182d 0x11401d40cf842e) (w 0x5d41af8ce88077 0x29a06bc25304a2 0x43a074cd230fde 0x5040b2415b8b12))) (q (q (w 0x59654783708283 0x2bf20e4c045126d 0x162401341cf808a 0x76e118802683af) (w 0x9a115c561004d 0x154c25c42318ff6 0x9062af8026846b 0x126a123c55307a1)) (q (w 0x11424b4249808a 0x966022859c849b 0x170a130c55307a5 0x11424c4263808a) (w 0x9be022849284d7 0x252a138c5530b21 0x114513427d8aa6 0xa8655e8026850b)))) (q (q (q (w 0x32b2153c5530b9d 0x154c53c42ad808a 0xc562e2802685df 0x2a5219ec5531875) (w 0x154c6574345808a 0xd7e25980268693 0x1f3a1b8cd79004d 0x1142204379808a)) (q (w 0xe562a98dd486f7 0x13fa1e3c045180d 0x154c68743d1808a 0xf6e2a98c4687a7) (w 0x21521ffc5531215 0x154c29144078aa6 0x9d602282748843 0x8fa215c5531185))) (q (q (w 0x1b04013423f8aa6 0x11062a987648867 0xb52222c04516c9 0x11400d42d58aa6) (w 0x93e2a9824e8037 0x3472243c045128d 0x154c2db448b808a 0x125e2a98ac68927)) (q (w 0x34a24cc5531b15 0xebc01340d38aa6 0x126e5948026875f 0x9a163c2c7004d) (w 0x154c13f44a9954e 0x12be2a98cc084ff 0x9a259c56d004d 0x2de401344b99552)))))))) (q (q (q (q (q (q (q (w 0x1160228b5289ab 0x138226bcb9f004d 0x154c03044e18aa6 0x138e595802680c3) (w 0xc0a013c15b004d 0x316c1a385710452 0x91a0adc7f30f86 0x2ec3c742299966)) (q (w 0x344c3c643478ee2 0x8640d78a9889db 0x55454681b3036a 0x6be55081f102a6) (w 0x8f42f5827d09ad 0x2dbc55084c118ae 0x3202277c1f1035e 0x131410c823d10ee))) (q (q (w 0x2dbc2778b771532 0x21ac0f881af1582 0x37e10c80de847b 0x245447b44ef847a) (w 0x2d3c2778ac10572 0x93c03f44ef8432 0x2b0415c88831122 0x1f0c053424f89de)) (q (w 0x142648980a689ff 0x24c00b883b1936 0x3454435818d010e 0x93e12784ef047a) (w 0x12ec68a876f047d 0x35041f644bb8572 0x233c41f84bb0572 0x19e444a8ca1026e)))) (q (q (q (w 0x55472d86c5047a 0x1fc127815310d6 0x93e2c087b2847b 0x285a25dc58b0f49) (w 0x7ce001808703e6 0x1c52277c38904d5 0x29a285c7070a6a 0x27c053451b8926)) (q (w 0x149e6c187708a47 0x1ff214ec1470539 0x174385454184e6 0x35fc3bc405d806a) (w 0x1be429686fa8aa7 0x157e3f980a68abb 0x38ba2b0c89317f1 0x236c38b456b86ee))) (q (q (w 0x1a340cb86ac8adb 0x1d2c13a86ee8ae7 0xe5a2bcc2330aef 0x8cc0534185830a) (w 0x16162338af28afb 0x9222c3c4550499 0x1d2c0534589871a 0xb622cbc2330b23)) (q (w 0x82a2cdcdfb1736 0x16760e682130102 0x167e162856905ad 0x68437845a18cf6) (w 0x1bd4557884f0cf6 0x395471245a38dd2 0x27c22d3c44d0712 0x169c23f86eb061e))))) (q (q (q (q (w 0x357437f8cb70dee 0x2adc6f18c930df6 0x19ec1628a8505b2 0x6940d086990c62) (w 0x168c3a586f50336 0x7b46f180a68b4f 0x67c318891d0466 0x169c378846b0cf6)) (q (w 0x168e3a586570b46 0xb6c16b82c31925 0x2bc37b45a78ad2 0xf46e88b808b57) (w 0x169c31881a30de2 0x168a2d7c5a30dd2 0x167e2d7867b0b3e 0x8aa2d1ccb70ded))) (q (q (w 0xb6c26682690956 0x1bdc649830909d2 0x43c0f680af0936 0x15e44c083e507ba) (w 0x284c37586fb0dfe 0x2f8c69d8a5f139a 0x68434c86f1171a 0x1ba437a867b0326)) (q (w 0x9a62d386570b3e 0x280416c849d1925 0x2bc2d143dd858a 0x9a42cf83dc87cb) (w 0xb144bf85d284d3 0x954093886c87bb 0x128c2e988e90b52 0x15a432b4127858a)))) (q (q (q (w 0x69409386f084ab 0x9a4318859f04aa 0x69412a41279402 0x280409383dd0de2) (w 0x18c42cf86e90dea 0x26ac5c0412784d2 0x19ec0cf86571ba2 0x49e1348631024e)) (q (w 0x8cc12acb45014d 0x9a6093874b135e 0x2f6a1eec0a90e01 0x68c318849b8ad2) (w 0x9a437881a10cae 0xec37d42698cf6 0x1bba255c6eb093b 0x49c380874b0152))) (q (q (w 0x1bc425184cd8466 0x19ec24d86570342 0x195c69c86f08b3f 0x167c318819f0346) (w 0x9a433d86e90dea 0x9a4093847484d3 0x12761db849c88eb 0x15e403f81211361)) (q (w 0x167e24d8475135e 0x11e42d8849d1495 0x49c380874b0dde 0x1bac2cf847504d2) (w 0x20e23a81270106 0xccc01f80a30fd9 0x10dc14784a7117e 0x15a445f449d962e)))))) (q (q (q (q (q (w 0x1bd422d8575007e 0x63c20e80fd0dd2 0x20c318819f0cae 0x19ec134812708ea) (w 0x1bdc2ed86f88b3f 0x15e43758cdf119e 0x129c0c283610816 0x4dc377859f1c8e)) (q (w 0x63c0c6810f01ca 0x1c0437486f5102e 0x18c40cf8657024e 0x19ec13484750106) (w 0x23cc72986fa8b3f 0x2cec37c82a10dee 0x20941b08355089a 0x21c574818b026e))) (q (q (w 0x15e421486ef021e 0x1ba437a8e47094e 0x18c40cf8657093a 0x19ec13484750106) (w 0x209a150c59f00d6 0x31846d280f701fa 0x167c2ba80a3024e 0x1bd437482a108b6)) (q (w 0x20c318819f0cae 0x20e33d826908ea 0x1bac37d808b0ddd 0x1c043a583a7076e) (w 0x129c0ca8631024e 0x20c34c867b08ea 0x1c0437785b10afa 0x25e2041c74b024e)))) (q (q (q (w 0x4aa051c2fd07d6 0x2e3c53481e115d2 0xa8601d86ea84d3 0x1bc403d86830955) (w 0x2e6c1348699033a 0x1bd450482d716d2 0x20c093874b0dd2 0x9a62b4849b0c62)) (q (w 0xe84377808b0dd5 0xccc2b481348117 0x116c24d83bb06ab 0x9a41ad86f50dd2) (w 0x1ec1aa83b886c3 0x116c24d808306c2 0x9a41ad86f50dd2 0x2e046478b8e86ab))) (q (q (w 0xef21b0c083172a 0xd841ad81271062 0x1ba437a835517a2 0xd56134849b0106) (w 0x21921adc4691c8d 0xd8648d8b4b10de 0x1bc40ce86991a3e 0x1ba4134835506b6)) (q (w 0x20c24d86310dea 0x1bfc7298af4877b 0x2e3c10f8e550df6 0x1ac025816d1736) (w 0x11340a58be71036 0x1bac1c6819d0d32 0xd541ad86f1077a 0x1bd4374808304d2))))) (q (q (q (q (w 0x10e21dec49b0c62 0x3694147857900fe 0x7c418812b025a 0xef45748865031e) (w 0x1bc40ce86991a3e 0x1bd4134835506b6 0x18c404181270dd2 0x3024432412d8936)) (q (w 0x32c4041812d01aa 0x15d45c042698106 0x674378812d01b6 0x18c404182690d32) (w 0x394c2d543558936 0xd542bc8429021e 0x1bc403d86fb02f6 0x18c41348699033a))) (q (q (w 0x1bd437480830936 0x1ba458942698dd6 0x20c09680dd0dea 0x1bd442b835b04d2) (w 0x20c09680dd0dd2 0xd8434c40dd84d2 0x9a406e86f1033a 0x126c318812d01aa)) (q (w 0x22c5b640dd8106 0x1ba437a84a3094e 0x20c09387010e96 0x1f54251408b899a) (w 0x20c37486f5025b 0x9a404586fa84d3 0x167437b408b899a 0x2e6c37f874b196e)))) (q (q (q (w 0x166c4d282b716d2 0x1a640d286311926 0x195c04586f10336 0x9a6093808301ba) (w 0x49c15b8b690b21 0x18c4649859b134a 0x22c3788083034a 0x16aa1aac0dd0cae)) (q (w 0x237437583550a6e 0xb6c0f382690df6 0x324c2cd89a51736 0x1bc404181a50c62) (w 0x9a606e86570116 0xac41348b6310f5 0x324c2cd89a50dfe 0x22c37881a50c62))) (q (q (w 0x195c04181270e02 0xb0416c408b81ba 0x2b32134c08b0106 0xec437586fb0a62) (w 0x128c2538b6d0742 0x1c043a586e90dea 0xb5c14486ff024e 0x15e404580830582)) (q (w 0x69410b863086ab 0x195c13483550de2 0x1d2c1f2435581ba 0xb5c14486ff06aa) (w 0x49c38086ef0b62 0x18c413482210df6 0x26434c82c10332 0x20c04580dd0cae))))))) (w 0x107 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,12550848575),(13,20272755416868205347821407340079603741),(19,14362230870),(20,596758131813975853199575662768),(24,8892398124748231852202),(25,465519862299957406928664150155),(26,516155),(27,102265051635847),(29,67077793243198),(30,9335065932722246852761),(32,136351992373368),(33,123709487775768),(34,623996741686861671435011031070),(39,76473413563732300070633505),(41,14362001441),(42,14027415695),(45,72846193360510444545376413),(46,16912957503),(47,8412728724089973784721),(48,626470506330044372023571398771),(49,1085491219147538608),(50,53197237586544615273988151),(52,5111761499650286630617074939863102),(55,9298217485521185628302),(60,8634112168222034051231),(61,8892357587951122882713),(62,11812397191),(63,1761394),(65,12214255649),(71,508960090112647185),(75,1121498574213267519),(76,12215115830),(77,8892389116447922110623),(78,1117006519592108152),(79,639039),(80,596758736461375623098961060009),(81,68916926138287828187160726),(82,118207701368856),(83,8188182590),(84,68726859456574),(85,11812429963),(87,1892466),(88,1080992565912526906),(89,6936818038314202529935),(90,3357663239872641736721),(92,136128400686889749762659555718424179056646),(93,8389353535),(94,138550948839487),(95,7158106903557298151558),(99,54407860700319942699655201),(103,16711360657),(105,626468692683033505400716730483),(107,8117508746471296704656),(108,842266599142613106),(111,16913408234),(112,117269494288334069109948482),(113,16980582641),(116,138549069201438),(124,1013431425616298014),(127,7932816110357723619352),(129,132506252230801),(131,58829979639870),(133,8892019777293851410572),(135,14362787926),(137,963870386419859607),(139,1062978719843991756),(144,2039922),(147,139100435169313),(148,711654512695975969),(150,8892357587952599580829),(153,67707778701016043375304728),(160,36875595197524207418466323),(173,4868347825606603305214185309536367),(175,118208171499665),(177,121508115734677),(178,149740858641074936261827836387675535982606),(179,5608328160749201588246),(180,644075225155715142),(181,3800425643784360353817),(183,2040049),(185,7637825843261164798098),(189,7600878292668978028559),(190,279240771163602966),(191,279240771163602958),(192,279240771163570190),(193,247715023680618510),(194,564567459072490904138466680983),(195,125356876365977),(196,102815746990234),(212,8412728729037709107342),(213,127007485984903),(215,1058448727440842886),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(219,4243215057748434214934),(220,873791246241448070),(221,873797843311214726),(225,13087703208),(227,1324114368224616454),(228,8188182587),(231,7718420539),(233,1035927981128999046),(235,1499250),(237,102816485367922),(238,1008910232930467870),(244,16175153277),(246,2072763),(247,16980582587),(249,1058472368484376715),(250,2031799),(251,128655344099466),(252,833213763510747167),(253,1053956125546889354),(256,1026927379749339278),(258,1085466478122352670),(263,8892267506062165672078),(269,8855256894083166822423),(274,8671005645374336647302),(276,72543851162083700652507251),(277,1099002567986659442),(278,125356406612110),(279,9150269670931055558678),(280,7158178972145177116786),(281,119309226336310),(282,15705333875),(283,9150418326558371807384),(284,1139537164663234671),(285,102266796662930),(286,14429937823),(287,6936818044912748806259),(288,15235178610),(289,9150481360456386273302),(290,1026924630164873355),(291,116562393710707),(292,53332220182560),(293,9335137994166656229570),(294,53332488683552),(295,128657289838698),(298,1135007169037975606),(300,66527433523256),(302,8634008563437687357575),(303,126454508707985),(304,117661905338483),(305,563017031416119388),(309,53332488618016),(310,9298167937122211668057),(311,53332488683600),(312,1117019165787865203),(314,63229301317694),(316,1085496718114963643),(317,6863008480241096318998),(318,15436898419),(319,8302030238648714027038),(320,1053968769125048378),(321,1139543212648120507),(322,544999332425162777),(330,129208120107143),(331,549472143847866410),(332,549472143847866394),(333,47153494062834282639138847),(334,4501415413990170116127),(336,7600878280578309799990),(339,5132063719016162796958557924769907),(342,436899747497443360),(350,1139540460647653546),(355,1139531664151781490),(357,9298212968720438624282),(358,1053968767111782428),(359,10603716663),(362,579418203894988751729802330138),(375,842273196212314227),(387,8855148809893817745441),(392,1013423729102020743),(393,9335137998015014084814),(394,9003029042994028437618),(397,963883583378350214),(398,1035941177416278150),(399,579425459774610575093317304514),(401,117269494288329120636485649),(402,129207046324394),(404,878288799226003489),(405,5030634339535307484578847582077096),(408,837756402578743323),(410,9150634525732053311656),(412,4243165518152532975647),(414,9297807598024261525520),(416,93547250021594135638197555553514640814945486057390086),(417,481935193410887691),(418,63229301448766),(419,138553498271807),(420,9298239943588489093232),(421,1013393482733314071),(422,128656552321162),(427,1139531665762771132),(428,8486430078657456955414),(431,1058472919582457970),(433,76171477306278366437310632),(434,136904500019371),(436,96768365830279),(437,16175169705),(439,495439944778072134),(440,927828392308236318),(441,495439944778039310),(442,495439394686681102),(443,118208171483271),(444,74962256181087482048905248),(445,3579078225698660540441),(449,1085491219147604110),(456,129205166858375),(457,13893132430),(458,138550948356211),(459,8412710712440176369806),(462,132506923425997),(463,76473708761182573151494313),(465,9298244509316563935374),(470,1013426478417846350),(471,626470506330017337229587062898),(474,1139543209359646889),(480,4612231017210392829981),(483,4868288383326301803082031292940350),(484,12470404365078758055954),(485,12470512453668838203410),(486,12214329375),(487,117661972979858),(488,37783212025555049519997010),(489,837768498012708979),(493,837756400364838942),(494,9297978728761042386998),(497,72846340947973834647601346),(502,139104328573109),(505,48384350765126),(506,48384350765078),(507,48384350666774),(508,47834259308566),(509,9298244508215709925542),(511,9335169517711760007283),(515,9298276019114752237646),(518,563003285842821152),(523,74959230550247482564509726),(526,138553297805468),(528,9335169526510873321587),(529,68916704763853643288092819),(533,6936818046562150465651),(536,4381532852081048213366829793575056),(537,74962403881174953736159346),(541,62266542601589535667847226),(542,139102986379445),(544,9335133490564478451827),(546,436896997979717657),(547,127005405470855),(548,549489738181591066),(549,549489187821797402),(552,16443531378),(557,1026942225639678146),(558,123314123386407213708361757),(559,4280162600086766542898),(560,1058472370632253579),(569,76473561164705937755898060),(571,508960090112655377),(573,4243188036150737166358),(574,436896998114123801),(575,549501283456376894),(576,436879402505281550),(577,4243233072696968011855),(578,76171182131329593450250374),(579,544988887400505376),(580,463918595744325646),(581,9297843613625127403552),(582,131957099716687),(585,1007731),(586,517946946456313882),(587,6899902032168378056819),(588,15704481907),(590,9187491980130221498512),(596,1026924081684103282),(599,107214866964595),(600,194621209395299),(601,1139527816330846322),(602,8264852999535111446559),(603,1859799),(604,102816485163122),(605,128657290543215),(606,74959156763271189135605788),(607,963870381855465495),(615,71032804631086303169601739),(616,113809252540446),(618,102816485294194),(619,71031550081317865295757426),(620,132506252238926),(621,1044962122310926407),(624,71032029764226574194040947),(625,1139540460714762354),(629,9298280541963685781680),(630,1117015860944019485),(631,114905475416096),(632,136905372598441),(633,40047740033817425005720157930313351337),(634,544988887064920134),(635,1080992019110232232),(636,529893348768790960947879149655),(637,1117024664621219982),(639,1080990368231538750),(640,15503540393),(641,12617867407),(644,1080992567254794302),(645,1053955574985515066),(648,8855473096552094556231),(652,62871669594184056575180936),(653,7718420542),(657,8188182606),(658,1139534415615557660),(659,1117015858930720855),(660,76171219020328988810092713),(661,557138306461838821665126088838),(668,14352071353534306369614),(670,309521584070648515997811310680),(671,1121530463204868249),(672,16173735993),(676,76473450479740095229968564),(677,11409670183),(680,6862891391048831197198),(681,131957099716698),(684,36876480659243698424832029),(686,1080992565644091446),(687,1080992568865407038),(688,118209983750207),(691,8523404686030570987578),(692,12416393270),(693,67707778714529591104512096),(694,72543814246066556087255072),(695,1135020362305347662),(696,1080980472493310064),(697,8633787881006215995425),(698,123709555024025),(699,100063276548150),(700,119309226369078),(701,1139542662825058485),(706,9335169515515220246733),(707,436899197539844125),(708,436897547668422673),(715,119309226426422),(716,6862891391048831197206),(718,127004935708817),(720,1139510771550961692),(722,16711549097),(730,1053969871657287846),(739,62266542547499606532677654),(740,121509860958346),(741,554645197788273402609268301841),(747,10671538191),(750,129207784169611),(753,129206509420683),(754,113810124972171),(755,76472970819351034407256258),(757,129208119943337),(758,1008893188151312417),(759,792696760295677974),(761,16174620825),(763,132506990534801),(765,14351864145614343323654),(766,1117024664621293710),(767,14942159955973048975366),(769,129207784546474),(770,80273610948675),(772,508960090381475872),(773,711649014735487006),(774,1135043453593067613),(775,1035908187906162790),(777,9297978755150596808758),(778,16912957563),(779,136901748301977),(784,1080944184179867760),(785,8892357587952868163778),(786,702641815480746012),(789,711654513233231905),(791,15705358563),(797,9335079445720152088721),(828,1053922586415644778),(833,8412728728487886078105),(843,2040035),(860,9335065932722649645114),(862,102266662355002),(865,130307833077937),(866,927821796849270862),(867,117659825143894),(869,698125016411553834),(870,9335115465721481019580),(871,139100771786905),(873,391843406298734618),(875,554659402592731777021990486030),(877,414381198463688735),(881,138550546071676),(886,8892384605152250298575),(933,12214329398),(937,67706487482974628923842591),(943,414381198463688733),(944,127007485935751),(945,995409880751382726),(951,125356943507627),(953,1008923428546789520),(969,8633778867209890963487),(974,8634112172072002601131),(977,1035941726299537547),(978,128658297176175),(982,1135033563760001135),(993,131956832059503),(994,60480119693379),(996,72543814313632103021019278),(997,76169041687462014273978397),(998,68727060938811),(1001,8264979067335235330075),(1004,1035930175721955355),(1005,8855148803293056737310),(1008,1026940026280878283),(1009,119311374639250),(1010,129205166981262),(1011,1080949679992873053),(1013,102814941585438),(1015,138549069307934),(1016,15704998011),(1017,131957100691567),(1019,409860003831472142),(1020,3579024168757156331537),(1024,4612231017210728341529),(1026,1139543212648169641),(1027,1085497268139466959),(1028,1139543212648317130),(1029,563003285842886688),(1031,13892837523),(1032,1974456),(1033,132506252411087),(1034,1139513522008596634),(1035,118208171548814),(1036,118208171557017),(1039,13892837530),(1040,963850593868234838),(1041,3357573164031870754841),(1044,851267201528725534),(1045,510086307623423279368828608538),(1047,132506252411081),(1048,138553499295945),(1049,851272699154243614),(1051,1035927981665894568),(1052,80273610948698),(1053,118210050646163),(1055,1134987379708313724),(1056,1008886590141939808),(1057,837749804301860922),(1058,1135009373028253852),(1059,9335079445721628926146),(1060,1040449725382910154),(1061,9335174022963675128002),(1062,9335079445721024839833),(1063,9335079445721964413122),(1065,1026942225639629000),(1067,8412728724089973891266),(1068,7896026206101245640838),(1069,75264524538501884481355806),(1070,118211392823431),(1071,1085491220020134095),(1072,129207784136843),(1073,16980418780),(1074,819735405792378934),(1075,596756016009297069663049056450),(1076,9150593984536427307062),(1077,14429708423),(1078,1139547057247461528),(1080,113812004135051),(1081,139100771524732),(1082,12416393279),(1084,1053969318881394857),(1085,563016481593065532),(1086,138550546145404),(1087,14315123807345938333762),(1088,1035927981263085710),(1090,837771247597330490),(1091,1080977170870689822),(1092,114363102060679),(1093,10671571083),(1094,87421510426771),(1095,102815008759955),(1096,139100771729562),(1098,842260551895662682),(1100,129203287818379),(1102,129207784038539),(1103,8412557563111455031449),(1104,113810125045910),(1105,16174776504),(1106,5866749241205663326232),(1107,68010194627865137105731722),(1108,10671497239),(1109,4501523518525920698394),(1112,123157383282784),(1113,123708951339167),(1115,6309335962395011932191),(1116,132505983885488),(1117,131956831969391),(1118,123708951339206),(1119,995414277253963912),(1120,7637848362908569034886),(1122,1080992564033478686),(1124,1035941174596984862),(1125,1053955573106466846),(1126,7600743172038122463310),(1127,4612167953620597448730),(1128,977328953398583327),(1132,8486340030308973068315),(1135,396364600662482975),(1136,138553498763357),(1137,138554573168849),(1138,1080987070167130256),(1139,1103485275215413400),(1140,1013422628717961364),(1142,128655344214185),(1143,4169446095851635728398),(1144,126457662529626),(1145,1117025214175879373),(1146,1139543212648317098),(1147,139100771778736),(1148,9298244509315087335593),(1149,7600770212331275804806),(1150,118761685803158),(1151,409860003831472150),(1153,1121528813400072288),(1155,1135011022429954204),(1156,1139543212648267957),(1158,131949046661206),(1159,138554371817676),(1161,131957100494959),(1164,129205167063182),(1165,113810125037703),(1166,123709555286161),(1168,9298275992726473170974),(1169,752161617823416390),(1170,6789163014883785252999),(1171,55616786497414924738887814),(1172,13892837526),(1173,1080966172666748955),(1176,544965794837291033),(1180,544983388365709337),(1181,76171476932414166826106910),(1182,4464503913093844484121),(1184,562982392370028573),(1185,1053944578527314058),(1186,752184154858643506),(1188,9298244482926741102748),(1191,963870386419859479),(1193,113810125013127),(1195,1026924631440097448),(1196,16710811702),(1197,4501523521823851372599),(1198,4243165518152532975642),(1199,15101239507),(1200,517946396499173398),(1201,72846488553454369823391887),(1203,11409891470),(1206,12349415561),(1207,1053944578527420558),(1208,70728027219216661935603818),(1209,481935193277063182),(1210,1040449725315760270),(1211,11812552719),(1212,564567458592812495182448738452),(1213,114363102478495),(1214,9150670557827942711496),(1216,8412728726839155589314),(1217,124807120625834),(1218,9187505493132019597506),(1219,8412710712440109154446),(1220,4612235524110098907218),(1221,8412728725739174199490),(1222,138548934877277),(1225,129203757498507),(1226,113813011087519),(1227,1085491219147604166),(1228,13893132447),(1229,1022419930287661190),(1230,2039977),(1231,1482928),(1232,995412079573180603),(1233,1080977166776877137),(1234,1116996073896181912),(1235,8892357587952331268290),(1236,87421510361227),(1237,1384601),(1238,7969961800084342595720),(1239,15101264077),(1240,1117016417008984216),(1242,129207784562827),(1244,15101296841),(1245,1974329),(1246,414381199000559645),(1247,8855364983771751915550),(1248,265729972281491478),(1251,131953878589552),(1252,11409694862),(1253,3210012709596625584153),(1254,123709823754385),(1255,4501523517975896342554),(1257,132506990739625),(1260,129203757637771),(1261,623996742093032377856596476104),(1262,8412728726838417309849),(1263,134702725243050),(1264,2914864804417272758289),(1265,309521584070648515997811302488),(1266,265729972281516054),(1267,614090803521236687583271567416),(1268,1080990366889271354),(1269,914299450343251994),(1270,114363102093451),(1271,900821639964467334),(1273,436896997308817433),(1274,2914864804417272725521),(1275,125356406628520),(1277,1139544862318485692),(1279,87420973473808),(1280,16980050077),(1281,463919145969770518),(1282,129205234262170),(1286,544997684231815238),(1291,1035927981263011974),(1292,837769589873172507),(1295,4612203982416274448413),(1296,9335137994166656237762),(1302,16174940329),(1303,109412078436487),(1304,1117024664621424808),(1307,130307229155533),(1309,75264044999739703767351453),(1310,1008909681228447777),(1311,8671005660219488985293),(1312,4766935778193287541307972288839874),(1313,4612194978517701885969),(1314,76472970819354333613318338),(1315,9150548930945954291766),(1316,1531967),(1317,15101239504),(1318,102816283861146),(1319,102816283877533),(1320,132506252288153),(1321,10671538315),(1322,436897548205604886),(1324,391843406298734606),(1325,8855279415932480438384),(1326,3357699264821437128733),(1327,9335079445721628819601),(1328,6936809037162194616460),(1329,70730646882077102776246406),(1330,1053956675907190982),(1333,1053956125547028618),(1334,66498742214450520209424524),(1335,8412728725738234290321),(1337,12507189738243388162054),(1338,508960090113040416),(1339,3357699268669660700697),(1342,139100771745960),(1343,6862891389399563755542),(1344,499769),(1345,128653464657950),(1347,1053929179525505054),(1348,1139544860908806301),(1350,873795096142897298),(1352,873801143523885190),(1355,113813011087375),(1356,1135039063265132731),(1358,6862837357200896417807),(1359,64985629549024475609833505),(1360,15772180667),(1361,139103322112157),(1362,562999986703556637),(1365,56221765744885428398841878),(1366,16711639221),(1368,125356943499435),(1369,1135030262003638302),(1371,16174776465),(1375,8006404891980710993951),(1376,139100771664026),(1380,1139543211977072834),(1381,4464621029226963197977),(1382,563016481593212990),(1383,8892357587952868188354),(1384,1139543212648308937),(1385,129205167005838),(1388,16174743697),(1389,9298240006267967611082),(1390,1085496717980852429),(1391,16711704662),(1392,8486479672687237652682),(1393,9187505493131415535773),(1394,1135035763991208032),(1397,1058460275534192779),(1398,623996742093032377856596467912),(1399,8412728721890346549405),(1400,76473450479740094625972418),(1403,113812742332555),(1404,3357699267022003896351),(1407,132506990731433),(1409,129207784521837),(1410,806211411226935378),(1411,7379494858986439647366),(1412,9335137998015148032176),(1413,68917073748281861346967709),(1414,100065759191064),(1415,4243233078744281964594),(1416,8006404891980710797337),(1418,100615985512595),(1421,138553566240924),(1422,74962034905761082764812440),(1423,1135009371282956318),(1424,4243165518152532975645),(1425,9335174022963675136194),(1427,68727060914238),(1430,1753174),(1432,75264044999737504878420162),(1438,113810125013137),(1439,118208171581587),(1440,7969844721339317035158),(1441,9150422813659485626426),(1443,128655075270710),(1444,129758144356491),(1446,1117024664621293736),(1447,16175112368),(1448,8486511167094544711713),(1451,129205167079578),(1452,4612231007314720849945),(1453,11141259406),(1454,124807925784691),(1455,9187505493130475708561),(1456,1117015863091470423),(1459,1062978719844016334),(1461,123615100291544634567647238),(1462,8412728729037172129949),(1463,102816485294234),(1464,463919145969926223),(1465,1080987069696835665),(1467,129758144512187),(1469,16175136976),(1471,132502292406414),(1472,100067639099446),(1473,13960241230),(1475,1058470171071824010),(1476,111611101757579),(1477,119311441322126),(1478,123709823770769),(1479,11812544665),(1480,11342651537),(1481,12617949337),(1482,12147990681),(1483,12349513885),(1484,819708464468508697),(1485,851280396406726710),(1488,127005405561001),(1489,1117015867252736089),(1490,103366643761299),(1491,66498447057536491931697290),(1493,100615985537171),(1494,563012083009577022),(1495,544988887064903712),(1496,309521584070639497802768932919),(1497,139104597409853),(1498,6309335972843526832202),(1500,67707778714526292569571424),(1502,75263934260707022521090102),(1503,5839020054),(1504,873778601589293190),(1505,702611022107893777),(1506,1135009373095329948),(1507,1080981022584717456),(1508,118208171458695),(1509,770182610449481754),(1511,963870386017198219),(1513,68917073748281311054282909),(1514,102815008792726),(1515,1040445877024710791),(1516,436899197137412125),(1517,1507473),(1518,126456320450662),(1519,1085494517078294697),(1521,132506252443793),(1522,1049465171377447046),(1523,87421711663243),(1524,963885233048445062),(1525,1135039063265132714),(1526,1080990369439408224),(1529,125356406612103),(1533,125356406603944),(1534,837769598330011711),(1535,12080971866),(1538,579425459516324627911827079302),(1540,10671562887),(1542,8634085150470546735193),(1543,12549873719),(1544,14361845782),(1546,517963990832963606),(1547,98967322083358),(1548,9150593984536293736537),(1550,98967322034200),(1552,1135039612953886896),(1553,842260551761551502),(1554,113813212414094),(1556,136901614092318),(1557,102816753819818),(1558,1035929631335964806),(1559,12416532649),(1560,4612231007314721300560),(1563,8486335539904827965599),(1566,8264857502583775559738),(1567,1085491219214647472),(1569,4501415426636164587551),(1573,1008908581582118970),(1574,132506520920271),(1576,86871888846983),(1578,1139543212648366256),(1579,15235186856),(1580,9150638961153368858711),(1581,1058470170803470504),(1582,103365435662481),(1583,15704932475),(1584,1135030815652741276),(1585,6493956555211755569288),(1586,125356406538382),(1587,959382729375531144),(1588,127004197142558),(1589,128104917180558),(1590,15637749902),(1591,6789199049178161004692),(1593,12550660235),(1594,1053956125748215946),(1595,123157785567328),(1596,9298280541963685331113),(1597,16711647385),(1598,138548666654744),(1599,102815008710798),(1600,1058470171071963274),(1601,91819892392071),(1605,6161928673233353097294),(1608,8855364996965891448886),(1610,68917073743778261719703746),(1611,900812294585450633),(1612,8892123369431062618246),(1614,87421443252359),(1615,128654941421674),(1616,842260551895662620),(1618,125356406538407),(1621,4058747614811778531342),(1624,10671595659),(1626,125356406562984),(1627,549505682576826430),(1628,914291202865094726),(1629,10671538321),(1631,1008893188419747873),(1633,1139544861244358813),(1634,9150404784419448447030),(1635,1085492866602918065),(1636,7896026148918587023386),(1637,113261778632782),(1639,7490224873471770607772),(1640,4243161012903638130713),(1641,1058452577677959344),(1642,138554573152451),(1643,62266542718690826251780128),(1644,549472143847800858),(1645,8412724202895408595037),(1647,463919145969901590),(1648,4464630029828476837910),(1649,1974501),(1650,47153494062834282639663137),(1651,702645114417979425),(1652,8117486230120816607376),(1653,1053944579198402698),(1654,125356741959815),(1655,896269657999597593),(1656,8634008573884658434183),(1657,128655343706179),(1659,1008885483583037465),(1660,6198795138680744058911),(1662,126455918166118),(1663,15705071739),(1665,136904499994800),(1666,1049465169229775018),(1667,1026924080610386073),(1668,1540241),(1670,9150688561780017922200),(1672,1085495068646301872),(1674,183),(1676,1135030263882932320),(1677,1139517370903290013),(1679,87421711753363),(1680,10671571089),(1681,1294399),(1682,129204428611723),(1683,12349472829),(1685,106665178554525),(1686,1058470171071963305),(1687,123709555335313),(1688,460561451427201758267407843357),(1689,8412728726287990104209),(1690,8412728714190879137937),(1691,113810125013019),(1693,9335174022963675021457),(1694,8412557569709195903132),(1695,544999333096521784),(1696,1974460),(1697,138550948790428),(1698,1035930177131929702),(1700,66498447197165125025112208),(1701,1080966173405634672),(1703,75264524628598619060584605),(1704,8486511173142261317665),(1705,123708548259985),(1706,770182610516664346),(1707,9187564041576979857602),(1708,1013427026764472460),(1709,8412728728487013326993),(1710,16711590045),(1711,819738701105192983),(1712,927843788423544859),(1713,1117019165250486383),(1714,16913350779),(1715,927828394523099279),(1716,6973711533059362496566),(1717,680106771759169623),(1720,113811265994887),(1721,76171182126842490523484222),(1723,1116994970424639603),(1725,1761403),(1726,113810863341703),(1728,594273482669042598636180127761),(1730,8670987631525918654620),(1731,15705350267),(1732,8412526037914063437979),(1734,128656685883470),(1735,8264956583426120613921),(1736,1008905832937685025),(1737,1080949679992332315),(1738,2287535890473804767246),(1739,4612231007314721300512),(1740,85770161840156),(1741,1035919732711039073),(1742,977344347165614102),(1743,68727060881467),(1745,4612235521361185693788),(1746,995412625906122888),(1748,138554572234864),(1749,98967322066972),(1750,131953476305008),(1751,102265185591326),(1752,1135035756072149085),(1753,3579078225698190778397),(1756,6862891410292029530143),(1757,138554170097787),(1758,36573806509518714615291935),(1759,1053910490579599466),(1760,139100771713177),(1761,139103456174248),(1762,9150593984536695742522),(1763,136355146326136),(1764,128658296496230),(1765,1135009369000501275),(1766,1507497),(1767,138551552852091),(1768,16980025497),(1769,1053965470590263392),(1771,1053944576916668455),(1772,579403090403642558215566393375),(1773,15368953979),(1774,3357586661636411891726),(1775,87421443186823),(1776,102264782938136),(1777,102266796204086),(1778,711654513232846881),(1780,1135009370343432208),(1781,711652313672720417),(1782,1116994970222583835),(1783,86871888060443),(1784,2039931),(1785,98967321968656),(1786,6641584557044945133601),(1787,12483256440),(1788,98967925956720),(1789,16711491729),(1792,563016481660272696),(1793,1026922981702828155),(1794,103915124400218),(1795,70729023113682817101586454),(1797,113262180917326),(1798,1008899235867918369),(1799,1135039612953878697),(1801,136352059785368),(1803,1135006073419161715),(1804,139103926231197),(1806,113810125070475),(1807,529893348768790964247219265566),(1808,7895909108658951888924),(1811,6862873421734660751393),(1813,837753101829955608),(1814,102264246067216),(1817,9150548933144977547322),(1818,4612231017210325721117),(1820,711652313672663073),(1821,1117024664419237999),(1822,9297870667660967288857),(1823,127005002678407),(1827,8412728721890614984857),(1829,8892357587952868016281),(1834,544988887400505424),(1836,8855473063568490938479),(1837,932332543839125638),(1838,4464630033127280664598),(1843,1135035764393869423),(1844,1035951073422860384),(1845,837749804301860987),(1848,8634112134683976319087),(1849,74962293200719307437891782),(1850,76169189261416255499747360),(1851,1035941176476033082),(1864,11812298791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577934 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc3a58a8904a9 0x34d41978d0d08b6 0x1ba46998a6f16be 0x1f34380408b8dea) (w 0x37637286fb0466 0x22c06e82c50965 0x34cc2bc83b700be 0x23fa045c6f50dd2)) (q (w 0x3760418699129e 0x11ac38085b10b2d 0x34cc04584a50dde 0x7ea045c6f50dd2) (w 0xfdc05783050f46 0x20c60a818100d6 0x281212ac367013e 0x1ac09b8ad31ad2))) (q (q (w 0x954041818102fa 0x1a644a780dd0dca 0x291c0878367013e 0x1ba468d83dc81bb) (w 0x148a12ac367013e 0x37412a8de306ce 0x325425140dd8dde 0x11a41d0898a84ab)) (q (w 0x37412ac25516da 0x2f4a06ec6e90dea 0x9a611986e90dea 0x37413482330945) (w 0x9a604c869881bb 0x604197c07f129d 0xd6e5e984a286ab 0x1bec1b0c52f0a35)))) (q (q (q (w 0x29a1dec6f70e96 0x4b41de43e58a6e 0x162c2bc86e90dea 0x4b44a789f4825b) (w 0x20c37486f500f6 0x1bec04586310e96 0x1a642bb86eb0a62 0x1bd41ad412d8132)) (q (w 0x4b609685790dd2 0x2cc41ad43bd8242 0x10d45b6443995c6 0x1bd406e868306b6) (w 0x11a61de80dd8dd2 0x20c3fb808b02f5 0x11a437280990d32 0x14844ee44698dde))) (q (q (w 0x128c70c89a50baa 0x175223ac46b058a 0xf7415f8aa306ba 0x1d2c251823313ba) (w 0x11a437a86e90dde 0x1bd4374807a87bb 0xef406e82a088d3 0x1c042d884690df6)) (q (w 0x1bbc3a583dd08d6 0x5ee0bd83548543 0x1d2c34c808301ba 0xa84096808b0132) (w 0x1bd451d817a86ab 0x1d2c34c80830dd2 0x2ef20bdc12d0132 0x109c217894f13ea))))) (q (q (q (q (w 0x20c1aa817b0946 0x18c404c874b0d32 0x12a2045c2a10116 0x312c1354099856e) (w 0xa866f880a682f7 0x1c2c3868db30d35 0xd5612d810f0cfa 0x9ac5d784ed0d25)) (q (w 0x4bc4f78da4877b 0x86458443dd87d6 0xd40f68712885f 0xa1c145801088d3) (w 0x3224dc01312f2 0x52254c2870516 0x305a00ac841033a 0x364451e84ab9356))) (q (q (w 0x19f2259c2c51a12 0x59a266c6850672 0x247420584cd0326 0x3454093834b0c56) (w 0x5dc0f68053096a 0x213c0c9865c82cf 0x12d422681670a4a 0x64c344416782ee)) (q (w 0x17c4c544cd8cce 0x59c02181930cfe 0x12d42318467099a 0x28f20b3c1770c56) (w 0x5dc0b3846b058a 0x2c3413a866282cf 0xa5472d44cd9a2a 0xc3c4078af709db)))) (q (q (q (w 0x14c4334866b0cbe 0x19b4266852f0a5a 0xc0c16282d90432 0xc3e32886670cba) (w 0x2584266ce270e19 0xb1468482d704e6 0x345409380eb03da 0x11b4237830f00a6)) (q (w 0x3422187c16708d6 0x2e1c2bd446d858a 0x269410c84d103fe 0x2a7c420446f9a2a) (w 0x11ba291cbc9031e 0x148c16284b70b02 0xb1416c846b02ce 0xc3c2368a01167e))) (q (q (w 0x12c530803288db 0x2804236814b17ce 0x12cc162830f167e 0x2ee2019c46b02ce) (w 0x2f3c28c404b8212 0xcdc4c08cbb0102 0x4264278a5f00be 0x119c2318d150066)) (q (w 0x89c5d98298861f 0x1a2453e86bd027a 0x7040df84c7098a 0x124c68a81270066) (w 0x348411e8158866f 0x1ae2236c013001e 0x113402981ed1642 0xc3c178867f08da)))))) (q (q (q (q (q (w 0x422187c033066e 0xcc18787750e52 0x42623384631a2a 0x18f4342819f0cc5) (w 0x7b45908632861f 0x32da19bc19f00a6 0x1104319846d806a 0x160432386430c96)) (q (w 0x18dc19b824b0b16 0x3454226819f0c82 0xcde019830f0926 0x1a4c220846d0cf9) (w 0x162c2c0868f0d16 0x1a242498d150496 0x110619b80330cfe 0x258413b857f0d25))) (q (q (w 0x19f401a80a70472 0x110402981ed01d6 0x124c68a8127066e 0x196219bc0330212) (w 0x14c0f683c5137a 0xc3c19b80430c9e 0x426019844d0212 0x262c02981ed1a61)) (q (w 0x1a9431586750766 0x42413f869f0d52 0xcc0b3844d08ce 0x9fe6f286a68213) (w 0xb6a19bc2c31a11 0x37d410e80ad03ca 0x1dc0c6804d066e 0x6841bb815f0c4a)))) (q (q (q (w 0x14c7108cd0815b 0x49c0d08685015a 0xcc084827f1a2a 0x2c843b840ad82ce) (w 0x113402981ed0e1a 0x424056815f8d0e 0x12c65d421d8066 0x63402b89c8866f)) (q (w 0x2b410e833700ee 0x59c019810904fe 0x19645908662815b 0x193c099805303da) (w 0xcc084844d015a 0x19940cf8686815b 0x4240568ce70c7e 0xa1c45840338066))) (q (q (w 0x58c63740ad8516 0xb5c16d82c31162 0x57c080818b015a 0x68c6d540ad8066) (w 0x125421d41099be6 0x3394007845b030a 0x4dc0b1812b01ee 0x2dcc137415f8816)) (q (w 0x63407b8ce50112 0x22fc205815f0316 0x6fc49281e1043e 0xac415c82c30212) (w 0xcc22682d705b6 0x32fc0568d15024e 0x19f40d186328113 0x426143810882bf))))) (q (q (q (q (w 0x32fc05680890516 0x203c0ac40898066 0x327c665881f136a 0x29c62b852d0a62) (w 0x26ac10c8bfd1b5a 0xcc2498d151ba2 0x36ac2ac86bc815b 0xb645c782b117fe)) (q (w 0x34540938dd1015a 0x170443980330926 0x55417740ad8066 0x2ffc19c86bc824f) (w 0x7b445f8287182e 0xccc027858b00a6 0xca401e844d14a2 0x22424f80ad0066))) (q (q (w 0x3e40ca8640809f 0x391a0b1c525109e 0xca40b182fb009e 0xcc0448467015a) (w 0xedc01d8570809f 0x10a469784a70ea2 0x29f435e833900a6 0xf431d81c10eea)) (q (w 0x124c2338463089a 0xcc6a98d15079a 0x1cf42988274807b 0x1ca423183b7075a) (w 0x7b419c86b88113 0x224253842900a6 0x34541e6803d0e52 0xcc2268d5301f2)))) (q (q (q (w 0xe24124403d809e 0x2266368c64809f 0x19e2056c5310e2d 0x2254645883f119e) (w 0x4dc6118a991942 0x59e1a38d7282c7 0x6163ae8d970eb5 0x1bea0f0c5650509)) (q (w 0xe24245421d8a62 0xe601c812a84df 0x1e3219bc08d1c7d 0xcfc36243478c1a) (w 0x54c44a89cf0cf2 0x2d3219fc499026e 0xc64272854703c6 0x90c53541e397ae))) (q (q (w 0x308c0a9819101ca 0x78a1d6c1270126 0xeb472d81ab03a2 0x1634093857f046a) (w 0x137c04d8a9883c7 0x7c43f283371182 0x43c0f1858d0126 0x14b4053409b8b1a)) (q (w 0x5c10c850883c7 0x6ba19bc4931a2a 0x6340c783370722 0xcde19f8190835f) (w 0x6be0f6809b035d 0x74419b8c7f0229 0x3454639810f0416 0x58c0c643379232))))))) (q (q (q (q (q (q (w 0x82c0e88235066e 0x37c04d8c731232 0x58e0f681af1232 0x35044ab85eb1c1d) (w 0x16d20d7c219169e 0xb6c07281e70486 0x2e841518b8f0316 0x43c2bf85eb039a)) (q (w 0x23bc3ba42439a2a 0x36b454c838f193e 0x2fec6658c571be6 0x204035809b0486) (w 0x1a204dc2b5035e 0x21f462b8dad002e 0x345415a809b0422 0x1a60f68163035e))) (q (q (w 0x140c68a842b05ad 0x334a034c16300d2 0x2d0c555409b9542 0x1b9432c8b2d01d6) (w 0xb0c5fe4163806a 0x21d402e89ab05ae 0x58e034857f02c6 0x14dc0ad88070ea1)) (q (w 0x130c18082fb0982 0x6fc67e8731098a 0x9d43ba41af8382 0x70470b80a68487) (w 0x29245fe4337837e 0x48219fc1bf0382 0xcfc2bf81af0486 0x207c35442438b06)))) (q (q (q (w 0x1c444e78137028e 0x316c5bb87750676 0x162c3a88797021e 0x14c429680af0b1a) (w 0x131426085e1035e 0x6be19b81c1037e 0x376c1218cb70f41 0x1b8c0d780af19fa)) (q (w 0x1e6a0d7c1c1037e 0x1dd20d7c1af19c6 0x1b8c0d780bb8176 0x1e5a0d7c1bf0382) (w 0x163c08b86c70906 0x27c19f836703ae 0xbfc0df84c10382 0x1dd4431844d098a))) (q (q (w 0x41c3ba4117835e 0x1e6a121c797022e 0x90c3a88c4d03c6 0x45e24981170f2e) (w 0xcec3af8a7d0e21 0x70408b824398b6 0xbec29281bf0982 0x6bc3ba8863089a)) (q (w 0x14942608242822f 0x1dd4431844d05f6 0x90e0e081bf035e 0xefc14c82230455) (w 0x7b438889bd027a 0x1dd408b82431b0e 0x218c29282b1089a 0xbec26081af0ba2))))) (q (q (q (q (w 0x11ca08bc4c5098e 0x218c08b84c5098e 0x56a0d7c2ff0602 0xc0417d84c119c6) (w 0x90e0e081bf0e62 0x306429e84530ee9 0x1e6c0ad80af0b16 0x1cc418082fb0982)) (q (w 0x6fc37181170f06 0x6bc67187a10382 0x1b8a08bc2430afe 0x6fc08b81af0152) (w 0x1b8a08bc7750382 0x6fc0e08a7d0176 0x2ee08b80350e22 0x125208bc52f014d))) (q (q (w 0x2a044b0415b828e 0x9840eb41af892a 0x1f020dfc405019a 0x2ec04c41c184da) (w 0x1dec29787768133 0x44c67681348487 0xf3c3f183e10042 0x2ec0df80cd0232)) (q (w 0x44e00a860a8043 0x1962010c4050041 0x215a136c69b0336 0xbac34184a707be) (w 0x257c42b42998176 0x129a175c0bb05d6 0x129a17dc0cd0fc6 0xbae17582fb07fa)))) (q (q (q (w 0xc1420183f9021d 0x396a17dc3bf01ca 0x2e8a17fc021019a 0x3f408682eb0242) (w 0xefc07283f50042 0x43413081bf021e 0x33617f80cd0042 0x8406682fb15ed)) (q (w 0x100408c4021837e 0x25b2066cd150006 0x34540018111024a 0x46605d8244821b) (w 0x444092810d05ae 0x4d2086cd150006 0xc088810d0952 0x33605d80cd1a2a))) (q (q (w 0x48c16982110019 0xc08880cd01b6 0x442066c0bb1a2a 0x46468a80031356) (w 0x2ec53740cd819a 0x43605d8bfa81b7 0x87c47c851f13a5 0x36c4156411183ce)) (q (w 0x48e05d83028233 0x2132092c0bb0fc1 0x2ec42341358176 0x91605d884e837f) (w 0x215a130c0bb0845 0x2ec4c042d38176 0xbee05d8a4085d7 0x261217fc0bb134d)))))) (q (q (q (q (q (w 0x2ec4ee43018176 0x4605d80108607 0x1a006c0bb0019 0x2ec57840078176) (w 0xcfe05d8ace866f 0x116a1d6c0bb0c45 0x2ec15343b38176 0xefe05d8b22854f)) (q (w 0x27da1e6c0bb130d 0x2ec5f943cf8176 0x17e05d805e87c3 0x8b21fac0bb10a5) (w 0x2ec4ab422d8176 0x100605d8cda87fb 0x356a201c0bb1475 0x2ec69a44058176))) (q (q (w 0x10ae05d8d888847 0x133a21dc0bb1969 0x2ec52244418176 0x118e05d8b0a88b7) (w 0x2db2236c0bb0bcd 0x2ec100446f8176 0x11ce05d8c648403 0x340a241c0bb1a79)) (q (w 0x2ec52f448b8176 0x12ce05d8a20893f 0x227a03dc0bb00f5 0x2ec1cb44c18176) (w 0x130e05d898a872f 0x1dba13cc0bb04f1 0x2ec31d44c58176 0x133e05d8ca4898f)))) (q (q (q (w 0x212a281c0bb1a0d 0x2ec06945098176 0x146605d8cec81a7 0x380a1f1c0bb07c5) (w 0x2ec663451f8176 0x14f605d85488a4b 0x61a0d4c0bb0351 0x2ec57741878176)) (q (w 0x152605d86828a8f 0x2ac2037c0bb00dd 0x2ec1b245598176 0x15c605d8d5686cb) (w 0x92a2bbc0bb1c95 0x2ec69d424b8176 0xcae05d832a8afb 0x16a030c0bb00c1))) (q (q (w 0x2ec584405b8176 0x165e05d8d4e8b23 0x28a2cdc0bb1c8d 0x2ec69940a38176) (w 0x95605d82548b3f 0x10e21adc0bb06b5 0x2ec23a44398176 0x10be05d842e88eb)) (q (w 0x126a2d1c0bb10cd 0x2ec254449b8176 0x22605d80888953 0xbf417b846f0759) (w 0x23b408640bb85e6 0x22c217ec99f05b6 0xeb610c88ed133e 0x38c63c84eb03a5))))) (q (q (q (q (w 0xeb416d44eb9a2a 0x374c05343ad8432 0x1e1c1d687890a5a 0x29a2d3c70d006a) (w 0x14b41b3809f15ca 0x169a2d4c7870f12 0x7a42d445a783da 0x59a2d4c5a70f1e)) (q (w 0x169c2d4878f03d2 0xb6415c80de8b4f 0x29cc1e540df8432 0x337c1fc83d70182) (w 0x5f402380750612 0x2e408f40478302 0xdca03ac351023a 0x111435140b982ca))) (q (q (w 0x2e5425540c18ca2 0x59607a8c10823b 0xb944c443518e46 0xf2e3a3837385c6) (w 0x13f4057849903da 0xf5c2bf874287af 0x1d0c27a872a87af 0x82c10784eb074a)) (q (w 0x86417182df0126 0x1a7407a8bbe8957 0x1c8a255c25b0956 0x8640d584ab0b16) (w 0x7ac4bb83748357 0x1c7c29a83758a0a 0xf5c67982190356 0x13f417282e105be)))) (q (q (q (w 0xb7c67983748357 0x14d427e82e505c2 0xf5e1a8869c86eb 0x26ac255cb950219) (w 0x16b41b944eb8432 0xb94249895a86e7 0xb8462144f585c6 0x18439545a985c6)) (q (w 0xb7c1f982dd0822 0x1c8c2bf874305c6 0x6ac39b80af0b16 0x1841b9874680c3) (w 0x186057857f0e86 0xe9420a8a550e55 0x39448d88890cb6 0xb7c407818f0c0a))) (q (q (w 0x7cc09087430126 0x16a20d5c06104b6 0x59434e44158b7e 0x63a0b2c7230356) (w 0xb7c29b82e102d2 0xd4434e8c1101ca 0x18439981650e3e 0x34dc34e416580fe)) (q (w 0x5920b4c4150896 0xc45bd41ab89ea 0x1840b2827d16ee 0x96c0d5870303e2) (w 0x105627a87028357 0xa438f853706dd 0xb8416f8b770a8a 0xa61c4827d0e66)))))))) (q (q (q (q (q (q (q (w 0x5a617182e102d1 0x5940d580290829 0x37c014c06104b6 0x1cdc10c837502cb) (w 0x33cc05341ab8052 0x14cc0d5809f02ca 0x18439980290e6e 0x18650687428053)) (q (w 0x135a0b2c5bf014d 0x112c0e281371afa 0xb7417082df09a6 0x6ae0f882e305ca) (w 0x16fc1fc80e502d1 0x1e20b4c2e305be 0xb840d58737176a 0x5a438187a305ca))) (q (q (w 0x14bc03f87230e4e 0x96c014873b0e66 0x1cdc49187e48357 0x5a438181ab0b76) (w 0x14bc17282df0e4e 0x1c8c014873b0e66 0x1820b4c09300fe 0x5a41eb40619be2)) (q (w 0xd8439d416980fe 0x5a41b3809f0052 0x22a434e41698e66 0x7220d5c3511822) (w 0xa439d87330a5e 0xb9416f870300c2 0x186014873b0e66 0xa439d81170e65)))) (q (q (q (w 0x18411e82cf1af6 0xe3c0d5863480c3 0x14bc17082df06de 0x1c7c014873b0e66) (w 0x1d1a030c06102d2 0x16e438185ad03da 0x1c0a08bc061015e 0x1c9a0b4c035181e)) (q (w 0xb845ab81370896 0x78c39b41ab85c6 0x5a4014873b0356 0xb8c1728b05022e) (w 0x1840578415022e 0xb8c16f83f28053 0x45e10a820a80c3 0x5a601481d70dcd))) (q (q (w 0x18420885830e85 0x1c8a030c0290dce 0xa437380610b1e 0x92c39140618e56) (w 0x28342ca873b07e6 0x15541b987470f8a 0xb8c17282dd05be 0x2b220d5c16900c2)) (q (w 0x1cec29b871f05ba 0xf2c03087330a5e 0x1ccc0d581690e86 0xa4373858d0e86) (w 0x124c01486e70b06 0xb4c5b3402982d2 0x45e0e6811680c3 0x7c45698b6f08e5))))) (q (q (q (q (w 0x162c73481c882d3 0xa820d5c07f0926 0x296437441e38f86 0x273417542158d3e) (w 0x1e3c06d864c8497 0x1ad471e819b0332 0xed45fe42a18e92 0x345410c899f05b6)) (q (w 0xb3e68a801700ba 0xb0c16ec21117f9 0xb7e68a82d705b6 0x5c68a8561017a) (w 0x32e428b42e19a2a 0xd92171c09f0bd2 0x374432c42e58586 0x1b94172871b1272))) (q (q (w 0x85c319838f05c6 0x27c08784690612 0x1c5c691816304fa 0xb840f682cf006a) (w 0x27e16182d91a2a 0x19640b5ce3302d5 0x2ff42348211171e 0x1b940878d2302c6)) (q (w 0x345401a82e103da 0x16945fe4163813e 0xb7468a81ed05c7 0x34540f6809f02c6) (w 0x58e68a82dc813f 0x7b40b18d1505c5 0x280c43c846885bb 0x2e3c32c8e3301d6)))) (q (q (q (w 0x43c0b182dd17fa 0xd417081ed0dca 0x15ea0b1c09f1a2a 0xb7c1678163013e) (w 0x21d416f409f83da 0x5c04f805c82c7 0x292405e40179a2a 0x5ac087405d9a2a)) (q (w 0x196437282df0ac2 0x2bc234803502c6 0x17468a8a49002e 0x292402e82df012e) (w 0xc4c48440179a2a 0x17600b8106806b 0x29a04bc01707c9 0x2f63d2809f802e))) (q (q (w 0x1aca054c0170151 0xd429e4107975e 0x26b40f2812e806b 0x121a0b1c0d50852) (w 0x2d5c246416b889a 0xb3e1a487b883cb 0x13fa16ec7f3013d 0xa1c6d642df802e)) (q (w 0x9dc4b042e18516 0xb9621a846e85c7 0x2dc2189c80f0f85 0x1f0c288836f087e) (w 0x2ba1a4c7570f4e 0x175c05c891301a6 0x10a41c487690692 0x1d5c25184a50816)))))) (q (q (q (q (q (w 0x115c3dd8789026a 0x4c22684590fce 0x1dec3cc86d9016e 0x22340a4868f01ee) (w 0xd46455877a8693 0x2bc1a8858b0ed1 0x296c4e381370f86 0x29c1a4888d000a)) (q (w 0x22340028a5b138e 0x271c0534349802e 0xd26407834886a3 0x1f0a1b0c0af0f85) (w 0x2bc189436f8b16 0x2eac23e86fa8627 0x1da41e283490cda 0xd6a1b9c77b0626))) (q (q (w 0x86c3bd80131b3a 0xc4c1a48149162a 0x1eec2358ba686eb 0x1da42c981e11362) (w 0x15fc3dc438f8cda 0x1f0c0c580c3071e 0x2c5437d800b06ea 0x1da41b987890292)) (q (w 0x52469083490626 0x1bec09e81ae8187 0x7944078756827b 0x4f438b818b0196) (w 0x30c3478d150436 0x1dec1a483130ed2 0x96c075813c8197 0x6be68a86fa827b)))) (q (q (q (w 0x32c52d8717027a 0x143b480c30d1e 0xc4c1a4866d0ef6 0x1dea061c80f06de) (w 0x32e00b80c302ca 0x30c4488da9014d 0x5c065871702a6 0x29c28d8230814f)) (q (w 0x30c0058013000a 0x29e00b80cb0e2e 0x140a782311499 0x5c1a8800b0026) (w 0x2bc11287f28187 0x4f6473822a8197 0x167c1d383971719 0x19b441181990c8e))) (q (q (w 0x1c5c1b080130ef6 0x1412d80c30196 0x6a2065c0a70d5e 0x32c2a4835b0766) (w 0x32e06183610026 0x36520b2c2e50a91 0xd6c0b2866d0696 0x32c03580850c8e)) (q (w 0x1abc00980c306c2 0x1bea061c017014e 0xd6a061c0c303ae 0x4c21140cb82ca) (w 0x29c46886ae82cb 0x30c1e28d150df6 0x10a43b481e58ef6 0x29342ac81888437))))) (q (q (q (q (w 0x2572115c14f056e 0x1c5c3bd80c3089a 0x29c357822b1256 0x130a115c21b0946) (w 0x58c01f82f70666 0x8ac3b480fb135a 0x4c00281650436 0x12941cd8d8082c7)) (q (w 0x5c0cc82eb08c6 0x5941ad8d8082cb 0x345437d834b0026 0x58c33686470332) (w 0x59600b80a70d5e 0x7843dc84031b01 0xd2c009846b0f76 0x191c0cc8d150df6))) (q (q (w 0x29c35781630cda 0x5c06181650ed2 0x86c58884a28437 0x30c3bd81650ed2) (w 0x29c35781630cda 0x4c0f2859e8187 0x36c3b441638186 0x30e00980c302c6)) (q (w 0x1abc0618d9302f9 0x1c5a0b1c017014e 0x33c0c387b91c6a 0x191c26387bb042e) (w 0x4c0b18307032a 0x1abc061868f0ef6 0x12dc56d40cf814e 0x131c00584050b92)))) (q (q (q (w 0x1eec46787af0026 0x1a3c3bd8013098e 0x1da41a580c31b26 0x29c35780cf01ea) (w 0x2d432341638eae 0x1a3c3bd875702c6 0x5c05386af0186 0x33c009834b026a)) (q (w 0x157a05ac0a70d5e 0x1eec50f87171532 0x5c13e84930ef6 0x162c061868f016a) (w 0x1abc06780f50ed2 0x33e0d780b5814e 0x58e26184670949 0x75c0ca8a5d0df5))) (q (q (w 0x10a43b484050c8e 0x1a3c3bd80130946 0x33c05386af0186 0x1c5c0ca88fe82cb) (w 0x318402f81ed0c8e 0x17e253868f0ef6 0xd8405c806b16b5 0x1e6436c83a70eae)) (q (w 0x5f205cc3890ef6 0x74c05c8647032a 0x17c1ea80af0aea 0x1a3c05b8005094e) (w 0x1bec07a80c31b26 0x29c357890d1a2a 0x1600b8013019e 0x1d5a02fc3051179))))))) (q (q (q (q (q (q (w 0xc141c0844906da 0x36a40c188df00d6 0x10d41d983f50b0a 0x484002840b0606) (w 0xfbc68a86fb01ea 0x364c3bd8013121a 0x33c05386af0186 0x2432002c165089a)) (q (w 0x1abc347877b14ee 0x29c061866d019e 0x5f2002c005002e 0x5c0c040b7802e) (w 0x30e00b817e8173 0x99a067c01704c9 0x5c4e54165802e 0x5fe00b8acc82fb))) (q (q (w 0x11fa0c0c0170ff1 0xa42ff41af802e 0x6014800083cb 0x17ea10dc02910fd) (w 0x5c4f0422b8052 0x99e0148b6a84cb 0xd12172c017164d 0x5c49e4305802e)) (q (w 0xd1600b8bac8627 0x27d21a4c02908b9 0x5c1bd4351802e 0xdbe00b8cb686db) (w 0x16621b9c017078d 0x5c13a4375802e 0xc8e014832284eb 0x20aa00dc0290035)))) (q (q (q (w 0x5c2a8437b802e 0xe3e00b8ddc8703 0xd021cbc0170979 0x5c01d43418052) (w 0x38601480e08077 0x146a0a0c0170281 0x5c023439b802e 0xa403a40478052)) (q (w 0x5e00b81e28053 0x2e6a00dc5bf0035 0x5dc25a40759a2a 0xcc60bb833083c7) (w 0x9fa066c00b0199 0x345411d41e383c6 0x9fe299809e8477 0x15c21d9cd1510b1))) (q (q (w 0x14bc04f43c78b2e 0xf561b386d68797 0x1a200dc1970035 0xa4c2e34069847a) (w 0xf9629a809e87af 0x15721f9c4610fe5 0x1a32201c8c501ea 0x126404f44058a5a)) (q (w 0x108e6f8809e882b 0x86a21aca750f75 0x185404f421b8456 0x112609d80b6887f) (w 0x27a225c06b0185 0x232404f4457910e 0x11862c58b2c88bb 0x51401444638da6))))) (q (q (q (q (w 0x120412682490032 0x39c0cd811f016e 0x69433440198836 0x141c3e440298c86) (w 0x5b418a81b5011a 0x197a08fce1d00ce 0x4320a2c75b04ee 0x14dc052416d933e)) (q (w 0x153c0f38290814b 0x119e10c82db133e 0x11a61b4808d1bd5 0x11f604080930c71) (w 0x387423fcc831cb5 0x120623e8639101e 0x73410c899f1be5 0x14dc29880290c8e))) (q (q (w 0x69408d8ce70902 0x76424582908903 0x345410b82db133e 0x2d6a240c11b0902) (w 0xa54014448d8102 0x5344b786470a5e 0x387440f82191cb6 0x11f431c820b101e)) (q (w 0x12042468ce7034a 0x2cfc5f444b58236 0x43423489ff17be 0x864233899f0416) (w 0x14c401486470afe 0x345425a83670a6e 0x46c240848d19ce 0x2acc43d41a5834a)))) (q (q (q (w 0xac416288290d66 0x221c4648ab70afe 0x123c105808506e2 0x7344194469842e) (w 0x120644388c9156e 0x12d610b81cd02d9 0xea44cf885b08cd 0x12d45a8852f0d5e)) (q (w 0x345410b84690902 0x123c0d285ed03c6 0x19a208dc19b0236 0x864336852f052a) (w 0x3f4016807d19e2 0x207c0c78e5b029a 0x46c70e8093101e 0x8644cf8c1c834b))) (q (q (w 0x14c4334866d022e 0x12aa234c65f0a6e 0x8b2240c20b039a 0x13ac3e18481172a) (w 0x14c4310446988d2 0x23468f84818d8a 0x2bfa255c4eb010e 0x2941488c2f0142)) (q (w 0x8642bf82db133e 0x14d429b866b0cd2 0x12ac452865f0cda 0x345408d81a508d2) (w 0x2e542f980c68143 0x37ca052c48f0bda 0x674063cb951356 0x474050848f0bda)))))) (q (q (q (q (q (w 0x28624780a10bda 0x4220d2c2c11be5 0x20440508ce70be6 0x264c270835e8213) (w 0x207c672805900ae 0x11f448d835f901e 0x14c432186450c72 0x339c323852f0a5a)) (q (w 0x11f608480a10252 0x1a0448d809306bd 0x14b4298868b0d1a 0x11f40d1868f0a5e) (w 0x2840948ce70212 0x246c4078e5a8143 0x15fc27d41099c3a 0x203c276435f89ca))) (q (q (w 0x3d40c8869e88fb 0x7140b286cb01ca 0x6460d8822703d6 0x250c10585430a1d) (w 0xb9c178835f09ca 0x12bc0da819105d2 0x210c43280af0362 0x15944dd8e008323)) (q (w 0x1d142738809107e 0x27a178c1b505d2 0xa7441c435f8902 0x89c257835f09a2) (w 0xbc40fb429d9086 0x80c272857f053a 0xb9c0da81eb0322 0x646230825b0362)))) (q (q (q (w 0x6c40c8858d0dd1 0x136439e4191815e 0x96e0f6819083ef 0x7de296853503ed) (w 0x20843a280f51cb9 0x21042c5857f015e 0x20e42c688650362 0x31844d08502853b)) (q (w 0xbd460a840b0946 0x197407a819105e6 0x15fc3a2883903c2 0x96c41f858b1042) (w 0xa740d8858d10ca 0x35ac5ea429d815e 0x162c41084590c4a 0x2c0c39c42f18816))) (q (q (w 0x16c417483d104c6 0x15940da82f104c7 0x20841e2857f0e8a 0x113413142f18b16) (w 0x15940da82f10946 0x20e41e2857f0e8a 0xbc641f858b1042 0xbc4420845304c5)) (q (w 0x20843a283c50aca 0x20e40da858b0afe 0x2bc14e869f107e 0x64612d81910362) (w 0xac432e8b930989 0x7ac3fb8cd90332 0x16fc0a381b10c6e 0x2664305872904b7))))) (q (q (q (q (w 0x6c41c9808500d6 0x61c32e42639086 0x208214ec6370332 0x75c14e821500fe) (w 0x1ac0ff808504c6 0x1c844cc860b0726 0x1fdc39441d78362 0xe1c03580850142)) (q (w 0x7c44cb88431082 0xba41738e711cb2 0x1c844cc860b0322 0x9fc33c42158362) (w 0x20e412d87051542 0x2664305883f0b5a 0x2140c8860f03ae 0x2c12131c1b10e42))) (q (q (w 0xafc28282ab0886 0x30c31284ad026e 0x2a8414e838f0cf2 0x20e4249825b0e0a) (w 0x75c4cc860b03d6 0x7fc10a81910c1e 0x6c439080850c6e 0xba4173838704c6)) (q (w 0x1c8454b81b10e42 0x75e0d882e905ce 0x856550805d0cf1 0x33fa12dc1c91085) (w 0x96a131ce6b1542 0x64430781d70a6e 0x75c10a81b104c6 0x82a0c8c1b11072)))) (q (q (q (w 0x345410b8bdb185a 0x75e29b8caa8363 0x8562038531059d 0x1dea12dc0130321) (w 0x24c2131c74d0a62 0x106410d429d844e 0x9ac1a780490786 0x30c36d8bd9049a)) (q (w 0x33e408e404988aa 0x26ac16c82170252 0xb3e6dc869a8437 0xac415b815b0cb1) (w 0xbc608d809e82b7 0x21b2179cb1f013d 0xd3e50082f5887a 0x46e08d839b00fd))) (q (q (w 0x194403f815b1a11 0x345404185ed1bca 0x56e247811b0cc6 0x4ce247813319cd) (w 0x4cc07f80a10735 0x3fe03f815b0236 0x15aa08dc0430cc9 0x2342914133967e)) (q (w 0x4cc59f814b1082 0x32c4025413381fe 0x4ce07f81330316 0x20ec61e89a91081) (w 0x169a0adc3770526 0x67c31f82171a4a 0x3fc08d81330d0e 0x12c59e81aa86ef))))))))) (q (q (q (q (q (q (q (q (w 0x18fc0ad870d06ee 0x46c0998687033e 0x116c125404b81fe 0x67c33e4133893e) (w 0x212419a415b8c66 0x109c1f183f5043e 0x204c19f8c3f084a 0x67c34741ab874a)) (q (w 0x67c34a421f8c8e 0xe945c1424b8c9a 0x192a19ac3670356 0x1d121bbc693033e) (w 0x2f21c7c3ef15be 0x162c03f83250b72 0x4c004819105d2 0x266411e8705001e))) (q (q (w 0xd161a28c9e864b 0x6e4289886d0dc6 0x6d40c886c50376 0xd741a9886b0c42) (w 0x109c17585470176 0x32c412a8b3f084a 0x124c435835e8177 0x129c03f846505fe)) (q (w 0x95465880bb0946 0xf041cb40bb967e 0xddc6a18219043e 0x1fc019824b0b02) (w 0x8f419280bb02b6 0x128c22680ff0236 0x38d41cb40338096 0x87c03f830f0373)))) (q (q (q (w 0x56c0b184670496 0x2ec2138377047a 0xcc07f811b1a2a 0xca0adc04b064a) (w 0x244c04f41639716 0x1fa1a9c7f1061f 0x109c212841f054e 0x1a32153c23d06a6)) (q (w 0xb9428a8645033e 0xa9c1258d4303fe 0x4941ae821f02c6 0xbac459815b0756) (w 0x46c05d8033083e 0xc9411e804b01fe 0x36c09989068067 0xc940198bdb1a12))) (q (q (w 0x350a019c04b047a 0x1fa025c0db042e 0x7641fd8307072e 0x64c6d58dfb03ce) (w 0x46c150804b0fd6 0x94410b803301fe 0x4cc06d8bdb1a12 0x164c61782908177)) (q (w 0x3c009838f0322 0x342412880bb0012 0x18da05dcd1517b6 0x18f2092c69f0332) (w 0x81c0f58cd9028e 0xb146f486330562 0x84416d81d9056e 0x124c01d4133834a))))) (q (q (q (q (w 0xb6410c864700fe 0x9540cc86390266 0x18ac07f811b024a 0x11201dc0330176) (w 0x33a403f858b08d6 0x305c357825311d2 0x84410c82731852 0xcfa022c2d905ae)) (q (w 0x84404f888700b6 0xadc41982c5163e 0x49412a803b008a 0x3fc08d80bb0c56) (w 0xadc04d403b8066 0x9dc4b0807e808b 0x1c3408d8dfb0f1a 0x1162d38217008a))) (q (q (w 0x3454481823715b1 0x14bc2c587848137 0x26c03f87890736 0x1a9c10b80e7008a) (w 0x20c01d85ed03c6 0xcc07f811b1a2a 0x2540c8854a8067 0x39408280cd019e)) (q (w 0x22fc11482730812 0x1fc1938333135a 0x129c12a807b08de 0x70a01dc4290946) (w 0x10a401d8b950aea 0x1a541cb868e8077 0x18cc2ba84c0808b 0x192c31e864d1c6a)))) (q (q (q (w 0x3e42c08045032a 0x10a4251803d083a 0x345404180330076 0xc254852a807b) (w 0xc74130829a812b 0x146408284308137 0x15d42c580950136 0xcd452880f9135e)) (q (w 0xf417f83eb07be 0x3454041803b0652 0xcc21484a3094e 0x34bc16f403b80fe) (w 0x124c25383b70b16 0xec01ec42900fe 0x2e44019403b8066 0x26e16086e2812b))) (q (q (w 0x37e45f582e5193d 0x26c086843b0442 0x12dc5c88d09058a 0x22c204dc033172a) (w 0x2ee6d58c17032e 0x25601d809b012a 0x2ea04dc1c502c9 0x267c04a40bb9722)) (q (w 0xec6c78095842e 0x5434f40ff8066 0x56004800f0026 0x41428c8039000d) (w 0x41670689268073 0xcc07d80cd0225 0x33601d8095197e 0x32fc14587531065)))))) (q (q (q (q (q (w 0x254082803281f7 0x44a082c0cd0076 0x5c40ba804d0022 0xcc082828b01f6) (w 0x3fc01d8095197e 0x46e07f80330072 0x102403f849b048d 0xbdc17c842d065a)) (q (w 0xfc1458104824b 0x46c04a8033024a 0xa2c458403f819a 0xcc066803f0256) (w 0x3ec10d803b01fe 0xcc066803f0256 0xe407f803b012a 0x44a01cc03301fe))) (q (q (w 0x27a003c007001a 0x354003403f8142 0x25465f80ff0072 0xcc4d580330076) (w 0x2e3c1458c6e8073 0x145a01dc0c50022 0x25cc1ea86790676 0xa3c17083ff0b96)) (q (w 0x280427584ab17fe 0x37cc21d8c5700d6 0x24c3628dd11356 0x8f4604803b02b2) (w 0x205c028810100fe 0xcc01c8dd11032 0xcc01c81011976 0xb5c0b089268077)))) (q (q (q (w 0x10b46ef8b06812b 0xb5c12b812f0256 0xe40808817133e 0x3160198287037a) (w 0x8f44d580951089 0x25640c810117b6 0x3360c882d1040d 0x2fac362834505c1)) (q (w 0x33416c80930432 0xa2c0e98191107e 0x162c25b80111a2a 0xa2c40c881700a2) (w 0xe401d80c5012a 0x23440b403b8066 0xce01980390076 0x10ea01ccc67048d))) (q (q (w 0xee105820d03be 0x1202028c0b50c41 0x359204ac531000a 0x25c205ac7f103da) (w 0x19e2062c18b01ee 0x3274062814b0292 0xb045c88c9e818b 0x31745ca8c9e819b)) (q (w 0x2d417840cd819a 0x2d401f80cd0cd6 0x6bc2f28754819b 0x68c32280b50f5e) (w 0x42c066868d0ae6 0x1dc0c6818f009a 0x19ac0d186450ae6 0x136066868d0342))))) (q (q (q (q (w 0x13433c80f71975 0x19140d0866b193a 0x33434685730346 0x2ac07b8158809b) (w 0x348410b8cbb030e 0x1154026826a80ef 0x31403b40cd8ef2 0x17cc6e88c9e80ef)) (q (w 0x9341cc87af1b62 0x1dc322804d0492 0x3562c48754818b 0x860498021031d) (w 0x3de3d2891b14c5 0x162c2bf8c590ecd 0xa4c68a80c501ee 0x31614987f1013e))) (q (q (w 0x49c64f89250cf1 0x34541478aad0242 0x3de39c8d2b111e 0xac00f80390811) (w 0x206403f81550cf2 0x10443b388170202 0x102c44780f70f66 0x534066868c803f)) (q (w 0x3f406287150316 0x191448d8755071a 0x21c406a402b80ee 0x7c015888f0cf2) (w 0x191402680c50e2a 0x7a43da401f80ee 0x3b402487788057 0x1c5409c89c101e2)))) (q (q (q (w 0x1ab402687950daa 0x1a342c087b3003e 0x10542c587f309d6 0xac6e08d150df2) (w 0x10542c587f30432 0x7b408c402b80fe 0x376201cc779009a 0xe420887b30c2e)) (q (w 0x1be40158767009a 0x1de400f86ad1a2a 0x1d9c07a804d1c0e 0x1ab468a86f90056) (w 0x59200fc779003e 0x375c0b2401d803a 0x27a015c0b900d6 0x7b417e4039816a))) (q (q (w 0x2d643da40778432 0x29d43d7877900ee 0x1de026801f0cd6 0x1ebc03b81e91b7d) (w 0x2e2203bc04d14ea 0x33bc5358995179e 0x1dc3aa836d0d5a 0x19ac68a86f90ece)) (q (w 0xcaa03bc779003e 0x153c45184c903ce 0x1ebc29c821901c6 0x342432283990646) (w 0x1e546d8844f058a 0xe243aa87790e72 0x92401c804d049a 0x161c34640c5809a))))))) (q (q (q (q (q (q (w 0x3163bc804d018a 0x3141b384bb0071 0x106c127407780ee 0x1dc00f8c0d0cd6) (w 0x113419c401f891e 0x16441618b8080ef 0x3363f8809e818b 0x5f206ac4cb0625)) (q (w 0x22c34c86e51bde 0x11ec38540f79a2a 0x2a43c740fb8e1a 0x1d3a07fc7710153) (w 0xd0c115410199be 0x79430340e181c2 0x1f4c3b84105838e 0x3ee07a80fa8217))) (q (q (w 0x44e3858dc51ce9 0x4c17481910a2d 0x46e4f4809e8233 0x273a092c05d0ee1) (w 0x50433b83310682 0x49e24983c5154a 0x15b2095c08b0cf5 0x44003412f9b8a)) (q (w 0x1bec29786f6800f 0x1aac1e586ae8267 0x1b9400d867a8283 0x12fc37986b70de2) (w 0xcc459680b701ea 0x52e1aa86e48293 0x27a0adc4050d1d 0x14b43da41618266)))) (q (q (q (w 0xb9437d41638f76 0x121c3ad41718df2 0x26fc08341758c12 0x25e2d98096820f) (w 0x62e25880010c3d 0x1b9433d801b0ddd 0x6e37886f30d6e 0x12ca0cfc39b015d)) (q (w 0x2cb20d0c421066e 0x2dc0d1c0f500fe 0x6be3b18a64834b 0x37120dec9390cb1) (w 0x51c23141c38b16 0x74e5d78b2c838f 0xd220efc395013d 0x87437541e58832))) (q (q (w 0x121c0ba87b883cf 0x1ecc29687b882eb 0x1be42ae8304840f 0x87624980bc8437) (w 0x1c3210fc281013d 0x1fcc20a4229839e 0x8de3698b2c8457 0x2cb2123c243013d)) (q (w 0xe7c1d7424b8852 0x98603f84be849f 0xe941d18aed0705 0xa6e5ee809e8503) (w 0xc240eb844307f1 0x1bac50c82648543 0x103438e42658c62 0xf5c39480da854f))))) (q (q (q (q (w 0x69c08242e59046 0x202c4d1410583aa 0x374408641a78492 0x194a0eac9ab042e) (w 0xbae36c867709d6 0x18a2178c01f1ba5 0x4140b240c7818e 0x4161138961027e)) (q (w 0x82a03ac0751a11 0x41217bc06b0136 0x296400e86d30286 0x1d3c2988788803b) (w 0x2d842758686820b 0xbe6466875a8287 0x1c02056c0ad0e0d 0x202c5ec894f0b42))) (q (q (w 0x21a437783c5182a 0xc1624781771a2a 0xc1411380f50039 0x76264858b165a) (w 0x1b9424780fb1659 0x278c38e40fb9a2a 0x70c2c580fa860b 0x76057848f003a)) (q (w 0x1dfc33188010f01 0xc1e275833081f7 0xc4e1d2807b1639 0x195c71a81350e01) (w 0x37459680f70cf6 0x1bfc37886ef0b16 0x37668a86e90dca 0x1a1406582e30cc5)))) (q (q (q (w 0x3de39480f513ca 0xb8e57c877f0ee2 0x5dc00e80dd08c2 0xc8e0658374863b) (w 0x158c38e82c51985 0x5f414281e10662 0x2cb407a83230cb2 0x1c1438d870d0b16)) (q (w 0x5dc00e80dd063a 0x71c13140dd815e 0x67c06e8d1503ce 0x5f606e819f015a) (w 0x345437881c70ee1 0x12cc38041c7803a 0x4b433d86e91c6a 0x8cc37f86ef1a2a))) (q (q (w 0x71c0be819f1a2a 0x267c08b8200825b 0x1ca410c80b900d6 0x4b40be80f515f2) (w 0x13ac1ba412d88c2 0x1b9407a82850cb2 0x1c7423085651a2a 0x1c6c386850b0342)) (q (w 0x67c0be812d0e0a 0x15fc05780dd003a 0x85c6c88006803b 0x43206ec2db0422) (w 0x2e544d58007042e 0x5dc0fc80dc800f 0x20c113803300a6 0x754182412d9a2a)))))) (q (q (q (q (q (w 0x1c5c386826d0142 0x4b438d870b0386 0x5f600e81770736 0xa2451e82d10219) (w 0x5f406e828f051a 0x6a20bec01d02ee 0x6860428b8d074e 0x4d406581950089)) (q (w 0x5dc3948e390c7a 0xcc55f80528387 0x1dc25141c78106 0xcc0298077838e) (w 0x32c33e41d59a2a 0x18cc0cc81950cb2 0x7540e141e78e0a 0x740be81a103ce))) (q (q (w 0x51c39484388387 0x15fc0e141f98662 0x25742488c148387 0xeea100c03300a6) (w 0x98a119c4a51372 0x3454019805300ee 0x740e1817d039e 0x26ac5ca86bc80ef)) (q (w 0x6640ca86590cfa 0x1dc056839a82fb 0x4b400e40778386 0x3d460a870a825b) (w 0x159c0298d150106 0x4b600e8033025a 0x1a120ccc2190bdd 0x1e0471c89410196)))) (q (q (q (w 0x18c2058221182a 0x3d40bb88131592 0x20c113803300a6 0x3d40cc41c39a2a) (w 0xcc0298d150106 0x49a0ccc077003a 0x1c1c237871d0616 0x204c41784a30966)) (q (w 0x30541fc840b0642 0x345404180f50992 0x1c2c1e2870f0e0a 0x14c0cc8077025a) (w 0x18a00ec01d0066 0x1de38281e70442 0xbc2026c04d0f0d 0x9cc69341278b7a))) (q (q (w 0x7600e80ae825b 0x28a0ccc40b1a5d 0x1e1a168c8bf192e 0x9fc37b401f803e) (w 0x155c1ec83c885e3 0x26ac67e43058ab6 0x332a18ecb950617 0xa2460e43219356)) (q (w 0x5dc06e828f051a 0x374170866c8513 0x740a38246851b 0xc74024868a848f) (w 0x1e445f680ed01e2 0xa7429786690da2 0x345409985811c76 0xac416b4049816e))))) (q (q (q (q (w 0x19b41708495051f 0x4cc2c08e3b053a 0x8dc12180491a2a 0x27c1238d150266) (w 0x27c09981a5003a 0x12600e8d15048e 0x2cb431e8527011d 0xcc4162807f1a12)) (q (w 0x37c42dc89c70c2a 0x23e08580490b7e 0x16fc04781a50ddd 0x12668a80490b72) (w 0x62a047cd1504c1 0x2fb404f4133835a 0x336409680ce8317 0x82410581eb038a))) (q (q (w 0x6b618e8b50825b 0x318c0d6852f0519 0x8040908e3b1b36 0xfcc04281470416) (w 0x2843e18243042e 0x740bb819b013e 0x20c019805301ea 0x740c58d150092)) (q (w 0x31e0638cbe8317 0xb14086828b03c5 0x85c68480dd133e 0x66c0638781035b) (w 0x32fa063c177033a 0x34640d685ed000e 0x16fc2d98177018e 0x19a2024c0490316)))) (q (q (q (w 0xc1425688d909d6 0x39c17582670c32 0x14ec0bb80f501e2 0x51c09c8227003a) (w 0x3a440b240c7827e 0x89c10c80c70056 0x31e024801f0057 0xb3412481e504d5)) (q (w 0x13ac1c480010f56 0x19a4107806d0b02 0x1e943c886d10c86 0x30c03581c90a66) (w 0x3b407880e7165a 0x7c06389c101ea 0x7468a80490432 0x7c00e8d1505e2))) (q (q (w 0x40d183d68003 0x34541838d5e80db 0x82403f879c818f 0x86403680b900d6) (w 0x40a380c7003a 0x1b600081a50092 0x522076cd151431 0x5dc03f894f09d6)) (q (w 0x1b407680b71a2a 0x83a000c0490002 0x1ac0e487a50752 0x345410c802b0186) (w 0x23b403a402b803a 0xac178406d95b2 0x2b62015c01d1a2a 0x2dfc0e280cf04e6)))))))) (q (q (q (q (q (q (w 0x83a03ac0b900d6 0x1d2067c3a9010a 0x1d60d28147018e 0x1d40368d150035) (w 0x7c02480010056 0x6e17b80b88003 0x13c2015c2c5085d 0x2cb47028413009e)) (q (w 0x3ec24585811146 0xcc427586630056 0x402481470432 0x198c06a89f2809f) (w 0xcc43ec877f09d6 0x13c090807f165a 0x740248147013e 0x1ac5e58208809f))) (q (q (w 0x1b610c82270186 0x13c0d2804f0092 0x184a03ac0ed009f 0x5dc37580350a6e) (w 0x345400e827d0dee 0x3561f78958818f 0x3b643d85411a7d 0x25241598d55106d)) (q (w 0x195c27585690cf6 0x114c66280ed1732 0x1bfc00e82190e02 0x31b206acd1501aa) (w 0x14740628c5512c6 0x31c06a82191a2a 0x13c00080490dde 0x7468a827d00ea)))) (q (q (q (w 0x32640118d70818b 0x95c0c081310dd6 0x13ac10c89490592 0x15a456c86311146) (w 0x38c13840239a2a 0x8c4a740c79a2a 0x2dc0bb8d1501ca 0x1242bc80c5018e)) (q (w 0x1d468a801d009e 0x13ac3e5867a8047 0x31668a8177129e 0x3154161844b0111) (w 0x253c2b488a3018a 0x2dc10c81771a2a 0x8c090807f10d2 0x468a804f00ea))) (q (q (w 0x39c00d40018092 0x1bc410c84eb0cca 0x89c09c86871a2a 0x1240008d150de2) (w 0x345403686f08037 0x6e00d80490002 0x1bc2011c0010215 0x8c0008d15034a)) (q (w 0x337c32f40018036 0x383414580cf1746 0xa244cf810d1aa2 0x3d40bb821901ba) (w 0x3454041803300a6 0x12400e819b0037 0x402027c0010047 0x33dc0c98143019e))))) (q (q (q (q (w 0x86406e801b0916 0xcc02980f502ee 0x13c3c28d150106 0x6024801d0002) (w 0x49c30a802b0661 0x2da00dc0010092 0x16fc2dc801b011e 0x31dc000401b8002)) (q (w 0x4011801a8003 0x6e28e85f68003 0x8e000801d043d 0x46a024c36f0e35) (w 0xe02027c001003a 0x1b94073865909d6 0x1b6000804f1a2a 0x1ac107838902f5))) (q (q (w 0x39c32c84eb00da 0x39dc10c870d0dca 0x3454027801d013e 0xac153406d8002) (w 0x83c1c4870b06ea 0x86403680b900d6 0x345400e809f1cee 0x8c02780010e1a)) (q (w 0xb3c003826c8047 0x438681770046 0xb5c5ca8884800f 0x52c1b682c50cb2) (w 0x1c2c30a807f165a 0x1c3468a81770926 0xf72000c001000e 0x102458d8007862e)))) (q (q (q (w 0xf42148c610532 0x2cb409a80cb0a92 0x407280f50696 0x8e68a86e50e0a) (w 0x8c1ba84390091 0x7438987050002 0x2e4c1438b408093 0x10a407289ab0d7a)) (q (w 0x1b941a580f5165a 0x432027c0011a2a 0x85c684836904a2 0x1ac31981b117b6) (w 0x1c1c02780b906a2 0x962024c01d0092 0x4d432c8e3304ee 0x3454372807f0c2a))) (q (q (w 0x1c4c6f8871b09d2 0x7438b80490926 0x1c6a036c0010e0a 0x147a03acb2d037a) (w 0x1d44d586151ba2 0x1c4c03f8b2d0612 0x37c468a86e5003a 0x1b4383849300eb)) (q (w 0x1022024c7170092 0x23f41d082d3000e 0x10a425384a30532 0x3d41a58b2d0342) (w 0x584003c0e50002 0x952036c01d1a2a 0x40a383310e52 0x12403680b70113)))))) (q (q (q (q (q (w 0x424782e2818b 0x31c0fc80b6818f 0x12400080c5165a 0x3454036827b00da) (w 0x2c6c05182fa80db 0x22c2b481350a92 0x394003894f0dd2 0x7400081771a2a)) (q (w 0x1f641b78dec818b 0x48406280b71256 0x1b6036801d00fe 0x1b43e181cf0091) (w 0x4cc50640c5803a 0x1fdc09080730dfe 0x2cb418480f301de 0x1bec37786eb00fe))) (q (q (w 0x345406281a30dee 0x74036804909fa 0x7ac147829680e7 0x59413981c5041a) (w 0x2e4035822712c2 0x36c0238b2c818f 0x1f646b087290d92 0x2dc47f83d70662)) (q (w 0x11e000801d02ee 0x1240368073018a 0x11ac163847480db 0x1ca41ba80739a2a) (w 0x37c42df808f0c2a 0x4024806d0b72 0x136412a83748093 0x1b6011800106ce)))) (q (q (q (w 0x2b2438d81e11b95 0xd9c26c83310872 0x2dc68a86e50002 0x166c32c806d165a) (w 0xd9c26c83a515ba 0x7413e80490002 0x355468240238046 0x1c0410c82b31a22)) (q (w 0x168c33d809f0472 0x253c1a5808904aa 0x8c00e8d1502ee 0xd9c26c83a50b36) (w 0x2cb2036c0010092 0x7e4044877f01ee 0x468a81471432 0x22403680b68113))) (q (q (w 0x7413e8add0046 0x10e423340238092 0xd9c26c83a51a2a 0x226000833100db) (w 0x2da047c34b016d 0xe942cd832f0112 0xd9c26c8023073a 0x34540bb80010092)) (q (w 0x18cc0258b2c8047 0x1c2c0278351036e 0xd400087130e0e 0x124011801d04fa) (w 0x28c28c83dc8097 0x15dc214803d18c2 0x3941a58a5100f6 0x12c03d8a7e807b))))) (q (q (q (w 0x9f40118035007a 0x13e00e80010092 0x13c02182e506e9 0x9f401a8001007a) (w 0x12c0248023003a 0x2cb407a80c6807b 0x1c0201ec04b007a 0xf437b86eb012e)) (q (w 0x9f401a8d150096 0xf60248023003a 0x10e004800f0231 0xf600e827d007a) (w 0x18cc10c805b17c5 0x1c1c0d1837506a2 0x68c023404b8002 0xf401180490096))) (q (w 0x2cb4081837a808f 0x286401e804900fe 0x345402380230002 0xf617680428047) (w 0x10e24980238046 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033909279),(2,131956496031856),(3,932347381138317335),(6,12080971915),(8,12080971923),(10,1008913529519079457),(11,136905305669838),(12,2454419179369517882660587839938585),(13,1139543212648161425),(14,15503671327),(15,15705309290),(16,14161666207),(17,1058448175200993311),(19,14362230870),(20,8486186900221437157409),(21,139104396075165),(24,8892398124748231852202),(25,1761313),(26,1139543212648317134),(27,102265051635847),(28,1917038),(29,101716906524814),(30,1925315),(31,79173025275937),(32,136351992373368),(33,1058448174731231263),(34,9298276037809067155484),(36,1080993115667693599),(38,128657893703713),(40,72543850833281343355224119),(41,14362001441),(42,14027415695),(45,8892344074953217671325),(46,7181393999),(47,123708951339079),(48,71335294344914989869572290),(49,1085491219147538608),(50,53197237586544615273988151),(52,127006143668339),(54,1085491219147235480),(55,1135036314150199438),(57,9335169517712699531378),(58,6862742800851584630815),(59,72846082598961958413934623),(60,8634112168222034051231),(61,1085491218274820249),(62,11812397191),(63,1761394),(65,12214255649),(69,123707273224246),(71,8301719410551376044058),(74,72543851139528318314733647),(76,102814874550386),(77,91812912316438),(78,1117006519592108152),(79,999534),(80,79172287078433),(82,8892042298590455668769),(83,131952066846832),(84,1135030258782437467),(85,11812429963),(86,1080977172749738042),(87,1892466),(88,1080992565912526906),(89,6936818038314202529935),(90,1917051),(91,17594266632214),(92,17594266599438),(93,67706487437940282522476577),(94,128658297176186),(95,7158106903557298151558),(96,64683361205110428108324894),(97,17594266632206),(101,1013423728632242329),(102,15704997998),(105,76473229073769164979773555),(107,8117508746471296704656),(108,842266599142613106),(110,123157651636257),(111,16175153339),(112,145657470359732989718342727961833950560262),(113,16980582641),(116,138549069201438),(124,1013431425616298014),(127,138553498386528),(129,132506252230801),(130,1080987069696565344),(131,614090802635495674542060470302),(132,113810125070489),(134,12081037480),(135,14362787926),(136,1135039611007344809),(137,623996741465752983161218220064),(139,132506654679182),(142,86871955939358),(143,12254373960559955087875172556066847569956297850807177555607666),(144,2039922),(145,116561924391106),(146,123152483745871),(147,1053965470590263355),(148,711654512695975969),(149,123707272380444),(150,53197975487832211023151126),(151,614090803299830722704764780576),(154,1139534414675984537),(158,559612373299330689999435923570),(160,1080990365010313246),(162,9150512885651294593079),(173,1080992563899260956),(175,6862891436133170233377),(176,1080990366620926006),(177,1135039063197188207),(179,9298240005718077456480),(180,129205166882958),(181,995362044612632608),(182,1441960),(183,2040049),(184,1080992565644206134),(185,7637825843261164798098),(186,74962256181057245143556128),(190,837701418742964241),(191,68727597850734),(193,247715023680618510),(194,623996740801143223123798769696),(195,12550799513),(196,102815746990234),(200,94018043199622),(204,123708950847577),(207,1892462),(208,15101190289),(211,8855364965629810114592),(212,1013431426153570446),(213,1085491219684516034),(215,1053963822799904966),(217,873796743799586950),(218,124804368777350),(219,4243215057748434214934),(220,614065412204744604099581534267),(221,873797843311214726),(223,1139534415280070850),(224,9298276029016866521177),(225,596755108650732423461797634079),(227,8006706646350152605727),(228,8188182587),(233,963836847220981792),(234,8301552797158184591391),(235,463918595677175822),(237,102816485367922),(238,1008910232930467870),(239,138550948290670),(241,1008893188419813409),(243,68009715143118106252288031),(244,16175153277),(246,2072763),(247,16980582587),(249,1058472368484376715),(250,2031799),(251,123708145262699),(253,1053956125546889354),(258,1085466478122352670),(259,1117024664687673455),(266,76171477301759366063349871),(269,1080992565644124214),(270,128658297176179),(274,8671005645374336647302),(276,1008908578830794848),(277,131957100691571),(278,12081045646),(279,9150269670931055558678),(280,7158178972145177116786),(281,8855450586256848289936),(282,15705333875),(285,12483715218),(286,14429937823),(287,6936818044912748806259),(288,15235178610),(289,131956831281242),(290,1139534415615557826),(292,53332220182560),(293,123709622001750),(294,53332488683552),(295,626472622171607639256303214706),(298,1013428127551471773),(301,107213860454534),(302,8634008563437687357575),(303,126454508707985),(305,131955220668506),(306,62266542718683123093340191),(308,12214255646),(309,53332488618016),(311,9298100349041128431648),(312,1117019165787865203),(314,7718420571),(316,132506923319483),(318,15436898419),(319,8188158055),(320,623996742093032377857737351310),(321,1139543212648120507),(322,544999332425162777),(330,129208120107143),(333,126456320344166),(336,31133197554354716489728014),(342,436899747497443360),(350,1139540460647653546),(357,9298212968720438624282),(360,4482947376886669913879080384798864),(361,1013426478418354370),(362,579418203894988751729802330138),(366,131957100691578),(367,131956832059514),(375,842273196212314227),(377,1135009371282849822),(378,9335169514963316482200),(380,9150512885652033036366),(381,581901340000755290431815221442),(382,15704998064),(383,1085491219483205826),(384,1121520016837673154),(385,1013429226861772953),(389,126455918043238),(391,131957100494970),(392,1013423729102020743),(393,614091105900270051831607476381),(394,9003029042994028437618),(397,963883583378350214),(399,579425459774610575093317304514),(400,113261778509902),(408,102265050619931),(410,132506252402895),(411,9335137998014409965762),(414,9297807598024261525520),(419,1135043460572577885),(421,1013393482733314071),(422,128656552321162),(423,1139547059931816088),(425,131957100495034),(427,1139531665762771132),(428,8486430078657456955414),(429,1013428677307285661),(432,131955220693103),(433,76171477306278366437310632),(434,16711647403),(437,16175169705),(439,67078330392679),(440,927828392308236318),(441,594273484292761450571537023064),(444,74962256181087482048905248),(445,62266394973562410019053594),(455,14430003320),(456,129205166858375),(457,13893132430),(461,942190),(470,1085496168090648672),(473,963857741633405062),(474,1139543209359646889),(478,74961665660066904733777952),(479,1139547610023592130),(483,1121528813467484317),(486,995414828553617550),(487,12081062056),(489,837768498012708979),(491,7600707109152417374230),(493,837756400364838942),(494,547234787217611050929297162374),(496,12081045639),(498,8188158031),(502,139104328573109),(507,48384350666774),(509,9298244508215709925542),(510,103916399624360),(512,1008905283853058141),(513,72544183072846247602348055),(518,563003285842821152),(523,74959230550247482564509726),(528,9335169526510873321587),(529,2039918),(533,810740302507901083),(537,74962403881174953736159346),(538,76171181631376704605380640),(540,1121520016166502557),(541,12080996520),(542,139102986379445),(543,16912957550),(544,8670983143871089336523),(546,436896997979717657),(547,127005405470855),(548,409845160357371926),(549,78617229123610),(552,16443531378),(555,1080977170870779934),(558,1035941174597074974),(559,4280162600086766542898),(563,1117025212699164824),(564,927827844431470616),(566,9335065929424584671426),(567,1013431425616593053),(569,12080971918),(571,508960090112655377),(574,1058472919917912202),(575,7637704235074498707594),(576,8855364977177434046575),(577,842272097640366236),(578,76171182131329593450250374),(579,544988887400505376),(580,463918595744325646),(581,16711622832),(582,11141374097),(585,1007731),(587,6899902032168378056819),(588,15704481907),(590,9187491980130221498512),(601,1139543211977146562),(604,102816485163122),(607,963870381855465495),(609,1013428127618662594),(610,12617941163),(611,1139534413803233425),(614,8264979098125117898785),(615,12080971943),(618,102816485294194),(619,71031550081317865295757426),(621,1044962122310926407),(625,1139540460714762354),(629,16174522521),(631,114905475416096),(633,40047740033817425005720157930313351337),(635,1080992019110232232),(636,529893348768790960947879149655),(640,15503540393),(641,103365569912985),(644,1139547610023583938),(655,102266662355067),(658,132503232209073),(659,1117015858930720855),(660,76171219020328988810092713),(671,1121530463204868249),(676,1013430876330541209),(681,131957099716698),(684,12617932971),(695,1135020362305347662),(696,1121528813467697346),(698,123709555024025),(702,1139547610023477393),(718,127004935708817),(721,72846082657524706488975554),(723,15705309280),(750,129207784169611),(753,129206509420683),(761,16174620825),(766,1117024664621293710),(769,129207784546474),(778,16912957563),(789,711654513233231905),(791,15705358563),(843,2040035),(865,130307833077937),(866,927821796849270862),(870,9335115465721481019580),(871,139100771786905),(873,391843406298734618),(886,8892384605152250298575),(944,127007485935751),(953,1008923428546789520),(969,8633778867209890963487),(977,1035941726299537547),(978,128658297176175),(982,1135033563760001135),(993,131956832059503),(1004,1035930175721955355),(1005,8855148803293056737310),(1009,119311374639250),(1010,129205166981262),(1013,102814941585438),(1015,138549069307934),(1016,15704998011),(1017,131957100691567),(1026,1139543212648169641),(1028,1139543212648317130),(1031,13892837523),(1033,132506252411087),(1034,1139513522008596634),(1039,13892837530),(1047,132506252411081),(1048,138553499295945),(1051,1035927981665894568),(1052,80273610948698),(1055,1134987379708313724),(1056,1008886590141939808),(1057,837749804301860922),(1070,118211392823431),(1071,1085491220020134095),(1072,129207784136843),(1077,14429708423),(1088,1035927981263085710),(1091,1080977170870689822),(1092,114363102060679),(1093,10671571083),(1095,102815008759955),(1098,842260551895662682),(1100,129203287818379),(1102,129207784038539),(1104,113810125045910),(1105,16174776504),(1106,5866749241205663326232),(1107,68010194627865137105731722),(1113,123708951339167),(1115,6309335962395011932191),(1116,132505983885488),(1117,131956831969391),(1120,7637848362908569034886),(1122,1080992564033478686),(1124,1035941174596984862),(1125,1053955573106466846),(1127,4612167953620597448730),(1136,138553498763357),(1137,138554573168849),(1138,1080987070167130256),(1139,1103485275215413400),(1142,128655344214185),(1144,126457662529626),(1145,1117025214175879373),(1146,1139543212648317098),(1147,139100771778736),(1149,7600770212331275804806),(1150,118761685803158),(1155,1135011022429954204),(1159,138554371817676),(1161,131957100494959),(1165,113810125037703),(1168,9298275992726473170974),(1172,13892837526),(1180,544983388365709337),(1181,76171476932414166826106910),(1186,752184154858643506),(1191,963870386419859479),(1193,113810125013127),(1203,11409891470),(1207,1053944578527420558),(1210,1040449725315760270),(1213,114363102478495),(1214,9150670557827942711496),(1217,124807120625834),(1222,138548934877277),(1228,13893132447),(1229,1022419930287661190),(1230,2039977),(1231,1482928),(1237,1384601),(1240,1117016417008984216),(1242,129207784562827),(1251,131953878589552),(1252,11409694862),(1260,129203757637771),(1261,623996742093032377856596476104),(1263,134702725243050),(1267,614090803521236687583271567416),(1268,1080990366889271354),(1269,914299450343251994),(1270,114363102093451),(1277,1139544862318485692),(1280,16980050077),(1282,129205234262170),(1291,1035927981263011974),(1302,16174940329),(1303,109412078436487),(1304,1117024664621424808),(1307,130307229155533),(1310,1008909681228447777),(1311,8671005660219488985293),(1313,4612194978517701885969),(1317,15101239504),(1318,102816283861146),(1319,102816283877533),(1321,10671538315),(1324,391843406298734606),(1330,1053956675907190982),(1333,1053956125547028618),(1334,66498742214450520209424524),(1345,128653464657950),(1347,1053929179525505054),(1350,873795096142897298),(1352,873801143523885190),(1356,1135039063265132731),(1358,6862837357200896417807),(1362,562999986703556637),(1366,16711639221),(1369,1135030262003638302),(1376,139100771664026),(1380,1139543211977072834),(1381,4464621029226963197977),(1384,1139543212648308937),(1385,129205167005838),(1392,8486479672687237652682),(1397,1058460275534192779),(1415,4243233078744281964594),(1421,138553566240924),(1423,1135009371282956318),(1430,1753174),(1439,118208171581587),(1443,128655075270710),(1444,129758144356491),(1451,129205167079578),(1454,124807925784691),(1456,1117015863091470423),(1459,1062978719844016334),(1463,102816485294234),(1465,1080987069696835665),(1467,129758144512187),(1471,132502292406414),(1475,1058470171071824010),(1480,11342651537),(1483,12349513885),(1488,127005405561001),(1489,1117015867252736089),(1490,103366643761299),(1496,309521584070639497802768932919),(1504,873778601589293190),(1505,702611022107893777),(1506,1135009373095329948),(1507,1080981022584717456),(1516,436899197137412125),(1517,1507473),(1519,1085494517078294697),(1521,132506252443793),(1522,1049465171377447046),(1523,87421711663243),(1525,1135039063265132714),(1526,1080990369439408224),(1538,579425459516324627911827079302),(1540,10671562887),(1546,517963990832963606),(1547,98967322083358),(1552,1135039612953886896),(1554,113813212414094),(1557,102816753819818),(1559,12416532649),(1560,4612231007314721300560),(1563,8486335539904827965599),(1566,8264857502583775559738),(1567,1085491219214647472),(1576,86871888846983),(1579,15235186856),(1583,15704932475),(1584,1135030815652741276),(1588,127004197142558),(1589,128104917180558),(1594,1053956125748215946),(1595,123157785567328),(1596,9298280541963685331113),(1597,16711647385),(1598,138548666654744),(1600,1058470171071963274),(1608,8855364996965891448886),(1616,842260551895662620),(1624,10671595659),(1631,1008893188419747873),(1636,7896026148918587023386),(1639,7490224873471770607772),(1640,4243161012903638130713),(1641,1058452577677959344),(1642,138554573152451),(1643,62266542718690826251780128),(1647,463919145969901590),(1648,4464630029828476837910),(1650,47153494062834282639663137),(1651,702645114417979425),(1653,1053944579198402698),(1663,15705071739),(1666,1049465169229775018),(1668,1540241),(1672,1085495068646301872),(1674,183),(1679,87421711753363),(1680,10671571089),(1686,1058470171071963305),(1698,1035930177131929702),(1700,66498447197165125025112208),(1701,1080966173405634672),(1708,1013427026764472460),(1710,16711590045),(1712,927843788423544859),(1713,1117019165250486383),(1714,16913350779),(1715,927828394523099279),(1720,113811265994887),(1723,1116994970424639603),(1725,1761403),(1730,8670987631525918654620),(1734,128656685883470),(1740,85770161840156),(1743,68727060881467),(1745,4612235521361185693788),(1746,995412625906122888),(1751,102265185591326),(1757,138554170097787),(1758,36573806509518714615291935),(1761,139103456174248),(1763,136355146326136),(1764,128658296496230),(1766,1507497),(1767,138551552852091),(1768,16980025497),(1776,102264782938136),(1784,2039931),(1787,12483256440),(1797,113262180917326),(1801,136352059785368),(1806,113810125070475),(1807,529893348768790964247219265566),(1813,837753101829955608),(1814,102264246067216),(1818,4612231017210325721117),(1820,711652313672663073),(1834,544988887400505424),(1837,932332543839125638),(1843,1135035764393869423),(1844,1035951073422860384),(1845,837749804301860987),(1849,74962293200719307437891782),(1851,1035941176476033082)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577934 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1240008ac90c29 0x138c28f40478046 0x147401a824f1b86 0x12400080470c2a) (w 0x10e02180231be2 0xbb417488091b9d 0x8e02480230086 0x1c2c0f381991829)) (q (w 0x90a021c03300a6 0x74021809f03aa 0xcc02980f50002 0xb7c68a80230106) (w 0x6dc3834043803a 0x1da023c7130e16 0x12601180010386 0x128c16d805b1789))) (q (q (w 0x27c47881c70432 0x9f40218049006a 0x3454011801d0002 0x40d081e68087) (w 0x4d431540498046 0x32c5e1404b80e6 0x13e0bb8e390c7a 0xb044d883cd1a91)) (q (w 0xcc065835b172e 0xbec1e682d080b7 0x18ac58d8549050e 0x4b4116821100b6) (w 0x13c0a3818300d6 0x5dc0d081210096 0x3454041805301ea 0x8c02180490066)))) (q (q (q (w 0xb7a021c01d0002 0x18ca021c043003a 0x22dc71c404982fa 0x43415885f3185e) (w 0x12416d899f05b2 0x10c08181770432 0x10e01e80010046 0x12e02180750e0d)) (q (w 0x37842df81930d09 0x8c0d084c70096 0x124c6f8861500e6 0x3662025c0010086) (w 0x12c7168049032a 0x37c430a80730046 0x8e00080430926 0x2400780131cd5))) (q (q (w 0xb72011c0430046 0x3d412540438fe2 0x1c05b404b8696 0x13e01180cc800f) (w 0x13a03ac4591b45 0x13e011801d0fe6 0x11ac29482510521 0x8845f182db05b2)) (q (w 0xf1c03d8d15076e 0xf1c12a831280ef 0x2e41eb8a9c8113 0x358204bc17719ae) (w 0x5dc0bc87d90542 0x122051c03300a6 0x1ac024c219025a 0x25c71c80a30306))))) (q (q (q (q (w 0x1ec1a580770112 0x1fc400e81770116 0x13c0008d150046 0x13c081800080ef) (w 0x6a41be8ae08113 0xcd440984a5035e 0x94204408b874a 0x31841ef8da507ba)) (q (w 0x2cb4251882f0966 0xdec072804b0696 0x1dc1988d15016e 0x8c000804f0116) (w 0x2241328089003a 0x4027808b1a2a 0x12200ec01d0046 0x3d40c1806b0206))) (q (q (w 0x7401980530106 0x468a80230fe2 0x7603b8331009e 0x1ba2011c1470e51) (w 0x1c140118d15000e 0x1ac1c94007803a 0xcc02980f50306 0x8c68a86e9000e)) (q (w 0x2cb2003c01d0e0a 0x1b4c072804b11fa 0x963828023016e 0x64403889c90c6d) (w 0x1ac00780090026 0x12400387208093 0xcc02980f50306 0x1c143748023004a)))) (q (q (q (w 0x668a8001003a 0x1e042821719d5 0x2f6c4cf81d908e5 0x7604282170416) (w 0x342447682510019 0x25ba003cbdb000e 0x207c049880f08fe 0x94c612811e8047)) (q (w 0xac473834f09c6 0xf840178a01058a 0x2f040ac8c0900fa 0x203c0f9818f0476) (w 0x2bc68a881f0126 0x15c01140258242 0x1ad2015c81f00f2 0x1a9431686af1486))) (q (q (w 0x203c0f98e5a8093 0x7423b8e2c8097 0x124c03f8b2d0822 0x92027cdf718ee) (w 0x36bc02789c70036 0x185400084930fe2 0x13e15880648037 0x19616d82d904e6)) (q (w 0x374408e89ab0801 0x1f6c20880c1055a 0x162c00e86b3165a 0x1abc29786ab0afe) (w 0x1c600086a50d4e 0xb6c4cf83b50219 0x1c603880778432 0x105a024c01d0091)))))) (q (q (q (q (q (w 0xb6c16c848b0562 0x402486b50432 0x2cb424386b28093 0x2acc024807f0242) (w 0x1a9c00d809f00e2 0xd94138401b8002 0x56442e8881058a 0x24c407804b031e)) (q (w 0x345413e89b5103e 0x15c46085e28093 0x15e40f847d052a 0x92038cd150092) (w 0x9600d8071003a 0x8b44ba8dd10229 0x2ac02c802b031e 0xc005888b010e))) (q (q (w 0x6c68a80250046 0x11c406b8b968007 0x1f44728c25045a 0x63c0ac8889005e) (w 0x203c00e81f30096 0x2e68a881f0126 0x396c57588e31691 0x2e005880f052a)) (q (w 0x12c10c807d031d 0x2c012cd150126 0x86408b816c80b3 0x2c02c80718126) (w 0x13ba005c0030036 0x387444589ed11c2 0xc00585a70046 0x2e16f80038036)))) (q (q (q (w 0x38ac6e889ab07a5 0x35146a58d771596 0x1f0c114800b1be2 0xc3e181df0006) (w 0x6e24982de8017 0x166249800108b9 0x30dc4838b3f0321 0x86443582db05b2)) (q (w 0xd468a805903e6 0x2ec46b1405984fa 0x39dc3d688f102de 0x2cb413e80350736) (w 0x2e001800b00b2 0xb1468f843d1c25 0xab4340844d1402 0x14c43ad841117b2))) (q (q (w 0x11a202cc3c5014e 0x6345b98159088a 0x12040e8808d091a 0x177426f89d8810f) (w 0xe6c1318059010e 0x4bc5968001020e 0x27a02cc58b0afe 0x1662498059020a)) (q (w 0x1d6a043c58b0015 0x14c4022875d1c6a 0x10d2044c0a7167e 0x15bc1a38411034e) (w 0x1640438b2d02ea 0x2c2bf80030016 0x5fc2bf878c812f 0x16404b81050f1e))))) (q (q (q (q (w 0x111a02cc00b0006 0x6143a640978432 0x19610c80648147 0x1dc24980870226) (w 0x2cfc596408780b2 0x32c43328841050a 0x38d4343809709d6 0x1dc43c7878d0aca)) (q (w 0x15fc04386a70e1a 0x2c000805900ee 0x1264001830e8017 0x30dc16d40598016) (w 0x10ea043cd150432 0x29e10c8087133e 0x2c055c21905f9 0x36bc04f400b80b2))) (q (q (w 0xc000837100b3 0x374419040b78016 0x3040a289e68183 0x3166e8830a8183) (w 0x271c1c5807f03a5 0xc005809f1c16 0x27c63b809f1bee 0x27ec1b58dc2818f)) (q (w 0xd628e803508a2 0x29c2f9826f1459 0x24e42f98664819f 0x1d3c3c68309014e) (w 0x2cb401a80cf0f0a 0x31c057812100fe 0x31e05b800b0006 0x2c063800306c1)))) (q (q (q (w 0x1dcc0b58a6c819f 0x123404680bf00ce 0x28b40ec803b120e 0x267c16c85f30222) (w 0x86404380a705b6 0x39a46b18b2d03e6 0x33c057803500fe 0x345405b80c70242)) (q (w 0xd4a05bc00b0006 0x305a063c0b70006 0x1aac70f85f31ba2 0x468a86a10d66) (w 0x17cc05340cf81c6 0x2bc03f80ce81ab 0x9241c48466819f 0x33c06a807f1746))) (q (q (w 0x33e05780e31a2a 0x2cb404f85350145 0x33c6dd801f00fe 0x15fc3d240a3875a) (w 0x33c6dd80a3013e 0xc05b80c7075a 0x103437740038016 0x4134400b8e02)) (q (w 0xe0018d150147 0xc00089990d3d 0x7c09383e4816f 0x64405b87210a2e) (w 0x3c00982e90e0a 0x2de00182ed0012 0xdba063c3091271 0x1acc35786ab1b5e))))))) (q (q (q (q (q (q (w 0x11ac17a40cf8002 0x1243e140d59402 0x1fc024c0cf0736 0x12c01b881e81af) (w 0x2664039c07301b7 0x39e02480cf1a2a 0x374404f89ab0a3d 0x4c0c88b8681db)) (q (w 0x3c61768009001e 0x382c6f080c71bed 0x3b414d8b2d013e 0x2dc06b80e7018f) (w 0x22ec03987c281af 0x33c68a804901ae 0x482039c043016e 0x14bc06bc6a504ea))) (q (q (w 0x3b600086af0d56 0x128a07bc9990a11 0x18207dc437093a 0x1865e382330a42) (w 0x2d9c5c385cd06c9 0x9f40308d1503e6 0x3b42be83bf01ee 0x3b407b80f10242)) (q (w 0x1843f980d680c3 0x3ac02340d78002 0x3ec59681c90cb2 0x14242c081210afa) (w 0x1843f98df101ae 0x89c5878b2c808f 0x1cd4394838f0e72 0x18409080470e0a)))) (q (q (q (w 0x11e05b80730b26 0x1abc3558d9f0d69 0x3562030c0010d36 0xf8403381230582) (w 0x36c188895300fa 0x7402581f31166 0x2dc03080739a2a 0x11c30a82df008e)) (q (w 0x10e021804719aa 0xde0c680370765 0x2b4419b83ab12f9 0x2ac023c51d0966) (w 0x21a030c043016e 0x3c009869f0322 0x403080138012 0x1b423c40618086))) (q (q (w 0x292c2528a3f0606 0x1b61d281ab1026 0x11740308043016e 0x35e0308001163e) (w 0x128c05f83e7114d 0x241c105846f011a 0xb641d882ff03b2 0x29c0f98c3f05b6)) (q (w 0x40c68a8219010e 0x10c05b80d701d7 0x22c05e406180c2 0x2dc03087f10117) (w 0x10c00080130086 0x15c458d80f880c3 0x3ac00080e3078e 0x22e6f8808b01c6))))) (q (q (q (q (w 0x402180610026 0x13e45964013816e 0x4d40df858b0816 0x115c0008c691a2a) (w 0x463483db0d4a 0x19441428b2c8087 0x6e444380cb04aa 0x1ad449086a502fe)) (q (w 0x1acc357869b0086 0x15a021c00118d2 0x345c340619a2a 0x37442ba8c570876) (w 0xbe4668400d81a6 0x2340288095114a 0xdc1cd82631132 0x162c596800d01aa))) (q (q (w 0x96a006c061015e 0x14a004c009001e 0x74050400f8066 0x1a9c05b80591192) (w 0x29465f401d8002 0x1e00086a7000e 0x8ec5cb82710279 0x143416080331a2a)) (q (w 0x834116838701b6 0x246c016807d005e 0x203c010804b031e 0x7405b8d150126) (w 0x337c07e8b608043 0x31401440519782 0xb140ac40298f0a 0x14e690825f1a12)))) (q (q (q (w 0x63c07280c900a1 0x3c244806b031a 0x2dc0298b730052 0x7cc060803d003a) (w 0xa6010801d1a2a 0x5640ec82c108e5 0x12340408d0917b6 0x34540f98d2104be)) (q (w 0x1f0c014843e80a3 0x9401a40218042 0x2dc0198d1504e2 0x20fa014c021003a) (w 0x238468f88391862 0x9401040359caa 0x14400e4025803a 0x2fc4188a6c80a3))) (q (q (w 0x19c04683b90ee6 0x764088803b08ce 0x267c48380091356 0x21c05382db05b2) (w 0x14468a821903e6 0x940148021003a 0x36c6ae84728013 0x5c68a8093133a)) (q (w 0x26004801d02de 0x5e6738c0919c9 0x345401587a50199 0x3422004c009003a) (w 0x27c0508217009e 0x1a6c35380dd04e6 0x2405780b70002 0x12344cf84ce803b)))))) (q (q (q (q (q (w 0x210a010c59d042e 0x57c6048d1f1962 0x412012c70d099a 0x28468a807700ae) (w 0xa605b80090042 0x302408484eb0901 0x1a1c3328cb11a3e 0x15943b88e35050a)) (q (w 0x2843c680290f1e 0x94057800f013e 0x2dc00e80090042 0x86010803e803b) (w 0x124c004857f0039 0x232a00ec009015e 0x27c00088c5000e 0x8400e80b5016e))) (q (q (w 0x2dc00e80b50b4e 0x2e8c1b940078012 0x20c37480028013 0xda001c0071a2a) (w 0x10c073400797ce 0x1a7c00185091592 0x7600082f30002 0xf4564819f01cd)) (q (w 0x10fc00e800301ee 0x11c067401d819a 0x10c00140218006 0xcc00e80c6804b) (w 0x4e0cf843f0026 0x9200ec57f0115 0x1abc29786ab0afe 0x2b2012c0130002)))) (q (q (q (w 0x4c4f480b100c2 0x340244029804a 0x1a006c0250006 0x24c011846d026a) (w 0x4c00689131166 0x1fca003c003004a 0x3600187c300e6 0x34057857f000d)) (q (w 0x2762003c013004a 0x21ac2408a53128a 0x8e13182270112 0x98c011845f021d) (w 0x3468a8061042a 0x89c0038013004a 0x39404d40078052 0x24c40f818f12de))) (q (q (w 0xa411380071226 0x32003c013004a 0x15fc0034023815e 0x4c012800d0046) (w 0x4c2f08064800f 0x36000869b000e 0x4465821900c5 0x8e00380130006)) (q (w 0x31a41b8802100d9 0xc0008023001a 0x3aa000c0070026 0x40038003008e) (w 0xb6c03d8906801b 0x86001821905b2 0xa442c5831b17bd 0x267c61f83b10042))))) (q (q (q (q (w 0x345410c809705b6 0x3403b80710006 0x1c0558001000e 0x60018007003a) (w 0x40fb803d0e71 0x345405180030026 0x292c47984788003 0x1aba001c3a5094a)) (q (w 0x1ce2003c6ab0a5e 0x5c4380400d83ee 0x7660281fa8027 0x2010c2930001) (w 0x65c3f5402383da 0x2012c0010252 0x76c000402983de 0xde15a80008057))) (q (q (w 0x201dc2bb0001 0x8c4000403f83e2 0x11e0aa80008087 0x2024c2a50001) (w 0x534000404f82a2 0x14e0a9800080a3 0x202bc2b70001 0xaa40004059829e)) (q (w 0x18e155800080c3 0x2032c2bf0001 0xae40004067855e 0x1c614f800080db) (w 0x2039c2a30001 0x1b3c0004077911e 0x1f644a800080f7 0x2043c9df0001)))) (q (q (q (w 0x3640004089949e 0x2565d280008117 0x204bc2ef0001 0x23dc000409b9582) (w 0x28e1f680008143 0x2010c0211879 0x320400040a587f6 0x2ae3f28000814f)) (q (w 0x2056cc2b0001 0xff400040b1999e 0x2fe0ee8000816f 0x2060c9830001) (w 0x266c00040c59942 0x3262418000818f 0x2066c23f0001 0x281400040cf9b0a))) (q (q (w 0x3565ab800081a7 0x206bc2bd0001 0x293400040d98312 0x37613c800081b7) (w 0x2073cb770001 0xa0c00040eb99a6 0x3c6569800081db 0x207bc4970001)) (q (w 0x2cc00040f99a5a 0x3ee25c80008167 0x207ec4d50001 0x135c0004101830e) (w 0x4163d180008207 0x2083ca990001 0xe44000406f80de 0x42e55680008213)))))))) (q (q (q (q (q (q (q (w 0x2086cb6f0001 0x27400040418082 0x4465488000813b 0x204cc0990001) (w 0x1a40004113847a 0x37e06f800080d3 0x208ac2250001 0x2054000411782d2)) (q (w 0x4664b384728003 0x81208dc15d0049 0x26a08ec1190896 0x35c208fc22b007e) (w 0x10ea091c09104ba 0xb72093c2870516 0x9f408f812d820e 0x2d416e411f8926))) (q (q (w 0x133a098c03f025f 0x19c0d981730396 0x4c4045c08b021a 0xb7c099c11f020a) (w 0x37246de8026826b 0x2a0c6e38d8d1af6 0x4cc08f8135168e 0x4943c34027807e)) (q (w 0x4cc01f80270e9e 0x324400540278136 0x9ac5c88b728017 0x3644c680c906f2) (w 0x4c40868133004e 0x4a405d81e28193 0x32408680d90177 0xfc0b340c98262)))) (q (q (q (w 0x1f0c06480fe81b3 0x27a013c0270266 0x1fcc02480c998be 0x8aa08fc03f01ff) (w 0x47c0134125807e 0x1b405180cc823f 0xb74036c27d020e 0x30c05f40a3823e)) (q (w 0x315c035821101d6 0x3f4011811917d6 0x28c08f8027026e 0x5cc048825c8147) (w 0x3ae03080950086 0x1fba051c0a305b9 0x8c05a806f0896 0x28e01380a3026e))) (q (q (w 0x124c13e80230259 0x2140638cbe8253 0x8c083806f0122 0x3f402b80ba818f) (w 0x28c09480c701d6 0x28e0138105023e 0x6a05dc861014d 0x28c16f401b8146)) (q (w 0x47e225806e818f 0x1fbc005807f1991 0x9c09b80c70046 0x3322005c01b0146) (w 0x27c5a38a831af6 0x31f44d58c568037 0xfc05d819b01fa 0xb7c24980b50fde))))) (q (q (q (q (w 0x9c051800b0046 0x2fb401180a88017 0x1a92005c00b0ee2 0x25c053402784ea) (w 0xa400540978176 0x124c13e812c8147 0x2e00581210146 0x484014827d020d)) (q (w 0x46402a88048147 0x147407680d718ae 0x153a053c03f11ea 0xc410c806f00aa) (w 0x2a609b811e8063 0x25a063c0dd0015 0x64334409784fa 0x1eac36887910eee))) (q (q (w 0x1ec13f86f70d56 0x2d400f80a104e6 0x31c10c85a701c6 0x341461040198016) (w 0x27c0f48e66803f 0x31c00c8d650016 0x122c05b88a28017 0x2a00cc21918f2)) (q (w 0x1640dd400b9a2a 0x44c138407b809e 0x28bc00e40a18016 0x44c049810514d6) (w 0x40c0468116816f 0x42449440c783e6 0xfc0058093142e 0x1840158c5681af)))) (q (q (q (w 0x234078806f1b86 0x14c06b80bb036a 0x2c01f81f3018e 0xd5c1a640d78142) (w 0x31d4089897b063e 0x1b0c36640ed8126 0x740918c7501da 0x25ea076c1130126)) (q (w 0xe2429381c113d6 0x238408983bd049a 0x3b40288137021e 0x7401788a100e6) (w 0x1e453581130126 0x169c00580d7020a 0x2d406b80bd01ae 0xd4673407981ae))) (q (q (w 0x10c06f808916e6 0x6344458041011a 0x43c063881f1a42 0x1e401180a10226) (w 0x42402540358016 0x42408a4041816e 0x1f446786c48087 0x14c0238137018a)) (q (w 0xb45bf80088097 0x44c165804b1812 0x63c02888e1026e 0x10c0268d650102) (w 0x5c040818f0082 0xd4028804700a6 0x2600580790046 0x5e0498041031d)))))) (q (q (q (q (q (w 0x3024010888b1081 0xc2449c866500ee 0x1e143c680170e9e 0x43c03c80830012) (w 0x260fa800b0226 0x45c535802f0039 0x44c04981051142 0x8404b80c68043)) (q (w 0xb63d284228043 0x482005c0170015 0x2f40058009012e 0x160c0048df10016) (w 0x110413840098012 0x3442005c5cd0942 0x41c292802f9a0a 0x39c08680550016))) (q (q (w 0x45c06a80d30a2e 0x2e13e803f012e 0x91201ac0090456 0x10842d18a65061a) (w 0x9c401a8041874a 0x124c05e80090016 0x8ba021c0090016 0x28da023c10f129e)) (q (w 0x15345f2890f0dda 0x24410181ff014a 0xd41d282811ce6 0x10e02180090016) (w 0x12e6108c6b06c5 0x2c24980430179 0x86400f40438012 0xd4026c09b003f)))) (q (q (q (w 0x2e004800b0086 0x4aa01ac4f31a21 0x30c52c84bf0276 0x75a021c10f0172) (w 0x10c35586a1150e 0xd8c025803500d6 0x2f201ac10f0012 0x359401a81ff0502)) (q (w 0xfc098807f0046 0x22a021c00b0012 0xf3c12080f9113a 0x10c08b8067021a) (w 0x414045404b8016 0x12e025812e80a3 0x341407c80231841 0x12c29288370482))) (q (q (w 0x10c086806700a2 0x12640b0400b8016 0x7fc45c89da8087 0x1bb4140830d10be) (w 0xe9413880411ce6 0x12e01f8009024a 0x2f2029c4990281 0x12e01f84990096)) (q (w 0x1b41d284c304e1 0x15613e80090c06 0x7c004804104e1 0x7e02580550456) (w 0x124c00f80970179 0x2c01180a8803f 0x3f4108842a8083 0x10400380e88097))))) (q (q (q (q (w 0xec00140078046 0xbc08e802b00c2 0x2401f8007014e 0xe00f800b026e) (w 0x2a003cc510039 0x2200ec00301fe 0x7fc01a403b9592 0x7403f803b0502)) (q (w 0x76001801f0012 0x2c09b87f30035 0x1f8c42f40358006 0x21c219831501a2) (w 0xbc03f811d0056 0xc317801d006a 0x7c00581370012 0x8446b38a8c8007))) (q (q (w 0x3f40608c5717b6 0x2ec011803f00de 0x76001801f0016 0xc00e87a50035) (w 0x25a001c00b026e 0x315a005c03f00aa 0xfc07e80c11b9a 0x2c01180dd020e)) (q (w 0x10ec4d5862a8017 0x3ec04c81a10037 0x7c004800300a2 0x7fc02d8006803b) (w 0xcc03982d9098a 0x18aa003c0090342 0x3ac02b804b0202 0x7400481a1000e)))) (q (q (q (w 0x2c0018105003e 0x1e3d280388007 0xc2001c00b0006 0x28c28b80e70136) (w 0x7613e8003007e 0xc085899d0875 0x7c02682dc803f 0xc090801d0932)) (q (w 0x14c0478042803b 0x1cc0148c7b0032 0x4dc0018009007e 0x38c00c401f803a) (w 0x2ec10c802e8033 0x8ac014c0090146 0xc00e827d003e 0x9f400f80290032))) (q (q (w 0xc090801d0006 0x7604b821c8033 0x18ac1f484f70a7d 0x68416983a1133a) (w 0x128c2538439074a 0x7400480030032 0xd6402f83f6803b 0x102c21b8301129e)) (q (w 0x3c0048003003a 0xc09080190066 0x1a004c0170007 0xa003c0090016) (w 0x5c05d400b8042 0x1c00186970016 0xc004802c8007 0x82a001cd15000e))))))) (q (q (q (q (q (w 0x29640e6821100d6 0xdc05f80130876 0x35406440078046 0x43c00380628013) (w 0x28f2003c0d50b16 0x46c02280570a06 0x1c06a80230b4e 0x11240ad40078006)) (q (w 0x32c33540018002 0x58c5528ce1008a 0x154c29683c50002 0x2410388c50806) (w 0x354001858b021e 0x6a000c007000a 0x68403180db006e 0x1392000c0070002))) (q (q (w 0xc6404883850bfa 0x4088800583a2 0x2bc06a8003046a 0x244c06440018006) (w 0x603380d50002 0x600080710ab1 0x1404086801101ed 0x2bc00080078006)) (q (w 0x1c01f80df0006 0x9a000c003015e 0x1b4c10d4007918a 0xc2c5810f000e) (w 0xfc004c001026e 0xb5c093862a8017 0x9401f85a70342 0x44402c8023008a)))) (q (q (q (w 0x8d40398003000a 0x49c5ed4005807e 0x66c13a86630c7a 0x136c0234013833a) (w 0x7f410881271462 0x4c06c82d905ae 0xfc4898033046a 0x3c002802305aa)) (q (w 0x1cc09b80030016 0xfc000804918be 0x1401f80de800b 0x332002c003015e) (w 0x13c0dd848500ca 0x2d741c3400b80b2 0x25405980b102e6 0x42009c0cf00c2))) (q (q (w 0x178c0ab8501006e 0x4c0118beb09ba 0x4600187610016 0x3c2009c0050002) (w 0x5e5d0821311f6 0x6605984df0155 0x2ec00dc03718ad 0x40028013002e)) (q (w 0xc00580190006 0x400980bb000a 0x88c061893a8017 0x43c011805700c2) (w 0x3144106806b0b16 0x4dc001800b03a2 0x2600480050002 0x2600480df01ba))))) (q (q (q (q (w 0x2e03d80570199 0x1e4c32380750c99 0x6540d0863d067a 0x11401280070b4e) (w 0x27400884990016 0x1400187610046 0xb5a003c0010012 0x140408380c10036)) (q (w 0x4600280030046 0x2a341f080ad172d 0x2722005c0590016 0x9d40c1863d00d6) (w 0x4dc16a80f5032a 0x11424c8083001e 0x244c01180050016 0x40088009000e))) (q (q (w 0x406e80de8003 0xc2c68003015e 0x2ba000c0030afe 0x6000800300d2) (w 0xba4000400385ce 0x1e35f8000800b 0x1ce2004c72f0001 0xf4000400b80ba)) (q (w 0x1ca4390800b001f 0x40078cfe8017 0x2e00580008023 0x2a009c0011332) (w 0x5e0028003070e 0x14005800306fd 0x4c34f80008007 0x3c39c8000800b)))) (q (q (w 0x6e03580168033 0x2e00b80850015 0x23f2001c3890005 0x92405c840b01ca) (w 0x1400080150e5a 0x2c00980030036 0x3bc1f880e0802f 0x2e4207872901e6)) (q (w 0x54396824904d6 0x1400380170e4a 0x6c00080090032 0xe00580130006) (w 0xc007800d0001 0x11013e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h80 h86 h87 h95 h96 h109 h123 h128 h184
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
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
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577934 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u87 Z1161 87),(R u123 Z2206 123),Z3327⟩,⟨(R u87 Z334 87),(R u96 Z1426 96),(R u63 Z2392 63),Z3949⟩,⟨Z545,(R u98 Z1742 98),(R Z2722 u181 181),Z4049⟩,⟨(R Z749 u143 143),(R Z2006 u111 111),(R u127 (R u123 Z3050 123) 127),(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1228 96),Z2252,Z3818⟩,⟨Z385,Z1479,(R (R Z2482 u111 111) u128 128),Z3969⟩,⟨Z593,(R u34 Z1801 34),Z2787,Z4080⟩,⟨Z790,Z2042,(R u123 Z3105 123),Z4150⟩⟩,⟨⟨(R Z193 u66 66),Z1286,Z2283,Z3911⟩,⟨(R u1 Z424 1),(R u96 Z1538 96),(R u98 (R u82 Z2577 82) 98),Z3991⟩,⟨Z631,Z1867,Z2897,Z4098⟩,⟨(R u82 Z914 82),Z2065,Z3177,Z4167⟩⟩,⟨⟨Z262,(R (R Z1363 u59 59) u155 155),Z2345,Z3929⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1666 1) 34),Z2636,Z4014⟩,⟨Z703,(R u98 Z1948 98),(R Z2963 u125 125),Z4115⟩,⟨(R u82 Z1008 82),(R u98 Z2152 98),(R u63 Z3238 63),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2218 u111 111),Z3521⟩,⟨Z341,(R u96 Z1433 96),(R u63 Z2399 63),Z3954⟩,⟨Z551,Z1763,Z2733,Z4054⟩,⟨(R (R Z772 u80 80) u111 111),Z2011,(R u127 (R u123 Z3057 123) 127),Z4137⟩⟩,⟨⟨(R u65 Z126 65),Z1260,Z2256,Z3895⟩,⟨Z395,(R (R Z1495 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3974⟩,⟨Z611,(R u98 Z1827 98),(R Z2804 u86 86),(R Z4084 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2047,Z3113,Z4155⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1316 82),(R Z2300 u173 173),Z3915⟩,⟨(R u65 Z443 65),(R Z1551 u86 86),Z2594,(R Z3997 u109 109)⟩,⟨Z645,Z1894,(R (R Z2906 u119 119) u128 128),Z4102⟩,⟨(R u87 Z948 87),Z2086,(R Z3201 u190 190),(R u87 Z948 87)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1370,Z2370,Z3934⟩,⟨Z519,(R u98 (R u65 Z1692 65) 98),Z2652,Z4037⟩,⟨Z716,Z1959,Z2990,Z4120⟩,⟨(R u82 Z1012 82),(R u98 Z2160 98),(R u63 Z3245 63),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u87 Z1213 87) 96),Z2229,Z3632⟩,⟨(R u87 Z345 87),Z1444,Z2448,Z3958⟩,⟨Z559,Z1779,(R (R Z2748 u119 119) u125 125),Z4058⟩,⟨(R (R Z776 u95 95) u111 111),Z2025,(R u123 Z3068 123),Z4141⟩⟩,⟨⟨(R u65 Z130 65),Z1268,Z2262,Z3901⟩,⟨(R Z403 u80 80),Z1500,Z2513,Z3978⟩,⟨Z615,(R u98 Z1837 98),(R u63 Z2814 63),Z4090⟩,⟨(R u82 (R u65 Z862 65) 82),Z2054,(R u63 Z3127 63),Z4159⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),Z2331,Z3919⟩,⟨(R u65 Z450 65),(R u96 Z1643 96),(R (R Z2619 u59 59) u179 179),Z4005⟩,⟨Z652,(R u34 Z1916 34),(R Z2911 u128 128),Z4107⟩,⟨(R u87 Z962 87),(R Z2115 u109 109),(R (R Z3225 u125 125) u128 128),(R u87 Z962 87)⟩⟩,⟨⟨Z309,(R Z1388 u95 95),(R Z2376 u109 109),Z3938⟩,⟨Z529,(R u98 Z1730 98),Z2691,Z4041⟩,⟨(R Z720 u80 80),(R Z1982 u167 167),Z3003,(R Z4124 u109 109)⟩,⟨(R u87 Z1064 87),Z2174,(R u63 Z3266 63),(R u87 Z1064 87)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 (R u87 Z1217 87) 96),Z2240,Z3706⟩,⟨(R Z377 u136 136),(R Z1470 u157 157),(R Z2459 u176 176),Z3964⟩,⟨Z564,Z1791,Z2753,Z4062⟩,⟨Z782,Z2031,(R (R Z3093 u59 59) u188 188),Z4145⟩⟩,⟨⟨Z175,Z1280,Z2270,Z3906⟩,⟨(R u1 Z411 1),(R u96 Z1530 96),Z2539,Z3984⟩,⟨Z621,(R u98 Z1841 98),(R Z2829 u23 23),Z4094⟩,⟨(R u82 Z901 82),Z2059,(R u63 Z3137 63),Z4163⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2339,Z3924⟩,⟨Z492,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u123 Z2629 123),Z4009⟩,⟨(R Z669 u109 109),(R u98 Z1938 98),(R (R Z2935 u59 59) u185 185),Z4111⟩,⟨(R u82 Z998 82),(R u34 Z2125 34),(R u63 Z3232 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u87 Z329 87),Z1414,(R Z2380 u109 109),Z3942⟩,⟨Z541,(R u98 Z1736 98),Z2697,Z4045⟩,⟨Z726,Z1988,Z3016,(R Z4128 u109 109)⟩,⟨(R u18 Z1082 18),(R (R Z2196 u59 59) u171 171),(R u63 Z3272 63),(R u18 Z1082 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u87 Z1167 87),Z2211,Z3488⟩,⟨Z335,(R u96 Z1427 96),(R u63 Z2394 63),Z3950⟩,⟨Z546,(R u98 (R Z1745 u66 66) 98),(R Z2724 u181 181),Z4051⟩,⟨(R Z750 u143 143),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3051 123) 127),Z4134⟩⟩,⟨⟨(R u65 Z117 65),Z1235,Z2253,Z3848⟩,⟨Z386,Z1481,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3970⟩,⟨Z594,(R u34 Z1810 34),Z2793,Z4081⟩,⟨Z792,Z2043,(R u123 Z3106 123),Z4152⟩⟩,⟨⟨Z194,Z1288,Z2294,Z3912⟩,⟨(R u65 Z434 65),(R u96 Z1539 96),(R u98 (R u82 Z2583 82) 98),Z3992⟩,⟨Z632,Z1872,Z2898,Z4099⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2070,(R Z3198 u190 190),(R (R u82 (R Z916 u66 66) 82) u86 86)⟩⟩,⟨⟨Z275,(R (R Z1364 u59 59) u155 155),Z2367,(R Z3930 u109 109)⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1668 1) 34),(R u123 Z2640 123),Z4016⟩,⟨Z704,(R u98 Z1949 98),Z2965,Z4117⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),(R u63 Z3239 63),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R u87 Z1180 87) u95 95) u119 119),Z2223,Z3525⟩,⟨(R u87 Z342 87),(R u96 Z1437 96),(R u63 Z2401 63),Z3955⟩,⟨Z555,Z1764,Z2736,(R Z4055 u109 109)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2019,(R u127 (R u123 Z3061 123) 127),Z4138⟩⟩,⟨⟨(R u65 Z127 65),Z1262,Z2257,Z3896⟩,⟨Z398,(R (R Z1496 u95 95) u125 125),Z2488,Z3975⟩,⟨(R Z612 u80 80),(R u98 Z1828 98),(R Z2805 u86 86),Z4085⟩,⟨(R u18 (R u1 Z838 1) 18),Z2051,(R Z3123 u128 128),Z4156⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1319 82),(R Z2302 u173 173),Z3916⟩,⟨(R u65 Z446 65),(R u63 Z1566 63),Z2613,(R Z3998 u109 109)⟩,⟨Z646,(R Z1900 u109 109),(R (R Z2907 u119 119) u128 128),Z4103⟩,⟨(R u87 Z949 87),Z2089,Z3222,(R u87 Z949 87)⟩⟩,⟨⟨Z300,(R u123 Z1376 123),Z2371,Z3935⟩,⟨Z522,(R u98 (R u65 Z1694 65) 98),Z2678,Z4038⟩,⟨Z717,Z1962,Z2992,Z4121⟩,⟨Z1023,(R u98 Z2161 98),(R u63 Z3246 63),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u87 Z1214 87),Z2230,Z3639⟩,⟨(R u87 Z346 87),Z1447,(R Z2456 u176 176),Z3959⟩,⟨Z561,Z1781,(R Z2749 u119 119),Z4059⟩,⟨Z778,Z2026,Z3071,Z4142⟩⟩,⟨⟨Z139,Z1271,Z2266,Z3902⟩,⟨(R Z404 u80 80),Z1510,Z2525,Z3979⟩,⟨(R Z616 u80 80),(R u98 Z1838 98),(R u63 Z2817 63),Z4091⟩,⟨(R u82 (R u65 Z864 65) 82),Z2055,(R u63 Z3128 63),Z4160⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),Z2332,Z3920⟩,⟨Z455,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2620 u59 59) u179 179),Z4006⟩,⟨Z656,(R u98 Z1932 98),Z2912,Z4108⟩,⟨Z967,(R Z2116 u109 109),(R (R Z3226 u125 125) u128 128),Z967⟩⟩,⟨⟨Z315,Z1394,(R Z2377 u109 109),Z3939⟩,⟨Z530,(R u98 Z1731 98),Z2692,Z4042⟩,⟨(R Z721 u80 80),(R Z1983 u167 167),Z3004,(R Z4125 u109 109)⟩,⟨(R u87 Z1065 87),(R (R Z2191 u59 59) u171 171),(R u63 Z3267 63),(R u87 Z1065 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u87 Z1218 87),Z2242,Z3756⟩,⟨(R Z378 u136 136),(R Z1471 u157 157),(R Z2460 u176 176),Z3965⟩,⟨Z565,Z1794,Z2755,Z4063⟩,⟨Z784,Z2039,(R (R Z3094 u59 59) u188 188),Z4146⟩⟩,⟨⟨Z184,Z1282,Z2271,Z3907⟩,⟨(R u1 Z415 1),Z1532,(R u34 (R u18 Z2551 18) 34),Z3985⟩,⟨Z622,Z1852,Z2859,Z4095⟩,⟨(R u82 Z903 82),Z2060,(R u63 Z3138 63),Z4164⟩⟩,⟨⟨(R u65 Z239 65),Z1341,Z2341,Z3926⟩,⟨Z497,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2630,Z4010⟩,⟨(R Z670 u109 109),(R u98 Z1942 98),(R (R Z2938 u59 59) u185 185),Z4112⟩,⟨(R u82 Z999 82),(R u34 Z2135 34),(R u63 Z3234 63),(R u82 Z999 82)⟩⟩,⟨⟨Z331,(R u96 Z1421 96),(R u63 Z2385 63),Z3944⟩,⟨Z542,(R u98 Z1737 98),Z2699,Z4046⟩,⟨(R Z745 u143 143),Z1991,Z3017,(R Z4129 u109 109)⟩,⟨(R u18 Z1083 18),(R u123 Z2199 123),Z3317,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u87 Z1176 87) u95 95),(R u123 Z2212 123),Z3491⟩,⟨(R u87 Z336 87),Z1428,(R u63 Z2396 63),(R Z3951 u109 109)⟩,⟨Z547,Z1746,(R Z2726 u181 181),Z4052⟩,⟨Z761,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z4135⟩⟩,⟨⟨(R u65 Z118 65),Z1236,Z2254,Z3854⟩,⟨Z391,Z1490,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3971 u109 109)⟩,⟨Z599,(R u34 Z1812 34),(R Z2801 u86 86),Z4082⟩,⟨Z795,Z2045,(R u123 Z3107 123),Z4153⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1303 18),(R Z2297 u173 173),Z3913⟩,⟨(R u65 Z437 65),(R u96 Z1542 96),(R u98 (R u82 Z2586 82) 98),Z3994⟩,⟨Z633,Z1875,Z2901,Z4100⟩,⟨Z917,Z2076,(R Z3199 u190 190),Z917⟩⟩,⟨⟨Z288,(R (R Z1366 u59 59) u155 155),Z2368,Z3931⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119),Z4034⟩,⟨Z705,(R u98 Z1950 98),Z2966,Z4118⟩,⟨(R u82 Z1010 82),(R u98 Z2157 98),(R u63 Z3240 63),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2224,Z3560⟩,⟨(R u87 Z343 87),(R u96 Z1438 96),(R u63 Z2402 63),Z3956⟩,⟨Z556,Z1777,Z2745,Z4056⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2020,(R u127 (R u123 Z3062 123) 127),Z4139⟩⟩,⟨⟨(R u65 Z128 65),Z1264,Z2258,Z3897⟩,⟨(R Z400 u80 80),(R (R Z1497 u95 95) u125 125),Z2499,Z3976⟩,⟨(R Z613 u80 80),(R u98 Z1829 98),(R u63 Z2808 63),Z4086⟩,⟨(R u18 (R u1 Z840 1) 18),Z2052,(R u63 Z3125 63),Z4157⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),Z2329,Z3917⟩,⟨(R u65 Z447 65),(R u63 Z1569 63),(R (R Z2615 u59 59) u179 179),Z4000⟩,⟨Z647,(R Z1903 u109 109),(R (R Z2909 u119 119) u128 128),(R Z4104 u109 109)⟩,⟨(R u87 Z950 87),Z2094,Z3223,(R u87 Z950 87)⟩⟩,⟨⟨Z302,(R u123 Z1377 123),Z2374,Z3936⟩,⟨Z524,(R u98 (R u65 Z1695 65) 98),Z2679,Z4039⟩,⟨(R Z718 u80 80),Z1971,Z2997,Z4122⟩,⟨(R Z1046 u23 23),(R u98 Z2163 98),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R Z1046 u23 23)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u87 Z1215 87),Z2233,Z3641⟩,⟨Z348,Z1453,(R Z2457 u176 176),Z3960⟩,⟨Z562,Z1789,(R (R Z2750 u119 119) u125 125),Z4060⟩,⟨Z779,Z2028,Z3085,Z4143⟩⟩,⟨⟨Z146,Z1273,Z2267,Z3904⟩,⟨(R Z405 u80 80),(R u96 Z1527 96),Z2537,Z3980⟩,⟨(R Z617 u80 80),(R u98 Z1839 98),(R u63 Z2820 63),Z4092⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,(R u63 Z3135 63),Z4161⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),Z2333,Z3921⟩,⟨Z486,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2623,Z4007⟩,⟨Z658,(R u98 Z1936 98),(R (R Z2933 u59 59) u185 185),Z4109⟩,⟨(R u18 Z972 18),Z2117,(R (R Z3227 u125 125) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨Z318,Z1403,(R Z2378 u109 109),Z3940⟩,⟨Z531,(R u98 Z1732 98),Z2695,Z4043⟩,⟨(R Z723 u80 80),(R Z1984 u167 167),Z3013,(R Z4126 u109 109)⟩,⟨Z1069,(R (R Z2193 u59 59) u171 171),(R u63 Z3269 63),Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1225 96),Z2243,Z3773⟩,⟨Z382,(R Z1473 u157 157),(R Z2461 u176 176),Z3967⟩,⟨(R Z588 u140 140),Z1795,Z2781,Z4064⟩,⟨Z786,Z2040,(R (R Z3096 u59 59) u188 188),Z4147⟩⟩,⟨⟨Z187,Z1283,Z2273,(R Z3908 u109 109)⟩,⟨(R u1 Z421 1),Z1533,(R u34 (R u18 Z2557 18) 34),Z3986⟩,⟨Z628,Z1854,Z2862,Z4096⟩,⟨(R u82 Z907 82),Z2063,(R u63 Z3139 63),Z4165⟩⟩,⟨⟨Z249,Z1343,Z2342,Z3927⟩,⟨Z498,Z1659,(R u123 Z2634 123),Z4011⟩,⟨Z671,(R u98 Z1943 98),(R u123 Z2940 123),Z4113⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),(R u63 Z3235 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u87 Z332 87),Z1423,(R u63 Z2388 63),Z3945⟩,⟨Z543,(R u98 Z1739 98),Z2700,Z4047⟩,⟨(R Z747 u143 143),Z1997,(R u127 (R u123 Z3045 123) 127),(R Z4130 u109 109)⟩,⟨(R u87 Z1156 87),Z2200,Z3318,(R u87 Z1156 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u87 Z1177 87) u95 95) u119 119),(R u123 Z2216 123),Z3505⟩,⟨(R u87 Z340 87),(R u96 Z1432 96),(R u63 Z2398 63),Z3952⟩,⟨Z550,Z1751,Z2732,Z4053⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4136⟩⟩,⟨⟨(R u65 Z125 65),Z1248,Z2255,Z3866⟩,⟨Z392,(R Z1494 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3972⟩,⟨Z607,(R u98 Z1826 98),(R Z2802 u86 86),(R Z4083 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2046,Z3111,Z4154⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1305 18),(R Z2299 u173 173),Z3914⟩,⟨(R u65 Z440 65),Z1545,(R u98 (R u82 Z2587 82) 98),Z3996⟩,⟨Z634,Z1881,Z2904,Z4101⟩,⟨(R Z940 u23 23),Z2077,(R Z3200 u190 190),(R Z940 u23 23)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1367 u59 59) u155 155),Z2369,Z3933⟩,⟨Z518,(R u98 (R u65 Z1689 65) 98),Z2647,Z4036⟩,⟨Z714,Z1958,Z2971,Z4119⟩,⟨(R u82 Z1011 82),(R u98 Z2158 98),(R u63 Z3244 63),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1182,Z2228,Z3613⟩,⟨Z344,(R u96 Z1439 96),Z2435,Z3957⟩,⟨Z557,Z1778,(R (R Z2747 u119 119) u125 125),Z4057⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2021,(R u127 (R u123 Z3063 123) 127),Z4140⟩⟩,⟨⟨(R u65 Z129 65),Z1267,Z2261,Z3899⟩,⟨(R Z401 u80 80),(R (R Z1499 u95 95) u125 125),Z2511,Z3977⟩,⟨(R Z614 u80 80),(R u98 Z1836 98),(R u63 Z2811 63),Z4089⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,(R u63 Z3126 63),Z4158⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),Z2330,Z3918⟩,⟨(R u65 Z449 65),(R u63 Z1572 63),(R (R Z2616 u59 59) u179 179),Z4004⟩,⟨Z650,(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),Z4105⟩,⟨(R u87 Z961 87),(R Z2112 u109 109),(R (R Z3224 u125 125) u128 128),(R u87 Z961 87)⟩⟩,⟨⟨Z307,(R u123 Z1387 123),Z2375,Z3937⟩,⟨Z525,(R u34 (R Z1729 u2 2) 34),Z2680,(R Z4040 u109 109)⟩,⟨(R Z719 u80 80),(R Z1979 u167 167),Z2998,Z4123⟩,⟨(R u87 Z1063 87),Z2170,(R u63 Z3265 63),(R u87 Z1063 87)⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u87 Z1216 87) 96),Z2239,Z3670⟩,⟨Z353,(R Z1469 u157 157),(R Z2458 u176 176),Z3962⟩,⟨Z563,Z1790,(R (R Z2752 u119 119) u125 125),Z4061⟩,⟨Z781,Z2029,(R (R Z3092 u59 59) u188 188),Z4144⟩⟩,⟨⟨Z158,Z1274,Z2268,Z3905⟩,⟨Z406,(R u96 Z1529 96),Z2538,Z3983⟩,⟨Z618,(R u98 Z1840 98),(R u63 Z2823 63),Z4093⟩,⟨(R u18 (R Z900 u2 2) 18),Z2057,(R u63 Z3136 63),Z4162⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2336,Z3923⟩,⟨Z491,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u123 Z2628 123),Z4008⟩,⟨(R Z666 u109 109),(R u98 Z1937 98),(R (R Z2934 u59 59) u185 185),Z4110⟩,⟨(R u82 Z997 82),(R u34 Z2119 34),(R Z3229 u128 128),(R u82 Z997 82)⟩⟩,⟨⟨Z328,Z1404,(R Z2379 u109 109),Z3941⟩,⟨Z539,(R u98 Z1735 98),Z2696,Z4044⟩,⟨Z724,Z1985,Z3015,(R Z4127 u109 109)⟩,⟨(R Z1074 u86 86),(R (R Z2195 u59 59) u171 171),(R u63 Z3270 63),(R Z1074 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1226 96),Z2250,Z3774⟩,⟨Z383,Z1478,Z2472,Z3968⟩,⟨(R Z590 u140 140),Z1796,Z2782,Z4079⟩,⟨Z788,Z2041,(R u123 Z3101 123),Z4148⟩⟩,⟨⟨(R Z190 u66 66),Z1285,Z2281,Z3909⟩,⟨(R u1 Z423 1),Z1536,(R u34 (R u18 Z2561 18) 34),Z3990⟩,⟨Z630,Z1866,Z2865,Z4097⟩,⟨(R u82 Z909 82),Z2064,(R u63 Z3140 63),Z4166⟩⟩,⟨⟨Z261,Z1347,Z2344,Z3928⟩,⟨Z504,(R u34 (R u1 Z1663 1) 34),(R u123 Z2635 123),Z4012⟩,⟨(R Z695 u142 142),(R u98 Z1944 98),(R u123 Z2953 123),(R Z4114 u109 109)⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),(R u63 Z3236 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z333,(R u96 Z1425 96),(R u63 Z2390 63),Z3948⟩,⟨Z544,(R u98 Z1740 98),Z2706,Z4048⟩,⟨(R Z748 u143 143),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),(R Z4131 u109 109)⟩,⟨(R u87 Z1158 87),(R u123 Z2204 123),Z3325,(R u87 Z1158 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
