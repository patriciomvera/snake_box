import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 34088618868758) (lf 16175145169) (lf 17314234378)) (node (lf 14429708439) (lf 12953526433) (lf 3326251) (lf 14429708439)) (node (lf 35736342732825) (lf 1080978823225868432) (lf 136351925076026) (lf 35736342732825)) (node (lf 26941189316623) (lf 121510666272924) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 900812294652559497) (lf 4501284810151336230954) (lf 8121131061) (lf 900812294652559497)) (node (lf 50029859676187) (lf 14430101703) (lf 1179664) (lf 50029859676187)) (node (lf 1417385) (lf 16443449557) (lf 119861129461846) (lf 1417385)) (node (lf 62125695688745) (lf 495453140528414790) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 11745239183) (lf 4362575917) (lf 1007675) (lf 11745239183)) (node (lf 121508719763613) (lf 129207314784459) (lf 136349643374616) (lf 121508719763613)) (node (lf 12416589993) (lf 118761685827734) (lf 131957099724906) (lf 12416589993)) (node (lf 106114751733905) (lf 136904835915945) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 3422773267) (lf 4228341791) (lf 2040001) (lf 3422773267)) (node (lf 88521357615247) (lf 4058707078566841499662) (lf 128653464518686) (lf 88521357615247)) (node (lf 102266259734699) (lf 4501428942933745877018) (lf 102266259734699) (lf 102266259734699)) (node (lf 7852171315) (lf 132507057873069) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 1237135) (lf 8120639541) (lf 1990771) (lf 1237135)) (node (lf 119307280490633) (lf 1745097) (lf 3318163) (lf 119307280490633)) (node (lf 88521357631633) (lf 133605092925651) (lf 126456722931776) (lf 88521357631633)) (node (lf 4058562945784431853582) (lf 6376054863) (lf 4058562945784431853582) (lf 4058562945784431853582))) (node (node (lf 112710479126669) (lf 103916399648939) (lf 134706416484532) (lf 112710479126669)) (node (lf 50031738740763) (lf 14564270279) (lf 136349106503696) (lf 50031738740763)) (node (lf 1368103) (lf 1761367) (lf 128657491050586) (lf 1368103)) (node (lf 62126769446929) (lf 127008828350631) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 113811198713999) (lf 106115557187741) (lf 8255266907) (lf 113811198713999)) (node (lf 6936696433977169445004) (lf 128657491853515) (lf 119857237147676) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 136903762043093) (lf 136355548954736) (lf 15637749897)) (node (lf 8855234388183685070992) (lf 1925227) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 117108525703317) (lf 1581121) (lf 3187075) (lf 117108525703317)) (node (lf 87971601793174) (lf 114363102445710) (lf 105564793733166) (lf 87971601793174)) (node (lf 4094009387) (lf 121510733439131) (lf 4094009387) (lf 4094009387)) (node (lf 12685058227) (lf 7584211047) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 1630359) (lf 8120639513) (lf 134706483716307) (lf 1630359)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 83572547584016) (lf 6789122479188201341064)) (node (lf 106113677910161) (lf 133055269994707) (lf 117661569302606) (lf 106113677910161)) (node (lf 96768768688294) (lf 63229100089443) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 112161730035853) (lf 103366643826842) (lf 66528238829624) (lf 112161730035853)) (node (lf 120407194837147) (lf 15638143177) (lf 105563317338136) (lf 120407194837147)) (node (lf 127005338443943) (lf 423386749323493398) (lf 1884262) (lf 127005338443943)) (node (lf 106114751783081) (lf 127558852591782) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 113811198828687) (lf 106115557073053) (lf 1007727) (lf 113811198828687)) (node (lf 8117414157133615890572) (lf 13758980237) (lf 95668115193886) (lf 8117414157133615890572)) (node (lf 32438747488267) (lf 136903762043033) (lf 32438747488267) (lf 32438747488267)) (node (lf 3959840787) (lf 129207851638955) (lf 3959840787) (lf 3959840787))) (node (node (lf 2080579607) (lf 292768064666533920) (lf 3350935) (lf 2080579607)) (node (lf 1318945) (lf 114912858316945) (lf 131953073193006) (lf 1318945)) (node (lf 12685025453) (lf 120960977551514) (lf 12685025453) (lf 12685025453)) (node (lf 12416622741) (lf 7449960527) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 11342651529) (lf 1116998273120764072) (lf 134156727763122) (lf 11342651529)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 102264245534736) (lf 7969822190145161576584)) (node (lf 106113677861009) (lf 14832804051) (lf 128656685744206) (lf 106113677861009)) (node (lf 1450033) (lf 15705358563) (lf 1450033) (lf 1450033))) (node (node (lf 43432789811215) (lf 35738222026781) (lf 1121530463204868280) (lf 43432789811215)) (node (lf 119859250970779) (lf 1663051) (lf 1245208) (lf 119859250970779)) (node (lf 3825606697) (lf 119311441649815) (lf 2031736) (lf 3825606697)) (node (lf 132504104607919) (lf 136905372803303) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 7674566190327676371080) (lf 4362592303) (lf 909375) (lf 7674566190327676371080)) (node (lf 3468267126628559306766) (lf 15906611405) (lf 117658348077086) (lf 3468267126628559306766)) (node (lf 102816082665643) (lf 977398781112287384) (lf 102816082665643) (lf 102816082665643)) (node (lf 12483723443) (lf 1062978719843958954) (lf 12483723443) (lf 12483723443))) (node (node (lf 5838725143) (lf 106115557105825) (lf 3309861) (lf 5838725143)) (node (lf 18144022437905) (lf 132505178579089) (lf 1523770) (lf 18144022437905)) (node (lf 15906218125) (lf 121510733455517) (lf 15906218125) (lf 15906218125)) (node (lf 16443154581) (lf 7449731119) (lf 16443154581) (lf 16443154581))))) (node (node (node (node (lf 1171593) (lf 34088216215574) (lf 16175145137) (lf 1171593)) (node (lf 117658348617879) (lf 12953460897) (lf 3277107) (lf 117658348617879)) (node (lf 35736342732817) (lf 1728595) (lf 113262583201856) (lf 35736342732817)) (node (lf 61026184060943) (lf 6376087639) (lf 61026184060943) (lf 61026184060943))) (node (node (lf 1812062219) (lf 4501284810151336230938) (lf 136905641320661) (lf 1812062219)) (node (lf 50031738724379) (lf 15503843527) (lf 126453501706256) (lf 50031738724379)) (node (lf 1482921) (lf 16443482325) (lf 1753174) (lf 1482921)) (node (lf 35737416622097) (lf 495453140528414758) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13892722831) (lf 4362575901) (lf 8255332459) (lf 13892722831)) (node (lf 103914386137229) (lf 129207314800843) (lf 86871887822876) (lf 103914386137229)) (node (lf 11879653513) (lf 118211594469526) (lf 133056611369066) (lf 11879653513)) (node (lf 132503030800529) (lf 1117024664621465800) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 5570256915) (lf 516143) (lf 1974465) (lf 5570256915)) (node (lf 88521357582479) (lf 4058707078566841466894) (lf 131951999451166) (lf 88521357582479)) (node (lf 128654538801323) (lf 4501428942933745811482) (lf 128654538801323) (lf 128654538801323)) (node (lf 4094107701) (lf 130307900154029) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 1368207) (lf 4362543145) (lf 67627817787443) (lf 1368207)) (node (lf 119309428007061) (lf 1745101) (lf 3342691) (lf 119309428007061)) (node (lf 106113677910173) (lf 133605361361107) (lf 128655746220096) (lf 106113677910173)) (node (lf 4058562945784431820814) (lf 6376054815) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 112711552868493) (lf 103916399583387) (lf 136355885252788) (lf 112711552868493)) (node (lf 50031738707987) (lf 15638012103) (lf 85772107743256) (lf 50031738707987)) (node (lf 3154452519) (lf 52232641470487) (lf 131956025983066) (lf 3154452519)) (node (lf 106114751783085) (lf 127558852821190) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 11745353871) (lf 103916399665309) (lf 8255266875) (lf 11745353871)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 1277980) (lf 8117288054694580748428)) (node (lf 8560118009301034123400) (lf 119311441764505) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8855301943827363070096) (lf 4501501009324950700106) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 116560313385109) (lf 35738222010417) (lf 3285391) (lf 116560313385109)) (node (lf 87971601793166) (lf 113813011087502) (lf 1425454) (lf 87971601793166)) (node (lf 11879686315) (lf 120410684874907) (lf 11879686315) (lf 11879686315)) (node (lf 12148170901) (lf 7584211023) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1630375) (lf 66524816023577) (lf 133605898215603) (lf 1630375)) (node (lf 7969714099905612644488) (lf 118211393167559) (lf 85771570872336) (lf 7969714099905612644488)) (node (lf 88521223381137) (lf 133055538430163) (lf 119860592590926) (lf 88521223381137)) (node (lf 96768768688270) (lf 194621209362531) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1171471) (lf 103366643761306) (lf 66527433523256) (lf 1171471)) (node (lf 120409073885339) (lf 14564270217) (lf 113259898847256) (lf 120409073885339)) (node (lf 15503532199) (lf 423386199232135190) (lf 1917034) (lf 15503532199)) (node (lf 97318524493969) (lf 127008761233574) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 97317584773257) (lf 851282596235411612) (lf 1007711) (lf 97317584773257)) (node (lf 1302559) (lf 14832771277) (lf 102265185058846) (lf 1302559)) (node (lf 58827831894059) (lf 136903762026649) (lf 58827831894059) (lf 58827831894059)) (node (lf 7718002739) (lf 129758144512202) (lf 7718002739) (lf 7718002739))) (node (node (lf 47830836387863) (lf 292768064666468384) (lf 3178789) (lf 47830836387863)) (node (lf 18144022470681) (lf 132505178595529) (lf 105565599039546) (lf 18144022470681)) (node (lf 15906250925) (lf 120410617757850) (lf 15906250925) (lf 15906250925)) (node (lf 16443187381) (lf 7449960495) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 13490135177) (lf 1116994424494424216) (lf 133605831098546) (lf 13490135177)) (node (lf 7969822190145161560200) (lf 14430052551) (lf 105562780467216) (lf 7969822190145161560200)) (node (lf 864779649745617040) (lf 16443416787) (lf 131955220676686) (lf 864779649745617040)) (node (lf 35737416622125) (lf 16242229475) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 43433863553039) (lf 4362575931) (lf 1007731) (lf 43433863553039)) (node (lf 121506840682651) (lf 58829979639883) (lf 126454038577176) (lf 121506840682651)) (node (lf 11879653543) (lf 118211661586583) (lf 128658296356966) (lf 11879653543)) (node (lf 132503030849681) (lf 132506789404873) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 7674638256168252850312) (lf 4362592287) (lf 778303) (lf 7674638256168252850312)) (node (lf 3468267126628559273998) (lf 14832738445) (lf 119857371365406) (lf 3468267126628559273998)) (node (lf 129204361732267) (lf 1117012018828214424) (lf 129204361732267) (lf 129204361732267)) (node (lf 16241819827) (lf 129207784521898) (lf 16241819827) (lf 16241819827))) (node (node (lf 10671562903) (lf 12953559217) (lf 3326245) (lf 10671562903)) (node (lf 35736342749209) (lf 132505178546321) (lf 128655343566906) (lf 35736342749209)) (node (lf 8707709976289488486540) (lf 121510733389981) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9002857885867424759956) (lf 1974385) (lf 9002857885867424759956) (lf 9002857885867424759956))))) (node (node (node (node (lf 1368201) (lf 1515577) (lf 16174948529) (lf 1368201)) (node (lf 119307817394327) (lf 869298094524989600) (lf 3309875) (lf 119307817394327)) (node (lf 35736342700049) (lf 63228026216531) (lf 119859653066816) (lf 35736342700049)) (node (lf 61026049777679) (lf 6376087631) (lf 61026049777679) (lf 61026049777679))) (node (node (lf 2885902347) (lf 4501284810151336165402) (lf 136905641320629) (lf 2885902347)) (node (lf 32437673615379) (lf 15503909063) (lf 128652524994576) (lf 32437673615379)) (node (lf 1482925) (lf 14832803989) (lf 1785946) (lf 1482925)) (node (lf 62126769446959) (lf 495452590436827174) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 96217938927759) (lf 106115557187765) (lf 8255332443) (lf 96217938927759)) (node (lf 121506572181645) (lf 119860593524939) (lf 102265050841116) (lf 121506572181645)) (node (lf 15637815465) (lf 1777753) (lf 136355146301546) (lf 15637815465)) (node (lf 132504104607889) (lf 1117020816129196200) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 1220629) (lf 516127) (lf 16644964544) (lf 1220629)) (node (lf 87421577519247) (lf 114363102478534) (lf 133051511095326) (lf 87421577519247)) (node (lf 128655344107691) (lf 4501428942383386017818) (lf 128655344107691) (lf 128655344107691)) (node (lf 4279914871868140961812) (lf 131957301805228) (lf 4279914871868140961812) (lf 4279914871868140961812)))) (node (node (node (lf 1630351) (lf 4362543129) (lf 549502933931802674) (lf 1630351)) (node (lf 119307817394313) (lf 14228750536) (lf 3252619) (lf 119307817394313)) (node (lf 88521357598865) (lf 133605361377491) (lf 131954281152576) (lf 88521357598865)) (node (lf 4058562945234340462606) (lf 6375989279) (lf 4058562945234340462606) (lf 4058562945234340462606))) (node (node (lf 112711552966797) (lf 102816351084699) (lf 66528238960728) (lf 112711552966797)) (node (lf 50031738707979) (lf 14564335817) (lf 86871619387416) (lf 50031738707979)) (node (lf 6912598055) (lf 423386749323591750) (lf 133055537627226) (lf 6912598055)) (node (lf 97318524526737) (lf 127558852821158) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 13892837519) (lf 103916399599773) (lf 8255135803) (lf 13892837519)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 131951865233436) (lf 8117414157133615939732)) (node (lf 1400875) (lf 136903762043081) (lf 1400875) (lf 1400875)) (node (lf 1466419) (lf 4501501009324950503466) (lf 1466419) (lf 1466419))) (node (node (lf 116560313417877) (lf 35737953509409) (lf 3293443) (lf 116560313417877)) (node (lf 87971601760398) (lf 62127843434513) (lf 126455514972206) (lf 87971601760398)) (node (lf 12684992683) (lf 120960977617098) (lf 12684992683) (lf 12684992683)) (node (lf 16443154611) (lf 7584210991) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 891803995751956616) (lf 106115288703129) (lf 134156727894226) (lf 891803995751956616)) (node (lf 7969822190145161576596) (lf 127007486189767) (lf 86871082516496) (lf 7969822190145161576596)) (node (lf 106113677893785) (lf 133055538446547) (lf 1687630) (lf 106113677893785)) (node (lf 96768768655502) (lf 194621209395299) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 43431850270731) (lf 102816283967642) (lf 16712016089) (lf 43431850270731)) (node (lf 120409073901723) (lf 15638012041) (lf 117657945423896) (lf 120409073901723)) (node (lf 15503581351) (lf 119311441748167) (lf 1966192) (lf 15503581351)) (node (lf 132503030849705) (lf 1908841) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 114910844559497) (lf 4362592315) (lf 1007679) (lf 114910844559497)) (node (lf 18144022454287) (lf 15906513101) (lf 105563719991326) (lf 18144022454287)) (node (lf 10994520702001000833034) (lf 136903761928345) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 11289920815357093109778) (lf 129758144512170) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 5838675991) (lf 292768064398032928) (lf 3227941) (lf 5838675991)) (node (lf 18144022470673) (lf 114912858284177) (lf 113262180548666) (lf 18144022470673)) (node (lf 12684992653) (lf 1810525) (lf 12684992653) (lf 12684992653)) (node (lf 12685058197) (lf 7449927759) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 92919001391241) (lf 1531963) (lf 2007157) (lf 92919001391241)) (node (lf 1269787) (lf 15503794375) (lf 113259361976336) (lf 1269787)) (node (lf 864779649611399312) (lf 14295916693) (lf 133054732320846) (lf 864779649611399312)) (node (lf 62125695688749) (lf 16242262243) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 43433863667727) (lf 4094124085) (lf 1007723) (lf 43433863667727)) (node (lf 103914386186389) (lf 120410416455883) (lf 128653061865496) (lf 103914386186389)) (node (lf 12416524455) (lf 118761685926086) (lf 131956831289446) (lf 12416524455)) (node (lf 106114751766673) (lf 132506789404841) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 7674638256168252833928) (lf 516155) (lf 67077592039486) (lf 7674638256168252833928)) (node (lf 3468267126078467915790) (lf 15906480269) (lf 1294366) (lf 3468267126078467915790)) (node (lf 129205167038635) (lf 1794139) (lf 129205167038635) (lf 129205167038635)) (node (lf 3825639475) (lf 7584194667) (lf 3825639475) (lf 3825639475))) (node (node (lf 118208171548823) (lf 12953559201) (lf 3244331) (lf 118208171548823)) (node (lf 35736342749201) (lf 1080978823360118928) (lf 131953878499386) (lf 35736342749201)) (node (lf 1433647) (lf 121510666338508) (lf 1433647) (lf 1433647)) (node (lf 34088618967078) (lf 16175177937) (lf 34088618967078) (lf 34088618967078))))) (node (node (node (node (lf 1630345) (lf 4362543157) (lf 1085497268139327664) (lf 1630345)) (node (lf 101715094446217) (lf 1679561) (lf 3350935) (lf 101715094446217)) (node (lf 88521357631641) (lf 120410953392339) (lf 1572928) (lf 88521357631641)) (node (lf 4058562945784431853606) (lf 6376087583) (lf 4058562945784431853606) (lf 4058562945784431853606))) (node (node (lf 95118293082253) (lf 4501284809600976371738) (lf 134706483601589) (lf 95118293082253)) (node (lf 32437673615371) (lf 14027399367) (lf 131951059927056) (lf 32437673615371)) (node (lf 12081004712) (lf 16443416725) (lf 126458467762266) (lf 12081004712)) (node (lf 62125695688721) (lf 128108608643271) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 113810124972175) (lf 106115557187757) (lf 8255332411) (lf 113810124972175)) (node (lf 121508719730837) (lf 128656686547147) (lf 105563585773596) (lf 121508719730837)) (node (lf 15637881001) (lf 66526426882073) (lf 133057014022256) (lf 15637881001)) (node (lf 8855301943827497320616) (lf 1117024664621220008) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 99516339658901) (lf 4228243487) (lf 3162371) (lf 99516339658901)) (node (lf 720663361889681550) (lf 114363102478478) (lf 136350046027806) (lf 720663361889681550)) (node (lf 3288703019) (lf 121510733439179) (lf 3288703019) (lf 3288703019)) (node (lf 12416622771) (lf 7584211051) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 1368215) (lf 8120705081) (lf 549502383035138098) (lf 1368215)) (node (lf 119309428007049) (lf 1630279) (lf 3187075) (lf 119309428007049)) (node (lf 106113677910169) (lf 119861130461395) (lf 136352327729216) (lf 106113677910169)) (node (lf 792729753094504590) (lf 1859683) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 112161729937549) (lf 103366643826858) (lf 66528238960696) (lf 112161729937549)) (node (lf 102815008792731) (lf 15638077641) (lf 102264782405656) (lf 102815008792731)) (node (lf 11745435815) (lf 423386749323591702) (lf 136354072559706) (lf 11745435815)) (node (lf 132503030849709) (lf 1044962122311188646) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 13892968591) (lf 106115557138589) (lf 67077457805372) (lf 13892968591)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 136349911810076) (lf 8117414157133615939724)) (node (lf 32438747504683) (lf 119311441666201) (lf 32438747504683) (lf 32438747504683)) (node (lf 3959857203) (lf 4501501008774590709802) (lf 3959857203) (lf 3959857203))) (node (node (lf 1237015) (lf 292768064666533936) (lf 3326211) (lf 1237015)) (node (lf 87421510402190) (lf 132505178595533) (lf 128654538260526) (lf 87421510402190)) (node (lf 15906218155) (lf 120960977617050) (lf 15906218155) (lf 15906218155)) (node (lf 12685090997) (lf 7449960551) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 10268844169) (lf 106115288604825) (lf 134156727894194) (lf 10268844169)) (node (lf 7969822186296669536392) (lf 13893181639) (lf 95667175669776) (lf 7969822186296669536392)) (node (lf 106113677893777) (lf 14564368595) (lf 126457662455886) (lf 106113677893777)) (node (lf 96218677297294) (lf 133606435250403) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 25840603766799) (lf 1548349) (lf 16712016057) (lf 25840603766799)) (node (lf 119859250954395) (lf 8560262142083443769480) (lf 119856968712216) (lf 119859250954395)) (node (lf 3825541159) (lf 119311441748119) (lf 1982578) (lf 3825541159)) (node (lf 106114751783057) (lf 66528037642343) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 6493974569610265067656) (lf 532543) (lf 909407) (lf 6493974569610265067656)) (node (lf 3468267126628559306774) (lf 14027432077) (lf 113260301500446) (lf 3468267126628559306774)) (node (lf 10994736874783114616842) (lf 1117012018962530504) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 133603213615283) (lf 129758144315562) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 2080563219) (lf 292766964886405152) (lf 3260709) (lf 2080563219)) (node (lf 35736342749213) (lf 132505178595473) (lf 119859250413626) (lf 35736342749213)) (node (lf 15906349229) (lf 6241869853) (lf 15906349229) (lf 15906349229)) (node (lf 16443220149) (lf 7449927727) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 110511187435657) (lf 32439015923739) (lf 8121131123) (lf 110511187435657)) (node (lf 32437673631771) (lf 127008023109831) (lf 119856431841296) (lf 32437673631771)) (node (lf 160532187676712) (lf 14832836821) (lf 136353267253326) (lf 160532187676712)) (node (lf 35737416622121) (lf 1892455) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 10671497359) (lf 4094124061) (lf 1007707) (lf 10671497359)) (node (lf 121506572230805) (lf 129206509478091) (lf 131951596797976) (lf 121506572230805)) (node (lf 15637749927) (lf 118761685926038) (lf 136354877866086) (lf 15637749927)) (node (lf 132503030833297) (lf 136904835915977) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 1812127763) (lf 4228341807) (lf 2040049) (lf 1812127763)) (node (lf 88521357615255) (lf 1695823) (lf 126454441230366) (lf 88521357615255)) (node (lf 129205167055019) (lf 4501428942933745877066) (lf 129205167055019) (lf 129205167055019)) (node (lf 4094074931) (lf 132507057873101) (lf 4094074931) (lf 4094074931))) (node (node (lf 14429659287) (lf 12953526449) (lf 3309867) (lf 14429659287)) (node (lf 18143888220177) (lf 1080978823360086160) (lf 133053390143546) (lf 18143888220177)) (node (lf 26941189349415) (lf 121510666338460) (lf 26941189349415) (lf 26941189349415)) (node (lf 34088618967062) (lf 16175177905) (lf 34088618967062) (lf 34088618967062))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x152e25081a709d5 0x15360d381a909d1 0x153424b81a50935 0xfa41f58516892f) (w 0x153e156828c8a9b 0x154617582a705cd 0x13b22a9c07f0681 0x13c2276c53d07da)) (q (w 0x13b627683e907ee 0x14e22aac1a304e9 0xb9a2abc531076e 0x156e024855985e2) (w 0xeaa2aec0a909f1 0x241a0455f872e 0xa322b1c2e90ac3 0xedc2164565869e))) (q (q (w 0x15a612d80da8acf 0x15ae12b820f03f9 0xdb22b6c00905d5 0x4fc1e3456f8586) (w 0x15ce186836c8ae3 0xba42bac2cb0a9d 0xbc417a828c8aef 0x15ee0af81968af3)) (q (w 0x9d22bec12d030d 0xed4216457f834a 0x160613284d4885b 0x160e224844b09ed) (w 0x16161f383ef0a79 0x161e29183830a49 0xbaa2c4c0a901b1 0xe1c26e45778aee)))) (q (q (q (w 0x54c0c4458b8a4a 0x163e07e84a08b1b 0x9ba2c8c1350761 0x7cc21545938476) (w 0x10ce1db84328b2b 0x7622cbc2ef0519 0xc5c2ba459983ce 0x166e12d82728aeb)) (q (w 0x3b22cec215024d 0x144075459f80fa 0x168e12a82728b43 0xb922d2c43f09ed) (w 0x85c2ce45a7853e 0x15961a585648b3b 0x62a2d4c3890a45 0x83c29c45ab87da))) (q (q (w 0x49a2d7c5070b5b 0x1440c945b18356 0x75423584828b67 0xfac26b446b88ee) (w 0xfac281447789c6 0x11c423d44838a1a 0xe2c26e4471823e 0x16d605a80ee88f7)) (q (w 0xf5a2dbc26309d1 0x14407745b982be 0x16f61cb83d48b77 0xec22dfc30506c1) (w 0x1b22e0c131077a 0x31e0fa8325018e 0x160c27d844d0a51 0x138c1f384e08b07))))) (q (q (q (q (w 0x135c1f884e08b87 0x171e21d845c8b8b 0x172626a825909a1 0x172412d826709d1) (w 0x11ee23d852289d3 0x14dc2e4c3910a65 0x17360f5806c8b97 0x173e26580a10a49)) (q (w 0x15022e8c2670315 0xc022e9c3ef07d2 0xfcc27845d58596 0xf9c27745d78a82) (w 0x14ca277c5d707da 0x176627585d787e6 0x176e26583770a49 0xf922eec3bb056d))) (q (q (w 0xa2c18045df85aa 0xa8c17445e18512 0x179612182708bc7 0x179e11f81530449) (w 0x2d405884f90996 0x17a622d8453013a 0x86e09081250435 0x17ae15c830306e5)) (q (w 0x3a22f6c1d30445 0x17c603e85ef820e 0x86609081250431 0xada2f9c2a10029) (w 0x5340c642b7828e 0x14541c285248beb 0x11cc24784668bef 0x139a247c11f0002)))) (q (q (q (w 0x1c410045f9883e 0x103419581fe8bf7 0x9ca195c45b08a6 0x119c00045fd8486) (w 0xf74227446788d2 0x11a600882e8889f 0x8022ffc41f0819 0x83410046018422)) (q (w 0x5960b581648c07 0x802302c1cd03fd 0x83c26046078252 0x2d41b744c1841a) (w 0x10c610884308c13 0x89a305c2f30519 0x89e22d845303a6 0x3b2306c12d0319))) (q (q (w 0x8d427c460f809a 0x84408784b88c23 0xbaa309c5390b5e 0x107c19546158586) (w 0x161c16185148657 0x4b40c546178b52 0x186e10782748c33 0x13ac30ec12d03f9)) (q (w 0x14541c684dc8c3f 0x188e2c582c30c43 0x9c2312c0130329 0x18a622d86278472) (w 0x17ca315c15f0325 0x7f20a1c13b0286 0x53411345f383a6 0x18b60198188844f)))))) (q (q (q (q (q (w 0x1452317c54b0311 0x18bc27545a98b52 0x1832317c45b08ae 0x7fa318c45b08ae) (w 0x18d6108863380e2 0x18de0b681710325 0xba231cc13b0325 0x115c0c4463b85e6)) (q (w 0x1342fb463d88b6 0x190603a84b88c7f 0x69427881a3094d 0x107421744a782fa) (w 0x190e02682ea89e3 0x3ba322c2110a1d 0x19260268647801e 0xdca325c2930681))) (q (q (w 0xa7c175464d861a 0x194611f84c68c9f 0x194e00780130685 0xb9a32ac31f0519) (w 0xa4c172465780a2 0x196e09281ca8cb3 0xd0a2bac5750681 0x116c300465d8542)) (q (w 0x1986166836e8cbf 0x1032331c00d05cd 0x4b432f466583a6 0x116c22b858c8cbf) (w 0x19a602882ea8ccf 0x7460e781d1091d 0x9d2335c38f082d 0x116c101466d88b6)))) (q (q (q (w 0x4b425d466f825a 0xdfc14583808ce3 0xe06186833e86ff 0x1052339c5650aa5) (w 0xc2c1b786758646 0x19e611c85a28cef 0x47a33dc2c305c9 0x784205846b88d6)) (q (w 0x102e330837283c3 0x198615782a70761 0x10f41f383dd0795 0x2a413080d68797) (w 0xa3418382c48cfb 0x1a0614f83428cff 0xb9231cc639032d 0x181420c46638cc6))) (q (q (w 0x1a0e03c80d68c0b 0x5c048468584ca 0xeac00983ac8d0f 0x18ce13286328d13) (w 0x1172345c45f0601 0x28c111468d887e 0x4419f468f847e 0x42c05b4691867a)) (q (w 0x15b205bc0ed01de 0x10c2349c65d0542 0x440774695868e 0x95411d82208d2f) (w 0x1a6e16a86628d33 0x3b234ec38708b9 0xa8c1d9469f807e 0xeac2b883b28d43))))) (q (q (q (q (w 0x1a8e04e83608ae3 0xdb2352c01700b1 0x10fc34e46a78582 0x106c0f6842a8d3b) (w 0x20434f46a9882a 0x134613284d08d57 0x1ab6074800901d5 0x1ec30746af815e)) (q (w 0xf4a359c1070d63 0xc7c34846b5858a 0x1ae612482308d6f 0x9d235dc29f0679) (w 0x18fc2c546bd841a 0x19f61c3867c8c7f 0x188212ac2550b25 0x11042f345938c26))) (q (q (w 0x1afe12e82028bcf 0x7fa31ac2650c69 0x10fc1af46c184ca 0xe861f483a08d87) (w 0x2236c46d0001 0x11cc08f400188de 0x11ce23a811e88df 0x11ca08fc479023d)) (q (w 0x12242364473891a 0x11d6243848088db 0x1a12000c4870001 0x97c2f344798716) (w 0x12061f7845c84bf 0x58a243c44908b9 0x8d4118848982da 0x179e11d85a2891b)))) (q (q (q (w 0x19d2242c46d0909 0xc6c20d46758632 0x1e43604685882e 0x1b1615d83ca8d83) (w 0xbaa243c3f1090d 0x4407646c78546 0x19ae0e6866a8d93 0xd0a365c07901b5)) (q (w 0xaec36146cd854a 0x1b3e0b783e48d87 0xdc2368c3d307b6 0x107c2b346d38586) (w 0x1b56221845c8acf 0x117236bc01105d5 0x111c22e46d987ce 0x1b7604080ec8db7))) (q (q (w 0x1bc07646df809a 0x1ce03980da8dc3 0x11e2368c2c30da1 0x8e413946e3813a) (w 0x1b9600683428473 0xeaa373c3130679 0x154a374c2990776 0xe5c3544553854a)) (q (w 0x1bb61cb83d28dd7 0xec2377c1990b45 0xb041e946f18532 0xb4402c46f387be) (w 0x1bde18686908deb 0x10aa37cc29d0765 0xb3435a41f783ee 0xd0237dc3970dda))))))) (q (q (q (q (q (q (w 0x7a40ed46fd854a 0xf9237fc2350466 0x1c061ed83d302ba 0xb82381c2c706e1) (w 0xde414647058576 0xb64367437986f6 0x55a367c3d307b6 0x1bf20abc47308fa)) (q (w 0x2041a044738102 0x1c1e1ef83d288fb 0x1c261a683490519 0xf4c1ed83e302c1) (w 0xefe1df83aa8e17 0xd4e1aa83530519 0xd5618f82d30a9d 0x8ba2a7c31106d9))) (q (q (w 0xe5c344470d83b6 0x1c460ae822e8e1f 0xdb616c82cf06d9 0x1062389c2d30519) (w 0x15a38ac42503ae 0xa7c1d54717804e 0x1c6e18b856e8e33 0x158a38ec16f02c1)) (q (w 0x3c1d945638542 0xc6c2b7471f8682 0x110c240431b8646 0x12061bc83708647) (w 0x1c8614482930dcd 0x1c1a38dc31f0e35 0xb0c3314707857e 0x1c9602182e88e47)))) (q (q (q (w 0x13407747278546 0x108e21184148e53 0xb922acc2bf0ab1 0xbbc305472b857e) (w 0x196617986588c17 0x1cb6143828b06ad 0x762397c0790cf9 0x1c2c368473183d2)) (q (w 0x1cce15183b08e17 0x15c239ac3170625 0xefa39bc3ab0562 0xb541464295852a) (w 0x1ce6182832e877f 0xe8a218c41f0861 0x5141e3473b871e 0xb44017473d8562))) (q (q (w 0x1cfe1cb857085a3 0x57c0ca81350731 0x1d0e04080ee8e83 0x8d23a2c14d0311) (w 0x3c0ca474782be 0x1d2e1cb83da8e93 0x15da3a6c1b70329 0x19741508341062e)) (q (w 0x113e21e844e8e9f 0x23a8c1a504e5 0x65a000c0a5014e 0x1d4e09a83b307a2) (w 0x9ca2adc2bf0ab5 0x7a411a475581ee 0xc5c20a47578466 0x1040ca47598642))))) (q (q (q (q (w 0x1d760dd81928eb7 0x65a3afc3970eb1 0x5940cb47618026 0x6ec0ca4165832a) (w 0x1d9616582c88ec7 0xb123b3c1d7045d 0xf6c3b4c3d5059e 0x1db600380588ed7)) (q (w 0x1d7c34482b10519 0x109420b476f872e 0x341a0442583ae 0x1dce09881908ee3) (w 0x1dd60c9800b0321 0x32c0668175005d 0x1dde15d836282eb 0x1de623d82a10c41))) (q (q (w 0x8342d783510971 0x115c22d86188ef7 0x1c9615087248efb 0x1dfe146831f06dd) (w 0x11ea3c0c1290315 0xa323c1c6210d26 0x19ec16a85df0cb2 0xf4c1ed816f0ef2)) (q (w 0x11ec18683070736 0x1e16311858b0c42 0x15bc33d83550679 0x1e260a683ce8f0f) (w 0xd023c5c0090aed 0x181c1d9478d801e 0x181c302839c8c0f 0xd2425c85390422)))) (q (q (q (w 0x1e1c22d834b0642 0x162c14f86bb00de 0x1e2c310847b0d02 0x11ec340829f0d76) (w 0x159c29a46058c42 0x241748195080a 0x116c100812d09d6 0x1bc1a286050a62)) (q (w 0xd0c38485390422 0x1e0c15e85650972 0x11ec19e858b0c42 0x1bc22d82010252) (w 0xd0c38485390422 0x1e0c15e85650972 0x18842c58537067a 0x1d643c5456788f6))) (q (q (w 0xcf41a183990ace 0x162c310847b0f0e 0x54c1e745678c0a 0x11ec15085668c0b) (w 0x1df427545678c42 0x10c019854b0efb 0x162c1838577009e 0x18842b3847b066a)) (q (w 0xe743a283d68f07 0x152c3c185310766 0x2c02182d509d6 0xcc156828d009e) (w 0x116c1b5857705ca 0xc1c186862108ae 0x159c23d83350b16 0x162c31183708e8b)))))) (q (q (q (q (q (w 0x15dc00583b28f07 0xcd42c583070c42 0x15da3c3c56708f6 0x162c1838621009e) (w 0x1e2e2b3847b066a 0xe743c3877d0a61 0x11ec2c58567061a 0x1e2c2a587450f06)) (q (w 0x15dc01986210086 0xcd42c583070c42 0x17ea3a2c56708f6 0x14e4298812d0422) (w 0xa3438484b90dd2 0x188c15e839d0aca 0x1e2c275830d08b6 0x162c18387450a6a))) (q (q (w 0x159c23d84dd0c42 0xb9432c85968bf7 0xcd43a285350bf6 0x11ec2b383070c42) (w 0x15b41a043358b16 0xa84310833508f6 0x103a2cbc47b0c42 0x14dc2fdc30308a6)) (q (w 0x1e3433085310b96 0xc1c15e828d0526 0x159c18683350c42 0x165c311847b0b16) (w 0x13e43c482348cb3 0x172c32c81cd03a6 0x114c22b86610a62 0xdac15c830d0a6e)))) (q (q (q (w 0xa4c3c686230a66 0x159c18382bd051a 0x162c2cb833508f6 0x188419a85630c42) (w 0x734308433588f6 0x165e207814d02a6 0x18ba308c0430c41 0x14dc18184530b2e)) (q (w 0x172c299833506d2 0x162c2b3830d0f0a 0xcc275853108f6 0x1de417243698c22) (w 0x159c19a83670c42 0xda429a45978b16 0x18841b3855105e6 0xc1c19a82d3051a))) (q (q (w 0x11ec2c585670b2e 0xda43c0866086d3 0x14d42a5845708b6 0x1284275803705e6) (w 0xcd4169828d05ea 0x162c23d8567060e 0xda626e86210b2e 0xa4c1b4804f05d5)) (q (w 0xd9c2cb82d3051a 0x162c2b38307066a 0x12c19ac47b0c42 0x179c141850686d3) (w 0x13e432981950332 0x20407680f1016a 0xda419a85a90bee 0xa0c33c850688f7))))) (q (q (q (q (w 0x3c40ca85678332 0x159e07885668b17 0x89e2b382270325 0x3b423d830d0a6e) (w 0x2c427c84cb0102 0x17dc2d4809d016a 0x9c223dc33506d2 0x1d0a2b3c45b041a)) (q (w 0xcd41b485a908f6 0x165e10681fe88f7 0x12e407885670a0d 0x13e405a80ef00f6) (w 0x12e22e5c33506d2 0x3c419a807d0ace 0xda42e585870e9e 0x1d3a2e5c50708f6))) (q (q (w 0x11ec1b486118102 0x165c25c4621866a 0x8c4037807b039a 0x18842c380b501de) (w 0xcd422d85cb046e 0x172e28384f906d2 0x161a310c7350681 0x3b407580b50102)) (q (w 0xcd2311c4f9066a 0x1d3c2c3862f8102 0x196623d83690b0e 0x2d414186490329) (w 0x13e431185cb0cb2 0x172e23d8369066a 0xdcc1b883190e25 0x592153c2a70c47)))) (q (q (q (w 0x4400786690c2e 0xda432cc3350102 0x19e62e5821d08f6 0x106c20a81ed03b1) (w 0xe6411386e98a6e 0x4c33482c306d6 0x2c4265858b026a 0x19e407780ed013a)) (q (w 0x87423d8369066a 0x1d9417442278b96 0xba233cc6690b17 0x197433485758aea) (w 0xda419a87138542 0x1964113858708f6 0xda423d85cb043a 0x16a436e8334844f))) (q (q (w 0x11ee186841a86d3 0xc3420a81ed0835 0x123e0b4848e83db 0xc340f681d90835) (w 0x172e314850683db 0x1dfa2cbc45b0b2d 0x9f428346298816 0x159e11982370ace)) (q (w 0x196602880810e25 0xcd4040863f01d9 0xc5c1a0463f8b0e 0x25236ec2a10cba) (w 0x4143364713863a 0xf3a336c20d0346 0x13419a47438572 0x1d9604080e88e8b)))))))) (q (q (q (q (q (q (q (w 0x152c3bcc4630a69 0xcd43b285a88efb 0xf6c38e83d28eff 0x74c11f82228e3b) (w 0x341a1830d0a6e 0x2c407284f90996 0xda43bf809d016a 0x18fc229845b0b52)) (q (w 0xda63a280e5866a 0xb0c1b486d701d9 0xda607283350c7e 0x13ac31f85e901d5) (w 0xda42998335044e 0x39619a80e5009a 0xe6c14682b10761 0xdc41eb83db05b2))) (q (q (w 0x17a614f83b286d3 0xa1c15e862305c9 0x2d431384f88c7f 0xb9a313c33508b6) (w 0x141a153c2eb054e 0xcd42a581a50222 0x1b5e11384eb01ca 0xe922d1c5a30a0d)) (q (w 0x37c3a743a5871e 0x14e206fc0e5066a 0x19b4250465f8cbe 0x1d160d286bc8cdb) (w 0x37c19a862f01dd 0x159e078856681bf 0xa7c32785750d01 0x18be14f83b08aeb)))) (q (q (q (w 0xaae15882ab0681 0x8e23bfc1990bcd 0x13e407280f108b6 0x17dc05884cb016a) (w 0x5240104239866a 0x1bf400a83b10562 0x4a40968531054a 0xec22b845b0316)) (q (w 0x37c27585150942 0x141c0878111044e 0x3bc07286d70472 0x172a11cc33501be) (w 0x14d422f859308c6 0x13e407280f10472 0x3bc05884cb016a 0x37e19a80df0bee))) (q (q (w 0x84c250810d0971 0xec0c542138346 0xcd404080de8473 0x141c08584ca81bf) (w 0x39419a823b047e 0x114c22d82208b97 0x172c11384eb02a6 0x17ac207478183a6)) (q (w 0x17ec37243cf879e 0x37c072833501c6 0x17ae29b85310722 0x13e42f581cd0919) (w 0x38411385370f02 0xf2419a80e501be 0x8d40a686308bd7 0x13ac0708033039a))))) (q (q (q (q (w 0x39419a8531044e 0xcc31845fb81be 0x534298822709d6 0x114c2ff463181be) (w 0xc342fd85370606 0x37c2fb80e30dca 0xf622fdc33501ca 0xf66160837105b2)) (q (w 0xf542ffc17707c9 0x17ec29c845f07b2 0xe6c07086310466 0x1b9418685eb0a66) (w 0x37c072833501c6 0x1c243b845fb8bee 0xe6c2f5853307b2 0x17dc37280e1061a))) (q (q (w 0x39419a80df01c6 0x74c2c981fc87b3 0x13ac072845b025a 0x17d41ec4593844e) (w 0x17ec27c812d0b26 0x13ac019845708b6 0xc3429b8531044e 0x39419a80e30dca)) (q (w 0xeca1ecc5f701be 0x18a22c9c00b001a 0xa661a1833f0532 0x1bf41d883450859) (w 0x14dc20f800b001a 0x38c0708299061a 0x17dc22f853907b2 0x10b619a80e501be)))) (q (q (q (w 0xda415582c10cfd 0x5340a985330762 0xc3418380330c7a 0x69c37e800d0016) (w 0xf6414c803f0942 0x17dc07280e101c6 0x10b429a80df066a 0x1bfa1b4c22709d6)) (q (w 0xda427c8189029a 0xc34019845708b6 0xa6401f84a1034e 0x39407080e307b2) (w 0x14d406f83350bee 0x38611384eb085a 0x382071c2ab0785 0x37e19a80df009a))) (q (q (w 0xeca070c22709d5 0x185c15342998022 0x198418043698b52 0x3c2d485e30c7e) (w 0xcd405a80ef0022 0x161a1ecc0df0b0e 0x16a21b4c0df06d2 0x199a216c0df0d8e)) (q (w 0x1b5c070842d0066 0x10b415c83cc885b 0x54c1ee865f0a62 0x1d4070845308ae) (w 0xcaa0a9c0df0a46 0x10cc298432b83a6 0xcd43098539072e 0xcac29b870b01ca)))))) (q (q (q (q (q (w 0xd1c0a985330c2e 0x12e423085390c26 0x3941138335021e 0x148c1fd85870b52) (w 0x18b20a9c21d01be 0x54c2d1432b829a 0x172c36b80e501e2 0x37c02685a882a7)) (q (w 0xc64188442d866a 0x2d424482348867 0x1ec2b384b888a7 0x39411384530452) (w 0x2d421680ef06d2 0x161c19a815309f2 0x165c283422781be 0x1ec1ec84b90222))) (q (q (w 0x8c40e6866f0a62 0x10b4077806f044e 0xfec0a984f9016a 0x37c2c380e5066a) (w 0x14c20a9c53501c2 0x19b40704227825a 0x132a1b4c4b90a0e 0x116c1b481090bca)) (q (w 0x141c19a80e501e2 0x54c22f84630b5e 0xda403d833486d3 0xcd4026833501de) (w 0x179a1b4c0df0b52 0x39407886270426 0x132c05a84f901c2 0xcd406f85870162)))) (q (q (q (w 0x118c283853906d2 0x18ea06fc15308be 0xee41d640e1852e 0x54e03a860081cb) (w 0xf6a109c04d0bc5 0x125214bc3d5059e 0x127219ac03b007a 0xcd619a84d7006e)) (q (w 0x36a1b4c2570b6d 0x1c42b443b9807a 0x10b60d285d087b3 0x172229c2430995) (w 0x98c30e44578052 0x12761f083d48913 0xa5c1ea85ff0465 0x140c01e84d48acf))) (q (q (w 0x554236847e8b0f 0x165e0d885b088ff 0x168e03d804b01d9 0x13aa268c26309a1) (w 0x5643ba45a98b46 0x160612b85808b63 0x1c12206c3050819 0x56409345b785da)) (q (w 0x116c22c85b68b97 0x105c34285948b6f 0x179602580ee8b2b 0xeb22f5c3970765) (w 0x7bc11745f5872e 0x50409e819083df 0x17ee086869e8bef 0x24a2ffc319061d))))) (q (q (q (q (w 0x18dc119401b8036 0x79c0f7460182b2 0x185e15583c483df 0xb1e1b9840b058d) (w 0x2bc30ec0810bc9 0x3431086e48c4f 0x18a605a82328c43 0x1472316c26309d5)) (q (w 0xd1c218451d883e 0x16c16b80308863 0x99426e403180ae 0x18de02580ea8c63) (w 0x18f6057863b8c5a 0x3b231fc15f0ed5 0x12c2bd865f801e 0x1dda333c62d0a66))) (q (q (w 0x116c22a85150bb6 0x3b400886790a4a 0x18ec05a809d0c7a 0x18b402586670792) (w 0x115415d83cc88b7 0x116c318445988b2 0x18ee09a819488b7 0x4bc3ad463d8b26)) (q (w 0x19b600487488ccf 0xbfa337c15b0939 0x103a17ec2fd050e 0xbec14642ff860a) (w 0x19fe177872a85f7 0x134a34fc2c305cd 0xabc1e346d78882 0x1c2e1a384b88e0b)))) (q (q (q (w 0x1d26291872b8a72 0x1dae128824f024d 0x6523b8c07f0131 0x13723c0c145027e) (w 0xb541eb458f8b1e 0x16361f9858c8f07 0xd66143828b06b1 0x148a3c2c58f0a0d)) (q (w 0xe0c39c470b8e16 0x17ee03d85fa8e73 0x1622347c43f0d1d 0xe2c3654387870e) (w 0x9a6134877a8b13 0x1b92365c2570e89 0xe0c1b246e58012 0x1af612b86bc8707))) (q (q (w 0x15fa039c38b00e5 0x9841c3438b84b2 0xd361a6872084c3 0x121a1c3c2650b11) (w 0x14433c4487870a 0x1b6621e86d88cf3 0x1c86342842b082d 0xf1a3a2c2c3054d)) (q (w 0xf523bdc3ad0df2 0x134070478782c2 0x1284176851481c3 0xe0e18283828f13) (w 0xf923c5c04f08d1 0x151a3c7c3d5052e 0x13c0ca4547883e 0x1b1e02786c68f23))))))) (q (q (q (q (q (q (w 0x1dd23c9c15f0ee9 0x2cc1b847958506 0x1e6602081968f2f 0x19523cdc04f032d) (w 0x1e7619f83430552 0x1e7e1cc82a50761 0x5ce3c7817307a9 0x49a3d0c1b10ee5)) (q (w 0x145a2fbc1ef0bee 0x97411247a3825a 0xfdc1f9853a844b 0x132604f84c88f4b) (w 0x17422c6c25d0b19 0x111c2f647a7806e 0x132605484c88bdb 0x12d603c80710969))) (q (q (w 0x3423d4c1d303fd 0x9742f9402f805e 0x28c05484c28be7 0x1eae07c84a08147) (w 0xc34205879d06dd 0x102e03c820086df 0x49a111c25d0445 0x64c0cb86010276)) (q (w 0x7a611a823303d2 0x15ac1d1841d0cd5 0x3ec2b4441d885e 0x1e7609681528cd7) (w 0x1eb601e87450a29 0x166a30fc15f0c3d 0x64426e858f0332 0x2c020804b046e)))) (q (q (q (w 0x1d520f4c1e90466 0x132c26e81990486 0x7a405980b50eea 0x1b94329857a83d3) (w 0x57c0f4458f861a 0x90c07b827083d3 0x2cc05a84cb09ba 0x137401e866a8b37)) (q (w 0x1fc04085150972 0x19341b782c300de 0x37c37b82690b36 0x166e28381e909d6) (w 0x1bc03d86030971 0x137407b86828c07 0x27405980b50996 0x1eb2326c50701be))) (q (q (w 0x37c06d466b8066 0x1934335858881b7 0x7a4275859b0a46 0x13e421d85370a0e) (w 0x10f429984550882 0x102a2c4c43f0a4a 0x7a4275812d04da 0x14cc2cd85230a0e)) (q (w 0x149421d8537087a 0x115422084f9087e 0x1374335818b0b12 0x148c326812d08a2) (w 0x141c0f484eb0b36 0x10ec29b843d0a66 0x110427c843f0a4a 0x17f4265426d88aa))))) (q (q (q (q (w 0x162635680f1020e 0x3c42c486bd0971 0x180c07745898d5a 0x16240d184a1007e) (w 0x166c291864d04da 0x141c0f484eb025a 0x149422084f908aa 0x14cc21d8537087e)) (q (w 0x73430f41e9887a 0x9f430982310466 0x13e422a80b50d5a 0x14cc21f85250882) (w 0x9b60f48461087a 0xf6c147838f0741 0xf428a82c30c2a 0x61c0c5814d0066))) (q (q (w 0x10fc292845108aa 0x14d41db843d0a66 0x7a4230853908c6 0x9f6096826d09ba) (w 0x8040fe807703c1 0xe8a0f0c455085e 0x824238848b072a 0x9f40ce81a103c2)) (q (w 0x10ec2208451025a 0x118c29a83b7087a 0x13740f484610a72 0x9ec3ba419d84da) (w 0x1dd20d0c15f045e 0x57c0d081d70b2e 0x13e40f4819d09d6 0x14cc21d85370882)))) (q (q (q (w 0xffc0b9419d887a 0xb741f241a187aa 0x7a601e851483c3 0x334064802906f9) (w 0x9b601b856883fb 0x117213dc3050cc9 0x37c22e427d84ba 0x129c24b850c860b)) (q (w 0xfe41f98518872b 0x71e0a081c68743 0xede14883f505c5 0x982217c12f0329) (w 0x37c36c44558066 0x125e1f4830488e3 0x1dea253c1350d41 0x1b4a2c4c3ad0f02))) (q (q (w 0x12434f459b8166 0x180e1f683048bfb 0x3aa30fc14d0e85 0x4d43ad464d808a) (w 0x1b4434d83d28ccb 0xbdc393466b8586 0x2bc08586ac8d07 0x29e05384668d37)) (q (w 0x1a7e11d825d04e1 0x1a861ef82c107ad 0x1b4e20d8685061d 0x17b236cc20f0d3d) (w 0x6942f345ed84ba 0x88612e82208e87 0x17b2052c0a5014d 0x1dc23340a7813e)))))) (q (q (q (q (q (w 0x54409581d088cf 0x12d426c4755829e 0xbe617c82fa89b3 0x9f217dc25d0db5) (w 0x95c22e427d8896 0x16142e9853a8db7 0x1d6e10782708ba7 0x14a621e843f0a51)) (q (w 0x752296c43b0a59 0xe41c341d5890a 0x121601b83868073 0x13aa36ac3f30da9) (w 0x4a40c087ad832a 0x7520c0c1990066 0x13c31d406180c2 0xf8e1f183d683ab))) (q (q (w 0x150a296c43f0a59 0x1e622a1c43d0876 0x5741f1479982be 0x1ec601983868f5f) (w 0x1ece1f883e70a35 0x1ed61fc83f70a2d 0xec23dbc43d0a65 0x6b40c947b98782)) (q (w 0x1ef636584e28f77 0x191626086450961 0xca425a80750959 0x1efe23c84d4896b) (w 0x1be230cc3f70c31 0x83c2bf47c18266 0x1f1624385328f87 0x1f1e1fc83ed0a35)))) (q (q (q (w 0x9c40d1820f0951 0x121c27044a984e6 0x133612184cc8f93 0x1492273c75b09cd) (w 0x1cbc26a47cb8e5e 0x114420647cd8a0a 0x148603c8520881b 0x1336138857f0999)) (q (w 0x5ea2bfc00f0131 0x5ee013815d07c2 0x15021f0c25908b9 0xc9404947cf887a) (w 0x75c11847d1863e 0x1f5621f852a8fa7 0xbfa267c20f099d 0x2b423642ff83a6))) (q (q (w 0x5ac09340ab8156 0x5ae22084fa815b 0x13821abc31706ad 0x4940e4446d887a) (w 0x111c27247d78246 0x169622085a489cb 0x13fe220843b09fd 0x149a24fc43f093d)) (q (w 0x3d426547d9887e 0x1f7623c84dc8fb7 0x1aa224c4490eed 0x1ae06480cf064a) (w 0x45c064c1bd0509 0x5ae21e816a8eef 0x1b3a3efc2c30e39 0x1f861b883730826))))) (q (q (q (q (w 0x1dda3f1c7590d51 0x2e40fe477784a2 0x1f9639b834083fb 0x1f923f3c0430e9d) (w 0x1c1417447e5853e 0x1dee007877a8fd3 0x45e12481170509 0x144a3f5c29f0681)) (q (w 0xd6a3f6c4f5089a 0x1fbe19f83430552 0x11723f8c29f0aed 0x45414247f387ee) (w 0x91c06447f58492 0x1fde18686e48193 0xe520bcc17903c1 0x97434741e182fa))) (q (q (w 0xe261c483b6872b 0x5ea1dbc2590aa9 0x111413d417b837e 0x9ee1318618837f) (w 0x1f0a136c0fd04d9 0x111417f455584c6 0x111612b861a85ff 0x139a1c6c38d0771)) (q (w 0xe5c20a43b98c62 0x996132840a89cf 0x5ea205c25d0f51 0xe14224417b849a) (w 0xe36133838c870b 0xc4418c828b0e05 0x2d43564449858e 0x5be0b781268c33)))) (q (q (q (w 0x163230dc09d0449 0xf74299458d834e 0x1c0e01d83888d1f 0x12923d4c3ed0ef1) (w 0x111c24c47c3887a 0x149433e84f88933 0x14c42ab873a8ff3 0x14f41fa851a8e77)) (q (w 0x1fee22e854d8a9a 0x1ff629883f50a29 0x1f6e25087db09b9 0x14d2252c0370949) (w 0x3cc26547ff8a96 0x1f9409f877a9003 0x149238cc7190bd2 0xfc428b477b84c2))) (q (q (w 0x14d41f485308fcb 0x139627284d29007 0x1136279844d0a09 0x201628483ef0a15) (w 0xb923f2c7e50a75 0xfd428c42e58c16 0x13821fac7e507de 0xdf2270c4df07de)) (q (w 0xbdc17447e58cea 0x1c74151839a900f 0x197238ec2c30c2a 0x24a36ec6dd0626) (w 0xb3c2a74809863a 0x12d426c42cf8516 0x136601d858c896b 0xbaa2a7c4c104e9))))))))) (q (q (q (q (q (q (q (q (w 0x204394458d8592 0x203615186149017 0x24c04c81f100d9 0x1ecc1f58540901f) (w 0x158600685608a83 0x204607e80f70925 0x1f2626d87c909ad 0x1372409c5e709a9)) (q (w 0x13523d5c4b90f56 0x3ce26384b101e6 0x181a40ac0fb0955 0x97434646078422) (w 0x1c433e481781be 0xa1c144837c9033 0x12e408284a09037 0x1ab607886ac903b))) (q (q (w 0x14ca40fc8170a49 0x208e28a882187e2 0x1bec1cb82d90fc9 0x14541c285328df7) (w 0x1b0e06f86c28fcb 0x15063d985410a31 0x2052352c5610d49 0x208c40b47b381ee)) (q (w 0x14d240ac5250df6 0x1ff440b468f8d1e 0xd8240ac8150a4a 0xa6c339436181be) (w 0x132c07b84dc904b 0x37c06b40f78a0e 0x209e40e850681af 0x1ecc25681010985)))) (q (q (q (w 0x9643a840f381e6 0x1ece06f87fa8ea3 0xd6a1ecc03d07b1 0x20a640d831f08be) (w 0x20ae1bf810708e6 0x13ec26983f10d39 0x75c2e5482d89ea 0x46e2a9811a8b97)) (q (w 0x46c0dd866d0df9 0x1704093411b9056 0x8c40ac81d7054a 0x1f1428a45538466) (w 0x46c41584e9105f 0x154c416411b8a4a 0x160405d80c1102a 0x154e292882b06fe))) (q (q (w 0x5340c481a30941 0xe8427c85070466 0x13a4275833509d6 0x46c41481130aa6) (w 0xdfc05d80c1102a 0x205427c411b9056 0x13a62c0882e8347 0x154e11985cb0461)) (q (w 0x46c0d186af09d1 0x1604182411b86fe 0x6ec33244e98a52 0x46e08d85248b97) (w 0xf8206cc0df01b1 0x95c24343e181be 0x20a627a84fb09e6 0x154c02581b5085d))))) (q (q (q (q (w 0x30605786af0182 0x20a406083f509d1 0x30608d881506fe 0xc1208dc369105d) (w 0x30408d44e98a52 0x46e06f835e8183 0x14921afc0af0be1 0x1172060c4630182)) (q (w 0x11922f8c0df0a82 0x941c248298182 0xe4c245847502aa 0xf7412083cb079a) (w 0x13cc27e82bb089e 0xe7c2a084f509f6 0x1b1429a415582fa 0x7ec09342418a66))) (q (q (w 0x2fc0ac84370782 0x8c411782a50b22 0x1e7a05fc4110826 0x93409381350782) (w 0x55434880bf0496 0x164205fc3750812 0x2fc21a8155854a 0x7ee09887b8817f)) (q (w 0xf3615281350765 0x3042948815017e 0x145205fc37f1052 0x906060838f0482) (w 0x12e21eec2a50e3d 0x37c28384dd07b2 0x137425c80fb07b3 0x104628a80af0a0e)))) (q (q (q (w 0x8cc0f0832b01dd 0xf642a081090102 0x1454208806b01e2 0x109416d836909d6) (w 0x4cc1d7406b86a2 0x93415281270782 0x13e421283dd00d6 0x2fc120867506fa)) (q (w 0x3041bf88151052 0x98c243406b8a4a 0x2fe27a84fb09d6 0xaec1e5838f0799) (w 0x42627a84fb09fa 0x2ec11884130dc9 0x6c43c08147050a 0x4d41e683b1078e))) (q (q (w 0x2ee0848249054a 0xd0c18f807f06b5 0x14a435141098d22 0xa94084830306ea) (w 0x15c2120c0df1036 0x92412082310826 0xa940848815017e 0xdfc40d80bb1036)) (q (w 0x149440a80c100d6 0x13ea035c06b08c2 0x2ee1ba84f50d86 0x117205fc2170fe9) (w 0x1a6c06f85410c62 0xdfc40a80bb1052 0x1aa418180c10a52 0x149403583990cea)))))) (q (q (q (q (q (w 0x150436d850280d7 0x1a743e440bb81be 0x13e42a086270b02 0x4261bf80c1102a) (w 0x2ec08483690f89 0x1ac23080c10a52 0x6643ba406b8a4a 0xb6416685b88177)) (q (w 0xdf418c86b68183 0x3060d1806b0182 0x42606f87b508b9 0x422120c20f0839) (w 0x3041b484eb087e 0x118c084c06b0df6 0x1a6c26887fa85b7 0x1bec16d843f01be))) (q (q (w 0xdfc0d1810900d6 0x4b429e406b8182 0x1ae03585248183 0x42626181030929) (w 0x42205dc0bb04e9 0x147428f41099022 0x147c1f885448347 0xcae06f832c85b7)) (q (w 0xd8a06ec0df01b9 0x37c198432d81be 0xcce06f83328663 0xd92197c0df065d) (w 0x37c170435b81be 0xb8e06f82e285c3 0x171a1b1c0df0ad1 0x37c17d436581be)))) (q (q (q (w 0xc8e06f832285f7 0x1a3213ec0df04f9 0x37c36a436981be 0x9b606f826c86eb) (w 0x1fca1bec0df0b7d 0x2741ad40df81be 0xebe03a832e86ff 0xcc2195c3030655)) (q (w 0xc0c19743d980ea 0x1046148833287bb 0x107628886c109ad 0x169a198c2910661) (w 0x2431042bd857a 0x11d63c685e888bb 0xd8a243c07106c5 0x4dc24744c3807a))) (q (q (w 0x62c0c4805f004a 0x9cc0f180db01b2 0xfe4182405f84ea 0x78e12e8602826f) (w 0x172247c3eb0609 0x1d42065c0cb0112 0x43c07444d18486 0x14761f683e08a23)) (q (w 0xaa615682a90cf5 0xb8a156c58b05d5 0xa3c19942ed85da 0xd6e15d835a8667) (w 0x1b02162c2cd0589 0x65c275453d83a6 0x162e03a84b08ad3 0x14ca2dfc20d0815))))) (q (q (q (q (w 0x6bc2d845c787de 0x188607d86bc8b63 0x153205dc15f0175 0x1eea313c541072e) (w 0x5c02d467582b6 0x6ac3ba468d8082 0x694310469b82b2 0x77e0ef846a8c43)) (q (w 0x1e6a235c3e70609 0xde42cd469d826a 0x1a8e1f983048b37 0x8ba023c04705d1) (w 0x10f435146b782c6 0x15f61fb857c8d7b 0xc121bbc3770709 0x83c27943858ba6))) (q (q (w 0xa43b646c18a02 0x16042e183048d87 0xfbc221861e8b03 0xd1c1ec43918722) (w 0xf6630184ea868f 0x1542221c2cb0de9 0x4ec2bd45c38586 0x18ca30fc15f0326)) (q (w 0xacc32a4633841a 0x3b204ac091012a 0x6bc09342b381e2 0x19562768304835f) (w 0x12e426e80fb0a0d 0x17262e485308d8b 0x141a36ac2cb0f05 0x1e2429a46db88a6)))) (q (q (q (w 0x1bee1f685348deb 0xf52249c2430925 0x152c3d343d582be 0x37238fc3ed0942) (w 0x65206ec0d30c62 0x1e0e009876d8506 0x141c22d82830cd9 0x1e0c283478984ae)) (q (w 0x1e523c1c45b04ae 0x1e0c156879582be 0x116c3c480ef016a 0x1e0e02882570a0e) (w 0x1e0c3c4c25d09f1 0x1e0e31685150c62 0x1e6e17582cb05d1 0xa12115c22b0ee9))) (q (q (w 0x126a3cfc1c1042e 0x42426384d501ea 0x4260ae849c81eb 0x15f224ec1190f3d) (w 0xfac176457d84c6 0xb3e16c82ce85db 0x121a143c2871049 0x3f41db448781f6)) (q (w 0x116622c87828f3f 0x6222dbc5b70f05 0xfdc306426784ce 0x12a612c84a88c1b) (w 0x17a12cc2590999 0x98c306405f84b6 0x133623c852284b7 0x10ba306c3510ded))))))) (q (q (q (q (q (q (w 0x1ec2f2442f809e 0x1bde21e85448bcb 0x1fa22f7c0b10bdd 0x16440ea8145009e) (w 0x60413247a78546 0x1b3618686cc8303 0x1e323dcc5790e49 0x17a42c9829f0fe2)) (q (w 0x15441df82e68f1b 0x12842a5823885cf 0xefe40f84f88473 0xe8a2a5c44109f1) (w 0xe8e29885370b92 0x1ad22a8c8010971 0x5cc0c946b587ca 0x14541ad85328f77))) (q (q (w 0x204c269435b8a4a 0x144c05484f48f8b 0x206427c44d789ae 0x1f2626e85250972) (w 0x1823f4c15b0ee9 0x1c41c6406183ba 0xc86190842a83bb 0x135427181a90929)) (q (w 0x7a426e47c58f8a 0x138c01e851a83d3 0x1fce21f85248a37 0x1fee11d82430989) (w 0x136a400c12d0fb1 0x2e40664811887e 0x6be0da81ae9027 0xdce1b8843306e5)))) (q (q (q (w 0xf6a12dc03304b5 0x16820b7c3d302de 0x137a042c5bb010a 0x40c25043db80f2) (w 0x14c2081c4cb0a0e 0x59c0ab419d833a 0x961118221004a 0x65a0abc6310609)) (q (w 0x11b40ab4167826a 0x13f41f384fa8867 0x2640f8809288db 0x28405184c489f7) (w 0xcfa051c4c909ee 0x132a262c3090696 0x4c15641018202 0x1172264c051032e))) (q (q (w 0x13c275445d8812 0xe961fb83a4902b 0x1d9a3e9c2450fa5 0x1d541124767848a) (w 0x74c20647558446 0x10d439b440d883e 0xc5c04943ab8756 0x10d617b8384862f)) (q (w 0x14d232ac17d0ca9 0x5e41e948198c06 0xb34331417985a2 0x1d0c29a42cd85a6) (w 0x2423442d389f2 0xc5e18e831688d3 0x196a25bc43f096d 0x100c1d6465b8246))))) (q (q (q (q (w 0xeb609a8593032a 0xa623f1c7e30d21 0x4d42c44299801e 0x5241e345898b26) (w 0x6041c34149856a 0xbdc234418184ea 0x206e0408522856b 0x1d3a288c07d0a21)) (q (w 0x207e2f4800b001e 0xba2412c79b0519 0xa7c412482988aa 0x95e12b8506904b) (w 0xe6a05bc081016d 0x6e42cb87bb0ece 0x4d42cbc15f0c56 0x13e4318804b0af6))) (q (q (w 0x18ae316825704ba 0x11fc08d80630659 0x16dc22c8169006a 0x1a3c25082bb089e) (w 0x5f412e843f0a66 0x42c2ed862b0c5a 0x1e0c08883fb06ba 0x95c318878908b6)) (q (w 0xd43bc8256806b 0x12e40a98538806b 0x57c0b9879280c7 0x46e05986b88223) (w 0x18520a9c04d016d 0x44c06541698022 0x3c004857a8197 0xaee31282e88227)))) (q (q (q (w 0xcb60a2813b0761 0x58a1aec1350f31 0xfac25f43fb82fa 0x1bcc3b7444f8966) (w 0x17ac29b4459872e 0xbc4361879a88ff 0x17cc0bf82208b6f 0x11ec29b417f83a6)) (q (w 0x1284381851488f7 0x17ae37a84eb0a62 0x12fa031c22700c5 0x2d41b9407580ea) (w 0x106e20d85368be7 0xebe3a48303075d 0x1afa312c57d0a61 0x51c04d462b8252))) (q (q (w 0x12f2347c149078e 0x10f428c46b9887a 0xa4421e853a8a33 0x3ec248453b8a32) (w 0x3f425640fb892a 0x17b207dc0fb020a 0x109c27340fd8476 0x81c01241058dd6)) (q (w 0x14da012c13903a6 0xc3429b41398b7a 0x75e0eb8536861b 0x14da20bc4170a6d) (w 0x106429b4415882a 0xe5e1cb85368833 0xe72213c4090851 0x104c29b439d8812)))))) (q (q (q (q (q (w 0x76e20481da8827 0x14da189c4090625 0xc2c29b43098612 0xc4620483108617) (w 0xe6a18ac4090629 0x19dc29b439b8812 0x124635485368853 0x1b9a24ac6eb0a6d)) (q (w 0x157c29b44e78812 0x16f634285368abf 0x14da33bc6ed0a6d 0x1d6429b46858e7e) (w 0xd36204834c8d53 0x14da35fc75f0a6d 0x109429b41ed83da 0x1b0e3b78536884b))) (q (q (w 0x14da2cac5950a6d 0x1c3c29b46e78e42 0x151e20485468dd7 0x14da376c7150a6d) (w 0xe0429b458f8b1e 0xdbe1b785368703 0x14da369c6d30a6d 0x102427f47038e96)) (q (w 0x1c3e3f0853689ff 0x1b72167c409059d 0x102427246dd8812 0x1c56204871c89cb) (w 0x14da035c06b0a6d 0x154c29b45738ae6 0x90612085368aa7 0x11220d1c4090345)))) (q (q (q (w 0x102438644498812 0x17d62fa85368e1b 0x1cd237fc4090dfd 0x10241d1471d8812) (w 0x14b6204852c8747 0x14da2a1c4090a85 0x108c29b460d8c1a 0xdce20483728847)) (q (w 0x14da390c7d30a6d 0x1b3429b47358ece 0x131626285368d9b 0x14da39fc7e30a6d) (w 0x116429b474b8fee 0x102620485f288b3 0x14da2f9c6270a6d 0xb4c2834105820a))) (q (q (w 0x149401a882e85a7 0x14d41f583be8a6f 0x196632c87fc8c4f 0x2d4294809d06b5) (w 0xd601a852486b7 0xc123acc7e50a49 0x4d432c8257033a 0x1d7e15086788cb3)) (q (w 0x15041fa840302a9 0x1cf6201873c8ecf 0x14a43af87670609 0x95c32c81950af6) (w 0x1966025861d016a 0x2d423e871d0ca5 0xc0c1ad447d8026 0x1dd4116847d0836))))) (q (q (q (q (w 0x2d43af81350732 0x3b432c82830c3a 0x19643b6804b0102 0x1e54025808101da) (w 0x12c04080ed0cb2 0x106e2a1830486b7 0x8223ec30d058d 0xac4196808d00a6)) (q (w 0x3b40ca80150762 0x12c09a82a508e6 0x14b418240218102 0x2361f984ea80a7) (w 0x252067c0b9019d 0x1e5a04ac28b064a 0xe5c08843258582 0x12417b82ba8223))) (q (q (w 0x26e00b809a8577 0x40625c81010a0d 0xfa428a85a70a61 0x111c0f1447387d6) (w 0x169e21e850a83c7 0x7e619381f900d9 0x13f2193c781024d 0x189c28a461d87d6)) (q (w 0x194e21885388c4f 0xe7220fc41f037d 0x64048465982be 0x59e02581668033) (w 0x1964253475f82be 0x6e42f846598d3a 0x3ac05a852d08b6 0x196414180ed0226)))) (q (q (q (w 0xc122f8c04b0c76 0x1964411854304ae 0x17c627585f10ebe 0x13aa31dc7fb0ca1) (w 0x2a42f6437586ea 0x171e2e385308ca3 0xe74330830b0519 0xecc30a84690f36)) (q (w 0x23425243b38012 0x1a2c234408d89d6 0xa2400880090f36 0x1e0c2a184350622) (w 0x24234861505be 0x1edc18244358022 0xc2c30585d3094b 0x185416f8783086a))) (q (q (w 0x10d6004801108d2 0x11a4185860b08c9 0x10143364435886a 0x18ec3fd84f28cb3) (w 0x196632c84688c77 0x10d418885e106ea 0x14cc23482df0f06 0xc4600480110c2a)) (q (w 0x6e41bac4710a69 0x36c01b84eb0cda 0x1e0c26e84a100de 0x4430a853305be) (w 0x14ca188c3110012 0x5d4034860b06ea 0x1e0c18880f10fb6 0x11a43cd808305be)))))))) (q (q (q (q (q (q (q (w 0x1854175836706d6 0xc2a041c0090022 0xbdc2bc85d30836 0x185416f87830106) (w 0xecc004801108d2 0x149a041c011001e 0x11a20bac52b07d2 0xc3c14582890602)) (q (w 0x37c29843018106 0xc46231878481bf 0x1e0c32c80df09d5 0x3c23f830105be) (w 0x37e0088083062a 0x13ac01b831101b5 0x37c2d2849f0226 0xc0403782df0f06))) (q (q (w 0x442c640df8106 0x37c26e43018012 0x20c187828b0602 0x14d40ce849681bf) (w 0xbac164847f0a62 0x4400782df0f06 0xc3c14583150012 0x20e04180df056a)) (q (w 0x37e04183090f71 0x1c7a15ac07f0105 0x13ac26e8535044e 0x182c007847f01be) (w 0xcdc2b183090676 0x1eac3e443018106 0xad4180811301be 0x12b42df84d281bf)))) (q (q (q (w 0x44c23187f909aa 0xd8a180c7ab00de 0x118c2508507006e 0x178418084eb09ba) (w 0x139c03787ab0ac6 0x20c19b833b01be 0x176c05183608603 0x20c03f83008147)) (q (w 0x1fe408983d88603 0x1bc16f87830a6a 0xbdc06f84dd0a5a 0xc0604183010e4a) (w 0xc46124837f0199 0x204c27c82370ca1 0x137429285510622 0x1b1400482eb0572))) (q (q (w 0xc0c18080f1056a 0x139c18c831d0a5a 0x20c19b833b01be 0x37c004861481bf) (w 0xe1206fc0830676 0x1e0c2a1839d0bd2 0xc3406f800f05be 0x182c23442b58106)) (q (w 0xad60418307056a 0x1e0c06f84e109d2 0x1984412430185be 0xcdc2b1800f0ac2) (w 0xc1e04183010612 0xc04183839d08e9 0x37c041833b066e 0xa2c164856c8603))))) (q (q (q (q (w 0xad419b833b09ce 0x1eaa183c0df0106 0xcc156431180fe 0xc4416f878301b6) (w 0x37c15a833b00de 0xba206fc0830602 0xc2406f85790676 0x20e0048083060e)) (q (w 0xcba06fc2f7104d 0xab6181806f0e56 0xad616f878308d5 0xad4180c45f0a69) (w 0xad616187b70a66 0x14c422f84970a69 0xa2c21f82c908fe 0xad418a830f0a4a))) (q (q (w 0xca40078011055a 0x20c40d82df0f06 0x20a156c08300f6 0x20e00882ad0c86) (w 0x15da156c3b909a9 0xcf215ac3390696 0xc4c03542c98106 0xb8c3d1818a860f)) (q (w 0xc4627f830485c7 0xc12189c1e70b29 0x118c29a83e702d6 0xc5627c825d0a66) (w 0x59409486e10401 0x19e2194c4f904ba 0x176c3f2860f0022 0x27405780b50a4a)))) (q (q (q (w 0xcbc0258328865f 0x1e0c25243298c6e 0x14cc29a83e705be 0x2d429b42df88c6) (w 0x154a197c2df0c8e 0x9e429b80b50892 0xd6c19781950362 0x12c18a82df0652)) (q (w 0x9e4230861284f3 0x97422d84f884f3 0x118c29a83e7060a 0x9e629987b704f2) (w 0xf9c13c87b702ad 0x55e23185330a6a 0x1faa16fc3030821 0x1c24194c6bb0106))) (q (q (w 0x75420285e2865f 0x1c6c1724337809e 0xb961618329053e 0x1cfa19cc6f90519) (w 0xed4278433b861a 0xb0c1868692867b 0xd8e1cb87de86c3 0xe5c19486a90f19)) (q (w 0x13e027874e86cf 0x6521b5c397094d 0xb543804375836a 0x12521bfc3970cee) (w 0xece1448385861e 0x49a098c13106e9 0x57c30f86010eae 0xee6143828c86eb)))))) (q (q (q (q (q (w 0x1fba1ecc2f70e49 0x18218fc33f063e 0xe1c10182650046 0x3e426a440588f2) (w 0x3e607d84b10936 0xe5c2fa833d082d 0x8040e681290f6e 0xc343f940fb83fe)) (q (w 0x145219ec2a50686 0xcf42758263026e 0x164c1e686bf0fe2 0xd0a09bc3970dfa) (w 0x1bf415283ab0826 0x5f427683e084c7 0xeae0378574867b 0x18c21e6c18304e9))) (q (q (w 0x97427c862d06b6 0x118421885008823 0x9742088523095e 0x97408785a284bb) (w 0x18c212ec6310c5a 0x12c1ba441184f2 0x97431880b50822 0x162201ac0350c5a)) (q (w 0x44413c425d88c2 0x165a01ac463006a 0x18c401a82790096 0xe5c2c440358c5a) (w 0x95c01a878884f3 0xfd412bc305006b 0xda601a8368860b 0x1bc20ffc03503fd)))) (q (q (q (w 0xa9423f42ab8556 0x1cda208c137001e 0xfdc12b441b853e 0x10d628d83868863) (w 0x1522191c0350645 0x1ec43a2445b8a8e 0x11ae2e9825688d3 0x1e7223ac0350f65)) (q (w 0x1f5412b449b806a 0x12be01a875a894b 0x106e2a0841b0ba5 0x62a06bc03501ad) (w 0xd40c4418b806a 0x61e01a81868313 0x9d20c6c0350319 0xd41394275806a))) (q (q (w 0x9be01a826e84e7 0x36206dc03501b5 0xd410040d9806a 0x9c601a82708403) (w 0xd92101c0350405 0xd40394365806a 0x11c601a847080e7 0x153a24bc035092d)) (q (w 0xd430344e1806a 0x13a601a85aa89cf 0x1af205dc0350175 0xd411c44f1806a) (w 0x146e01a88188473 0x602293c0350c05 0xd43514181806a 0x123e01a848e8a8f))))) (q (q (q (q (w 0xb8a031c03500c5 0xd418842e3806a 0x14e01a80528623 0x3ea202c0350809) (w 0xd432a40fb806a 0xd601a83cc8a9f 0x13aa1e6c09d01ad 0x3041004563871a)) (q (w 0x153408885408adb 0x15462a884dc8b1b 0x8e2183c3070bfd 0xfc412b423987d6) (w 0x16fe3d282568b57 0x95a21ec43d04ad 0x5ac12b45d38a86 0x128424284dc8bd3))) (q (q (w 0x17fe2a58256890b 0x362301c3f904ad 0x1ed412b4607813a 0x18b60cc818a8c3f) (w 0x148a318c0410ec5 0x150412b46378aea 0x191e1cb85948c87 0xe5a328c0f10d61)) (q (w 0x1ba217fc38f05fe 0xcc0754655872e 0x68c1f5845a8cb3 0x144c1f5852a8347) (w 0x14ae0e9863488b7 0x1e1202fc1a500bd 0x13ea0d5c1ad0356 0xa320d6c07f002e)))) (q (q (q (w 0x4b4100463580d2 0x86e10d87768cef 0x7ce0f981e70831 0x14d2345c7a709d5) (w 0x13e4299846309b2 0x1a4e22e841089b3 0x1a4c298877d04f5 0x12c01984eb09b2)) (q (w 0x128405780b1016e 0x3c436f85150d56 0x128205bc0f10eca 0x2dc26580ff0d56) (w 0x74205bc4b901e2 0x88c112814f02a2 0x7460db866681ff 0x193c38c83d10325))) (q (q (w 0x14c402485b7065e 0xbec1f583e90a2a 0xc340fe41938a6a 0xa140f881f30612) (w 0x118410d8127049e 0x64c0ab81b70f26 0x1e4c27c81d108c6 0x1eac2a88157036e)) (q (w 0x8020c9c0b701e2 0xd9432381d1844e 0x137403885390422 0x13ac29a83ed016e) (w 0x49c0f384b90326 0x1edc2a341e78436 0xa140f381f18a66 0x118410d8127049e))))))) (q (q (q (q (q (q (w 0x64c27580f108c6 0x7ce3db825683cf 0x95a184c1930bb2 0x45c2a584d98f52) (w 0x14c22dbc19309d6 0xfe41fb85150c5e 0x10ec2fa819c8c8f 0x51c09e864704ae)) (q (w 0x13ac0f383090b6e 0xfb41b241478326 0x1892184c53503cf 0x1cd40a681630822) (w 0x71409381990612 0x58e0de81c109d6 0x151a0e8c1d109d5 0x744208853302d6))) (q (q (w 0x14d41f684f905f6 0x14e20e2c1c509d6 0x1c40e2821108c2 0x64c0a3816309ba) (w 0x95a0a3c4b9016e 0x51c2a841638a52 0x1f1c12b4147816e 0x2dc0a387aa8327)) (q (w 0x51e0c984ea816f 0x174165862308b9 0xd3c2b2802900ae 0x119c06e41c5803a) (w 0x105c2f9825683a3 0x188c0e283210b4a 0x159417882cb05f2 0x30c0658351069e)))) (q (q (q (w 0x2f404c8069018e 0x2fc0ec807f0122 0x70424e801d042e 0x2fe07880b70246) (w 0x30e0938027019d 0x9c068808b0ac1 0x32e05f876a818f 0xa1410a80bf024d)) (q (w 0x33e05b80f10196 0xa1c38b8379018d 0x2dc06781c5802e 0x32e07880cb050a) (w 0x204c19f831903f9 0x23c1aa8456819f 0x23e40980cf0aca 0x314183857900b9))) (q (q (w 0x22c043833f0186 0xa1410a808f00d2 0x2fc07880b700fe 0x21e05f876b0196) (w 0x22e00b845d0e2d 0x1f9c38b806b018d 0x1fd4045807f002e 0x85409381c50492)) (q (w 0x2dc04387f50492 0x1a1a043c0bf01e2 0x854033808b80fe 0x6f405f80f1024e) (w 0xcfa043c0b7010e 0x1f92047c80f1012 0x189c2e785db0f5e 0x1743a582cb0a4a))))) (q (q (q (q (w 0x15941b2802b00ae 0x1f9c28a83eb011e 0x14d4078807f002e 0xae23181bd016e) (w 0x49a05fc0490ce9 0x2dc043849d0056 0xc3405185248057 0x2fe05f84ea8147)) (q (w 0x1b9a015c02b09b9 0x1b404540c38e62 0x3c400e87710696 0x21c09380b7042e) (w 0x132c05384f8818b 0x8dc04380c5048e 0x94a053c4dd0056 0x3160db81570fd2))) (q (q (w 0x14cc09c873b0185 0x11842a585470eaa 0x27c11b816d02ee 0xfb426e84cb09f2) (w 0xac05380c509d6 0xac0438253010e 0x97c29940c38a6a 0x1b404840c58996)) (q (w 0x85c00e807f098a 0x91c09380f1016e 0x29c01580870186 0xc0c051401d88c6) (w 0x1e3c082873a8057 0x1d54112814d0056 0x14d409283ed018a 0x125c298402b89f2)))) (q (q (q (w 0x13ac0ab807f026e 0x14d405b801d0056 0x8fc04f846108c6 0x21c26584dd09f2) (w 0x13e404f823f0bda 0x152c04384cb09ba 0xcc2ba81e88057 0x8bc03f814d0312)) (q (w 0x21c0f5808a810f 0x5340d0408789d6 0x155c113857d0746 0x664043839b0a62) (w 0x61a043c4eb07da 0x53403f8137044e 0x21c0eb87350d6e 0x6640db84eb07da))) (q (q (w 0x91423182850a6a 0x49410a802b08c2 0x7605b80f1003a 0x4ac23780a503a1) (w 0x6240c58151029e 0x48c23181c88057 0x8541278285024a 0x2dc00e87db01e2)) (q (w 0x15d415a8328810f 0xc1c00383428117 0x13c048809506f2 0x55a027c07f050e) (w 0x34416e82d10b72 0x854043804f005e 0x3c409280b700ce 0xbe00e87db049e)))))) (q (q (q (q (q (w 0x5942b9839b02f1 0x554168802f0172 0x33406880050006 0xa1c0278091078e) (w 0x21c231846100fe 0x49410a8067049e 0x1f6c05b80f10246 0x64093402f803a)) (q (w 0xd0200cc07f0b3a 0x15940498007800e 0x34403f8019005a 0x743ed80b701e2) (w 0x94400c402d805e 0xbc00e87db005a 0x6a016c0f1016e 0x3c41bc834f00fe))) (q (q (w 0xb400e87db016e 0xb1423983648037 0x13e29a82fd00d6 0xa8416685650681) (w 0xb400d804f00fe 0x6e231801d016e 0x262016c07f016d 0xb405b80f1000e)) (q (w 0x108411e81e4800f 0xfb40158209039e 0xae26e853509f2 0x13b437a833505c5) (w 0x118c14782a50542 0x58a027c4eb003a 0x2cc1f6841302e6 0x8cc29a870d045e)))) (q (q (q (w 0x13ac056825108c6 0xbc3ed81270356 0x15dc19a406b803a 0xd0c035802b0066) (w 0x14e40348065009e 0x11842318007005a 0xa140d584eb0332 0x6c093825101e2)) (q (w 0x2dc00e87db005e 0x128401b802a809f 0x118c03287ff09ba 0x6c00e84610a72) (w 0x50c19a402b82fa 0xbb428a40658066 0x14c41d8862f051e 0x4ec03284a104f6))) (q (q (w 0x1fd429a8199028a 0xb423187db0056 0xae027801d016e 0x164c34983d10901) (w 0x52c0c8819501c6 0x118c0ab812f0fb6 0x2241a7802d08c2 0x3c414280bd000e)) (q (w 0xac27581b10036 0x743ed80b7009e 0x10ec09b819c800f 0x146c3f484ea8037) (w 0x85c093802d0036 0x9fc05b8463005e 0x11c42994007800e 0x1e2318535000e))))) (q (q (q (q (w 0x159200dc5650701 0x761c0830d06da 0x1b4015c35f077d 0x13ac3e3874b0032) (w 0x1314231860f0096 0x1c4200cc59f00fa 0xe640a385a5048e 0xa5c0b1402d8dce)) (q (w 0xb40ec8413045a 0x6409083c70762 0x19cc37284eb0f8e 0x2c006874b050e) (w 0x118c230804b0c1e 0x3c403e85110b3e 0xa1200cc0b7000e 0xc3eb809103ea))) (q (q (w 0x85423186ab0096 0x1f4078859f0032 0x51a00cc0b7000e 0x167c03e804b0c1e) (w 0x1c07884630876 0xaa003c019016e 0x145408183f90bde 0x168c2758081000e)) (q (w 0x66026803f01e2 0xae1a0871d0685 0xb602d82d700ad 0x204078801901d9) (w 0xacc01f88268033 0x660408019000e 0xada017c16509d5 0x9c14681270536)))) (q (q (q (w 0x3c435240278052 0x1b1400c80070f0a 0x1b1201fc019000e 0x9a027c019000e) (w 0x6b404c809300d2 0x13c03f8785002e 0x6400380f1007e 0x1fc00b808e804f)) (q (w 0x3c401380f301ea 0x14c2013c019000e 0x13ac0cc803304f6 0x6400387850082) (w 0x2c1a8873d0762 0x5c02c805d001a 0x3dc2b2802901e2 0x1c00c80270f0a))) (q (q (w 0x9e00c80070d8a 0xa600c80070f09 0x1c01480170d89 0x50405640298032) (w 0x14d201fc195032e 0xf8c027c53308e2 0xfc0a081c7015a 0xa342218013005a)) (q (w 0xbe414385610682 0x6b404c809300d2 0x3dc014802701e2 0x64362807f0f0a) (w 0xd442324029800e 0xa43c2834b05f2 0x9c00380190d8a 0x660c784ea800f)))))))))) (q (q (q (q (q (w 0x13aa013c4970a69 0x6ec27540298092 0xfe1068200805b 0xc3a024c3ed00bd) (w 0x15e00380f1062e 0x166028808301d9 0x176186807f0cb9 0x36a02fc4550115)) (q (w 0x118c277406580e2 0x1b61f3825680d7 0x13aa03ec69b09d5 0x1804275408782b2) (w 0x22e0fd84ea8113 0x13aa047c81104ad 0x2ec27540958b12 0x28e1ba84ea813f))) (q (q (w 0x36a052c11109d5 0x80201ac20d006a 0xda429240a78252 0x2de2ae8524815b) (w 0x96205826b0049 0x179a05cc0330c0d 0x139412b4025804a 0x30e19185308177)) (q (w 0x31629f83ef0a89 0x31e29180b708f1 0x144a065c5c704ad 0x1b6429c40cd887e) (w 0x3461cb83ac819f 0x534071c7690e05 0x1b6429740f3844a 0x3f2088c4f70a0a)))) (q (q (q (w 0x13e428381218152 0x1e409b85228257 0x4e606b813780de 0x13e4410813b8152) (w 0x26a0a1c3bf0256 0x414033831306ae 0xecc37583bd024e 0x1b1429983970cde)) (q (w 0x1e1407b800701e2 0xfc4069812b0286 0x14941df83f909d6 0x26e01983aa80cf) (w 0x140c27a86d90a3d 0x19f404d82608257 0xcc403808c8137 0x5163978522811b))) (q (q (w 0x20a2095c0670255 0x191434f4147853e 0xca40a382ef0aca 0x4ae09584f90a0e) (w 0x444095814509f1 0x4ae34187848223 0x444033851501a6 0x4460dd82ba80cf)) (q (w 0x51627a848f09f9 0x51e28a848f0a69 0x5120a8c45b04ad 0x544033852d0242) (w 0x13e2090c52d00ce 0x149409080c70136 0x13e42d7853c8137 0x26c090c0070a46))))) (q (q (q (q (w 0x54624785028137 0x17c06341598a5a 0x13cc282852b0962 0x107c291405f82b2) (w 0x143c286805f000e 0x19c04d850509e6 0x160c09b80fa80bf 0x95c09c85408137)) (q (w 0x34c0a184d70fda 0x95a063c06700be 0x116c297820f0136 0x26e02f8067018e) (w 0x4ea063c46d04ad 0x31a09cc4f900be 0x31e09c858300ce 0xcc03780790c6d))) (q (q (w 0x14ca09cc2610cfa 0x4e404d413b80da 0x54204dc525018e 0x19c04d850d089a) (w 0x26c28284f30272 0x31e03386268137 0x17d437c86350d1d 0x99409486c3072e)) (q (w 0x1e406e80330ab2 0x1b143c280b70b5e 0x34c07b80f100ce 0x1c29180c700be) (w 0x4ec29a405f8136 0x19c02f85830137 0x19e06784f880bf 0x1b1a063c0d109d5)))) (q (q (q (w 0x1b1c27540cf8586 0x4e6033850681a3 0x4e209dc30b0ca9 0xa742ee41218242) (w 0x1bcc09d828d05f2 0x119400b839708b2 0x34c3c286c500be 0x12202fc1210272)) (q (w 0x172c275404983d2 0x12606980488243 0x16aa0a1c27d09f1 0x13e429985150896) (w 0x1b429a415180be 0x56636c84f880db 0x1e1408885d90285 0x112c03680d30a66))) (q (w 0x54403384f90a66 0x14c2033c50700be 0x104275406d804e 0x1594325828c8083) (w 0x287 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224854087557147),(3,1761313),(12,792727004046802990),(13,8080642290365123182706),(14,8744743097464490475634),(16,127008022847647),(18,302092130113949217705043427350),(19,16107126887),(20,113809185431598),(21,981902929555538035),(22,132503030603822),(23,1053944578527313966),(24,53199082463666751791022216),(26,33550089782722318592843798),(28,391856600438267921),(31,35736678244374),(32,9731956782),(35,936862535235395729),(36,7600567500863510413343),(39,1966314),(41,14630674542),(43,8043730759781446647841),(44,950373332574011551),(46,986406529786912882),(47,9150643533478849101855),(48,4206118888923669422090),(49,1117019161626337327),(50,17594266624014),(51,1117019714067316767),(53,128655813886063),(54,16108011642),(57,391830761847857166),(58,1080947480969535511),(62,106115422855214),(65,14161666199),(66,8006819269330750095513),(67,102815948431406),(68,842268248410013742),(69,1121523314097201198),(70,596757828733844603215032868879),(71,119857371529246),(74,1117024664487215150),(77,16108044410),(79,8670811923511693918240),(81,1058448727105191982),(82,8855495628299160141870),(83,11207639062),(85,222657212014619),(86,1785966),(91,119859249930267),(92,85221747982367),(93,837756399827927070),(95,1058459723496562734),(96,1080990361922691111),(97,15435980907),(98,1117021365884354671),(99,1085496718315634734),(100,7121285486748886106257),(101,15705358458),(102,119860592861262),(103,1058472920723611823),(104,127007486197806),(107,17594266632214),(108,17594266632206),(109,17594266599438),(110,17044175241230),(111,8892272009662463934497),(112,132505044328607),(113,71032915316054894205812850),(114,1121528813870399654),(121,39050758172415139117186205954272092186),(122,864778000343892001),(123,105563720744993),(124,864778000075456545),(125,8522949771336083767318),(126,63226281156634),(127,4501275802401520287770),(128,105563586494497),(129,105563586428961),(130,9150643533480057020530),(132,1085496717980688557),(136,132505044115601),(137,129205167054999),(139,7121285486749087408273),(141,986394433817034909),(143,222104838832168),(144,132506654482478),(149,8892371088854266134561),(152,1085494515534733454),(155,1058472913675739159),(156,136352328269856),(157,8671010166568230797426),(161,7933054828629254676630),(162,1080977172749828154),(163,16107815034),(164,136355549880457),(169,8043748803869656170655),(170,127558852731055),(171,15705055407),(172,102262702088224),(177,15705260142),(178,1053944579131490446),(179,127005338452127),(180,1058466322848080014),(181,15704998011),(183,1058470170803470504),(186,1080990369036755034),(189,8892389092256384262289),(191,36876480519631560019157039),(192,391848905467494431),(196,495422350444281870),(197,495422350444249102),(198,495421800352890894),(201,131955220758575),(206,1884283),(208,129207784317098),(209,9150666037728056860783),(213,797233352923136033),(215,132503232192687),(223,522480784801194043),(234,127007485984943),(235,102816485367922),(237,12081062003),(238,355810211233259545),(239,34456636623030742931537938),(240,1080969473349263407),(241,63229502382127),(243,7718445103),(244,113260301246479),(246,1017933926738903154),(247,102816753819818),(248,1916975),(249,1917038),(251,136355885252797),(252,16442949781),(255,3758506006),(256,3758407702),(257,3355754518),(265,127007553347743),(268,136352328261805),(269,9150454350406313246865),(272,549472143847866410),(273,549472143847866394),(274,549472143847800858),(275,15435423783),(277,851283145722814619),(284,6420115518124974268454),(288,36574212396444478840774694),(298,35738087784496),(299,999534),(300,8855139752660340957216),(301,78621993984042),(302,1080990919330111663),(305,8855477605104021061746),(306,47832514215967),(307,4058499894839557218318),(308,119311440551993),(310,292759816382890001),(311,35738154893360),(312,35738154893344),(313,35738154827808),(314,35737886392352),(316,9150666053678626365554),(323,14430052505),(330,1121523315976560841),(332,15503999127),(339,986402131404865678),(340,1058466323519627465),(341,1040449724912812182),(342,9150449838553838125086),(350,8523382168583667310797),(355,1053962723422486682),(356,972895730905170071),(359,1067473522573025395),(361,1080969476167819296),(365,1117021364273741935),(367,950316152063123478),(368,495439944778072078),(370,8892389116448727556303),(371,1067469673812541582),(380,132505379938449),(381,7718420539),(383,8671010170958089216059),(384,2039920),(386,128658297176186),(388,16107069487),(389,120410819158130),(390,120410953375858),(392,12483190894),(394,15705055418),(397,1103511116020621519),(399,9150580474289180573846),(402,8670960626971792859293),(403,1049437680969285774),(404,127008090284239),(405,116004383023174),(406,127006882013353),(407,1121523315238363340),(408,463919145969901590),(409,109407246106646),(410,927828394320977935),(411,132506654990511),(412,1040455772965273766),(413,1117016967100424306),(414,1080990362593927215),(419,66526292525081),(422,9187460451637516640371),(425,136903761952921),(426,14832836817),(428,119311374590104),(429,118210050777247),(430,1058472918575866001),(432,1058466323385409650),(433,71032915284523648158122098),(434,942190),(435,1058472920455176306),(436,901211),(437,1058472919918043250),(439,986406526230118514),(441,986405979695562867),(443,481935193209544730),(444,121510733349021),(446,4501523518525920698394),(447,72544220187038820416839794),(448,986407080079573106),(449,4501523517975896342554),(450,74962071826273027374088306),(451,47830903545870),(452,463918595744325646),(453,508942495779250208),(454,355810211233259542),(456,914324740318781543),(458,50031738896413),(459,129208120270962),(461,15436898419),(462,15705333875),(464,128656685785135),(466,1022373744959938598),(470,132506655146159),(471,9150548946888872878105),(475,292764765259038737),(476,118211728736409),(479,14631256174),(485,62129588420682),(486,85214298890262),(487,4442229025608296464807049447227434),(490,1062978719843836079),(492,132505581248657),(493,1035914782559625239),(494,116004383023126),(496,67077591801903),(506,128658297176175),(509,128654404575279),(514,34457595853715428197261334),(516,8080637785668265959539),(518,4464630040823862059067),(520,129208120172658),(521,124808731189362),(522,134155586912370),(523,134155586650226),(524,134154512908402),(525,74962256307228961599578223),(526,7896134291937579958322),(529,1121520566325100658),(530,1121520564580032626),(531,134704402956403),(532,1017933926604423282),(534,34156212980569307139530766),(535,113811266068649),(536,8188125231),(537,128653464551454),(538,594273484366368263636470988831),(542,901227),(546,66524815949856),(548,8634062632476034154611),(551,1080977170468036632),(553,10469515325),(564,71032472508593539897360415),(565,131957100691578),(570,131956832059514),(571,1080977170870689822),(572,47830903545882),(573,1017933926738837618),(574,8634062633025789968498),(575,1058472919313989746),(577,1080977173152391232),(578,711647911800594464),(579,35736208482318),(580,56628607336495),(582,1053945129088696474),(584,1117016966630621298),(585,702640711069573136),(586,9150643533480191475826),(587,8188207207),(588,837748703783444496),(589,544992185599516697),(591,119856432111632),(594,131956025983086),(595,127008761307311),(596,9150233614644433772576),(599,66524816048160),(602,117658348617751),(603,119856968982552),(608,136349642924089),(609,2914878323462559227926),(610,968391028141899890),(612,8634058125026035843231),(614,117649891909658),(615,1116978473857392668),(616,508942495175147549),(620,12953010223),(624,1116976274834063392),(627,8523413684429370105878),(628,508933149326360590),(630,131956831797359),(631,131957100232815),(632,876591),(637,7969808679346279465096),(639,12483256435),(652,128656685883470),(653,16107126831),(654,67077793128495),(656,981902372550991895),(659,8188207151),(660,15705260155),(661,544998780790104089),(662,14630740083),(667,15705260238),(669,8634112167668318134343),(672,131957100494959),(673,15704481907),(675,8188157999),(677,1523835),(678,131956832059503),(679,131956831371311),(680,86871888822305),(681,6936818041063652671602),(682,544997681681260576),(684,1058459725644046478),(685,1058459725644292241),(687,1058473471284658290),(689,783669768019501078),(690,119311441690777),(691,8855495625550381531290),(692,93469629595694),(693,66524815966246),(694,8855473044871289626646),(695,1058466873409683663),(696,9150666051479267770566),(698,1040449725315334286),(700,116562259992721),(701,1058448728514674830),(703,7969822193993922060424),(704,8855491103257109938206),(706,131956831281259),(707,7600923336362504347663),(709,864774697177841687),(710,8855364999719905280111),(711,8670956121171934175346),(712,127558852591791),(713,15503999119),(714,1117016964818419826),(715,8671005648673207345294),(716,12483764403),(717,8670956116774760177821),(718,106115288629401),(720,932341340871843994),(722,14631256187),(723,128655746359360),(724,87971601784878),(726,16643530809),(727,16644571193),(728,132503701938349),(729,932341891634380959),(730,986391133402873998),(733,932341340804694166),(734,124259109585010),(735,128658296487983),(736,1085494517078286505),(737,1058466322848489614),(738,1053955573106466846),(739,15705358447),(740,128658296430691),(742,116560246309013),(744,4058499894839288782862),(745,15704416366),(746,1080978823158759568),(747,15704383535),(748,15704899695),(749,14631010397),(751,131957301846188),(752,131955691233424),(753,127007553347726),(754,96217939001497),(756,15704997998),(757,8855473096556255772759),(760,1040434328931033134),(761,1080988718964031599),(763,842274846889312426),(764,1116979576859156510),(765,10671562897),(766,8670956117324985655441),(767,1523822),(769,8187928623),(770,36876296263881447094837295),(772,990912328639144095),(773,132505379938511),(774,1121516718168154226),(775,113810192195734),(776,118211392823438),(777,136350247673913),(778,1058466322848465038),(779,9150634525731381903510),(780,120409073909919),(781,698125016478736426),(782,1080966172600033338),(783,126457662619695),(784,508942495175139353),(785,986403230916870298),(788,986391685037899935),(789,91813180751894),(790,797197610338533390),(792,132502896558225),(793,35737483599897),(796,96218677321870),(797,105565599793213),(798,127008761053359),(799,8670987648019868377263),(800,10201260055),(801,131957100494970),(802,136352327991353),(804,113810661957786),(806,788217906391629969),(808,113810125037601),(809,136347160076313),(810,1058472920119459954),(811,936862535503962271),(812,87971601793039),(813,1080969475833340048),(815,91819959640206),(816,127007620407462),(817,13960339658),(818,127005405601937),(819,96768768680081),(820,932356186829086879),(821,1080993118353580239),(822,11812593815),(824,1035911480333361176),(827,56628607311894),(828,8634058125027579388063),(829,1058466322915647686),(830,409860003831472150),(831,1085496716705767622),(832,1040449725517127830),(834,74962256311735308865028210),(836,15571149026),(837,1117024664487059502),(838,7674638264415596781713),(840,14497276114),(842,66528238821401),(843,109412078534798),(844,549474892626935850),(846,127007485976746),(847,35738087784480),(848,1085496717511073962),(851,1058466873409683661),(854,10671570977),(855,102815075917981),(856,113810192195737),(857,113810125070489),(858,72544220164525770350887084),(860,128653062004760),(864,1116998273186873401),(865,1058472920589369458),(866,105563720712225),(868,109412145684622),(869,508942495175147545),(870,1040451924875460722),(871,1080993118353596618),(872,8855495625552529318092),(873,1017933376915914866),(874,129206643695786),(875,102265185591326),(877,12886179901),(878,981902930159517811),(881,85217989885983),(883,1117016964482875506),(885,129208187412594),(886,1121511768487010418),(887,797172872199495712),(889,1085496717980950733),(890,131955220938833),(891,136355146326136),(892,127008761258150),(893,16107036719),(895,102815746965619),(897,1058472919582457970),(898,1117024664621293736),(899,1085496717980852429),(901,117657945710681),(902,846779546363838579),(903,72544220132991775053922418),(905,65289853522526062886723734),(906,71032472508611137922777203),(908,9150666051479267893455),(912,869297544567668850),(913,129207314809039),(915,127007553347729),(916,113810125045910),(918,136354006221005),(919,409875398806208543),(921,127558852665510),(922,869297544567799922),(924,517963990832963606),(928,8375664079363223412878),(929,508942495980576800),(930,1058466322848104590),(931,1058448728716075162),(932,136353804386393),(934,869290946491195534),(936,508942496047685664),(937,8671010157771131052174),(939,102816485294234),(940,1053962173397303322),(942,1085463728873414798),(944,109413152407694),(953,1040428282691272873),(954,11812593834),(957,981817156507525134),(959,97311141617696),(962,105563720646689),(963,8707921672960638042284),(965,114363102257303),(967,1080993118353195178),(968,113811266068646),(975,292764765259030545),(976,1040437628540108969),(977,1035941169227751463),(979,1117024664487059631),(981,86871620321313),(982,96768164479022),(986,126457662529583),(987,1917051),(990,72541378640764859150745625),(991,7084261340878643396634),(992,127008761258153),(993,128652525133840),(994,72542633564358456723636254),(995,131955220668463),(997,981832551482261535),(998,65893541430338168665104416),(999,131957099815024),(1000,8154420235271450837128),(1002,131956026073200),(1004,126458467934310),(1005,86871888756769),(1006,86867257327642),(1007,8670987648569691291822),(1017,1785979),(1020,981886975495888918),(1022,15436726383),(1024,1035947769317416999),(1025,16108011631),(1026,1053968769527701568),(1029,118211392823450),(1030,1058472920723611790),(1032,119857371635742),(1034,13892706350),(1035,7382720571),(1038,83572547919905),(1039,127008761372879),(1041,15705161839),(1042,8523364152535823220878),(1043,105563317993505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1c04e80330e89 0xbdc346415188f2 0x200c3fe84eb0376 0x1b143c283bf07ee) (w 0x3c403380d30a62 0x67412b416d8272 0x13aa0bbc06702e7 0x1ff41fb82f70bfa)) (q (w 0x14c43c288030b8e 0x19c069816d02ee 0x1b3c1b840678272 0x5b60ab84ea8273) (w 0x1bc03c86cd0a45 0x55a0bbc3bf0622 0x158c0bcc46304f2 0x5aa0bbc1770622))) (q (q (w 0x14520c3c46304f2 0x20920bbc46102ee 0x18120c7c3290692 0x122c0b585330726) (w 0xa9c00087450572 0xe1c23c8033013a 0x5dc1cf817909d6 0x627c85230622)) (q (w 0xc440f683970bd1 0x19f429240018002 0x13e429180790002 0x15d4019877a832b) (w 0x40ca87f900de 0x623084f902ee 0x40bbc1570bb1 0x106a0cac52302a2)))) (q (q (q (w 0x654194839d08c6 0x2e431141ad8002 0xaa430a867b0173 0xca414f81ad0586) (w 0xe5c0bb41ad832a 0x40ca81ad03da 0x14541f5853482ef 0x6b630e84f4832b)) (q (w 0x40bb84630329 0x6ee39686c282ef 0xfb40dec4a709d5 0x20c32a41c5872e) (w 0x72637d84ea838f 0x1a020e7c4630002 0x14ac18184b900fe 0x1c641c78539081e))) (q (q (w 0x11440e987cb0a46 0x118c27c800102ee 0x5dc3e5852283a3 0x1c641cb815682ef) (w 0x13e40e881cf02ee 0x118c000819508c6 0x2c33080b88003 0x13bc16187150e46)) (q (w 0x623080008173 0x5de27586fb0621 0xe720e7c6fb00a5 0x5de0bb84a7019e) (w 0x1c291840d0a71 0x402984f90a4a 0xc420bbc46102ee 0x5de0bb81d1832a))))) (q (q (q (q (w 0x7962a483eb0a3d 0x5aa0bbc46302ed 0x118412b818706c6 0xd8c277418782ee) (w 0x5dc0c3846102f2 0xdac0ab4179877e 0x55e0bb81790392 0x13ac0bcc5470a65)) (q (w 0x87c0c6418782d6 0xa3437c81290406 0x27406a81390582 0x356003852300f2) (w 0x4a410082050afd 0x1b0c14686f9003e 0x3720c6c3970582 0x1e406980d503d2))) (q (q (w 0x1c291839709d6 0x61c0ab80010276 0x972000c3bf02ee 0x5dc00085e9072e) (w 0xa32000c157032a 0x34e1cb813b0de6 0x627c84630001 0x1d1206ac76105d5)) (q (w 0x403640dd8086 0x802000c4630882 0x8c096820300c2 0x159416481428047) (w 0x36a030c28d0526 0x13e2011c0d70046 0x1a8400d40018002 0x14432f81648037)))) (q (q (q (w 0x183c026816880db 0x1b5c2d2816b01af 0x1b403541438002 0xfb434584de80d7) (w 0x118423184e307d2 0x1b60a182570002 0x95c03680d700d5 0xe0c24840d78286)) (q (w 0x65c15c85e107a2 0x3c29186690e9a 0x3b40a9878b0022 0x168402c8051013a) (w 0x118c23084ed02ea 0x1643d381c880b3 0x1b406b814304ae 0x1b4035846308c2))) (q (q (w 0x2ea02cc14304ae 0x84275406b8002 0x118c02c81d08043 0x35e02c864280db) (w 0x3b20a1c00109b9 0xe5c0a9c2990b26 0x50c036817302af 0x15342f9815282cb)) (q (w 0x1b40b2814300b2 0x5ac06b405988c6 0x137a02cc46300b2 0xfa414184eb03aa) (w 0x138c02c806b07da 0xb5432b406b8002 0xb0c3ef83d30da2 0xd14194853080db)))))) (q (q (q (q (q (w 0x50e1a6818e81af 0xe6c06781e709d5 0x1492036c53500da 0x132c0e9806d072a) (w 0x164035810b09f2 0x1b632b84ea80d7 0xe7427784a70b09 0x1ac2a1853304ae)) (q (w 0x152c24b406b83a2 0x148a067c5350a62 0x4ec0f68495075e 0x33c1cb88170a4a) (w 0x137408784b909f2 0x13aa000c4610002 0x7140ca410b86d6 0x16429a80011006))) (q (q (w 0x1d22000c31500d6 0x118c000405981ae 0x1ae0db84ea8003 0x13aa06bc15b09d5) (w 0x4d4275415b82be 0x4be09784ea826b 0x13aa0afc59109d5 0x644275404b8096)) (q (w 0x5a60da84ea82cb 0x5820b5c1b909d5 0x5f4276416182fa 0x5de0d884ea82eb) (w 0x13aa022c04509d5 0x6cc275405180a2 0x63e0be84ee830f 0x13aa0c8c66909d5)))) (q (q (q (w 0x1d4c27541978c72 0x6ce2e084ea8363 0x13aa0dac55b09d5 0x19e427541b78e82) (w 0x7163b984ea8373 0x13aa0e4c77509d5 0x15ec27541d18c7e 0x79e2dd84ea83ab)) (q (w 0x13aa0f6c75d09d5 0x163c27541f58cda 0x7f62fb84ea83f7 0x1f7a104c17d0f0d) (w 0x5f438a421582fa 0x8fe2a984ea847b 0x13aa123c17d0919 0x55427542498cca))) (q (q (w 0x93e32684ea82ab 0x13aa128c74709d5 0x168427542538b66 0x97e1ea84ea84bb) (w 0x13aa130c69d09d5 0x5f411c422b8456 0x9ae2f284ea8473 0x13aa13cc42f09d5)) (q (w 0x6bc2754085810a 0x9ee33384ea835f 0x13aa13ec63d09d5 0x165c27542838992) (w 0xa5e1d684ea8527 0x13aa14dc79109d5 0xd7427541138226 0xa9e0be85ea853b))))) (q (q (q (q (w 0x13aa154c32709d5 0x59c27542b38b62 0xad61ad84ea82cf 0x13aa15bc33709d5) (w 0x163427541318262 0xb163d084ea8577 0x13aa0d5c1ab09d5 0x5f405c42c98c62)) (q (w 0x2360be808c8173 0x13aa06ac0d509d5 0x1c29141118222 0x6fe2fc81be82fb) (w 0x1372055c0ab023d 0x119208fc00100ce 0x131403042cb8002 0xb36000850680c3))) (q (q (w 0xb32168c14d0c35 0x96c073415982b2 0x1bc07f809d043e 0x67c096856b0402) (w 0x16a2073c20f04de 0x4c02340ff81e2 0x11428a87ad05ee 0x20743858331005a)) (q (w 0x5f400380ff0c82 0x8ec07385310a0e 0x13e428385310a96 0x47c000815901e2) (w 0x138a009c5390596 0x12c075402d8e86 0x148c1e68468808b 0x4c22f80ce81cf)))) (q (q (q (w 0x33e16180d08027 0x126208fc68b0025 0x9d40cc81a90492 0x13cc36084fd028a) (w 0x4c08f82fb0002 0x136a08fc11f032a 0x6b20a2c0cf037e 0x13fc00982570d16)) (q (w 0x11dc0a2817c8353 0x4c02f84d30176 0x6a205dc11f0002 0x1a54227414585f6) (w 0x5140f285a90346 0x3c400980bb0d16 0x137205dc11f02fa 0x47e000801300be))) (q (q (w 0x209a0a2c1590a71 0x40a280ff0242 0x2ee08f80bb0026 0x13f207fc1e30a19) (w 0xb0c1b9411f8a4e 0x5fc12a40b18162 0xbdc02341218476 0x5fe026823c808f)) (q (w 0x141c223820f0241 0x14e400080bb09f2 0x48c1e386ea8177 0x1b4c18781d90512) (w 0xe5c3e382150caa 0x31c04a41218822 0x2ec16980c7872e 0x1a220d1c0010026))))))) (q (q (q (q (q (q (w 0x34e1cb80d30776 0x2aa0d4c60b0425 0x81c1108223029e 0x16f40e6869f0416) (w 0x95c1fc851f0352 0x14bc280850f0476 0x68c06985a502b2 0x17c26e80c7072e)) (q (w 0x2ae00980bb0002 0x5261cb81490d11 0x13ec10c813d024d 0x4842ff413d8132) (w 0x48600980bb018e 0x16f432a85990e25 0x37c109414f872e 0x14540d481c7029e))) (q (q (w 0x31c078825707f2 0x6ec000805f09ba 0x34c2d280ab000e 0x17e00980bb0242) (w 0x17fc1a883290329 0x18cc25c805f0026 0x13e40e980010a0e 0x95c0bf87c68157)) (q (w 0x34e2a5811e8177 0xf5a06fc1950bfd 0x4a08fc2c302c2 0x53e0ca8121819e) (w 0x17fc0a7811f0f8d 0x17c22f83e5023f 0x6b407e8482829f 0xaf41b8809d0bfe)))) (q (q (q (w 0x47c16785df05b2 0x53c16080130002 0x141a07ec05f08be 0x43c7814d0d32) (w 0x47e27c81d30a96 0x9626d85210049 0x1f3429183c905fe 0x47c1e881670a46)) (q (w 0x13e4009854b0002 0x2a426e411f81fa 0x6c2054c5250706 0x2a402880ed0022) (w 0xae427c811f01e2 0x148c00980fd0a96 0x4c02f832f01a2 0x6b42ff40a981be))) (q (q (w 0x47e00087c481a3 0x1f34012c72f0049 0x408f80ab0a46 0x6d427c854b0792) (w 0x8920a7c0fd0152 0x214359809d0c76 0x504213843906b2 0xea43d681cb0cb6)) (q (w 0x1b541e9814d074e 0x6440da854b0002 0x144173814300da 0x13e40a782bf0516) (w 0x4c05480fd00be 0x209c359810280db 0x40da806d0f0a 0x654029406d8152))))) (q (q (q (q (w 0x73c03680de80a7 0x1b602f845f01fa 0x840da80ab023d 0x8602f8013065e) (w 0x1f12012c0250a45 0xb340368025017e 0x48401084f90792 0x94a010c0010a96)) (q (w 0xb3427c80210efe 0x3fa010c06d01ae 0x2e417d40258002 0x4c01081cf01a6) (w 0x21405d802c810b 0x840e780d3004a 0x51c02f845f0a96 0x8602f845f0a96))) (q (q (w 0x4c22f851b019d 0x117c06f805f0a96 0x18ac00c402580be 0x6ac26e802900f2) (w 0x35c0be80010f0a 0x13e40e9816709f2 0x84036801301ae 0x6422f81ce8033)) (q (w 0x14a00cc02500be 0x17c22f8019004a 0x4169810a8033 0x344010c0190026) (w 0x8ec377827c804b 0xe5c00080250a0e 0x840c980190026 0xf9410440218a96)))) (q (q (q (w 0x76418781250516 0x19ac08586550da6 0xb4409c4025872e 0xe5c09d818d0e06) (w 0x84009801901e2 0x2dc07940298a96 0x4dc166823b0052 0x426e87850d8a)) (q (w 0x1c01283970a96 0x8427c80130032 0x64009839702a6 0x17c22f802101e2) (w 0x1bc053802e8027 0x3c4009804b01da 0x86009804e8033 0x62012c19909c1))) (q (q (w 0x4442e240198b5a 0x141c00c85d70f0a 0x8400981450bae 0x600080670bfe) (w 0x2009c1350e65 0x25a000c02108be 0x134308401986a6 0xa610e80008043)) (q (w 0x352016c12f02c9 0x40ad82c3102a 0xbc0ce8474805f 0x14e37f8000805f) (w 0x202fc1d70001 0x92c0004067848a 0x2160ae800080db 0x2053c15b0001)))))) (q (q (q (q (q (w 0x2d400040a98166 0x2ce11680008157 0x2057c0af0001 0x8cc00040b5845e) (w 0x2e61188000816f 0x205dc2350001 0x8a40004087810e 0x33e1268000817f)) (q (w 0x2068c1b70001 0x109400040d38ace 0x35e314800081ab 0x206fc1d10001) (w 0x22400040f383aa 0x3f60f780008113 0x207fc6ed0001 0x7f4000410b83f6))) (q (q (w 0x4860bd8000823f 0x208bc1170001 0x8fc00040c98192 0x4de3578000825f) (w 0x209dc2470001 0x94400041418e1a 0x51630480008287 0x20a3c6190001)) (q (w 0x97c000414f8b36 0x27e04f800082a7 0x203ec07d0001 0x42400041598456) (w 0x56e39080008213 0x20aec7350001 0x46c00041618526 0x44e08980008237)))) (q (q (q (w 0x20bdc29d0001 0x1024000417f8eae 0x6461598000831b 0x20c9c2b50001) (w 0xc9400041958be2 0x29605280008347 0x20d4c37f0001 0x28c00041ab8b6a)) (q (w 0x6b601484048147 0x77a000c2bb0001 0xa401141b18052 0x2240cb81268047) (w 0x11aa044c17f0053 0x5dc13c4197805e 0x56e043815b024e 0xbe01787b7032d))) (q (q (w 0x5de23d80b308f9 0x7ca0cbc18704f5 0x12bc06241b5814e 0xbc23181b5100a) (w 0x31605c8237014e 0x141a0b4c16904f1 0x5b40dac5af04e2 0x118c2838453036f)) (q (w 0x3140dfc0a9005e 0x83c0c040c5814e 0x17242e383ce838f 0x29c0a685430a66) (w 0x73e06280b3039a 0x137428a80390941 0x65c0b481770a46 0x2cc05f81cf025e))))) (q (q (q (q (w 0xbc0538399018a 0x54c1ff81c88073 0x31601c802f0736 0x148c0a9c2730f7d) (w 0x5640cc816b0216 0x2d405d8237013a 0x17c0d781c88217 0xe401780c50216)) (q (w 0xe40df8052818b 0x5ac0a9410b818a 0x56404e85230332 0x2d405d847b046e) (w 0xb409340bb8732 0x42c05d805f035e 0xbc0c88039018a 0x1e1402081ec805b))) (q (q (w 0x29c05dc4630073 0xb7c16340c5805e 0x137403c81110a2a 0x3dc3c285310152) (w 0xb40be80c508c6 0x117c017402d805e 0x2054014402d805a 0x29c29b402982fe)) (q (w 0x3164018172805f 0x29c08980fd0121 0x1494401836881fb 0x27c283410b805a) (w 0xe6c06f409f8b5e 0x117c231809e81bf 0x29c23180390216 0x14a406540398216)))) (q (q (q (w 0xb601c802d013f 0xe605580a700a5 0x8dc0c6839101ad 0xe42988533036e) (w 0x1122065c02d0326 0xe406580f104ba 0xe601681930156 0x29c06f81a104a5)) (q (w 0x111428340cb8736 0x1b240dc40df8a72 0x30c299410b80a2 0xe601680390196) (w 0x92051c04b0145 0x56c28381f504d6 0xe4055802903ce 0x9ac3a44025805a))) (q (q (w 0xc12014c0ab0326 0xb405580a3004a 0x124429d832a8187 0x148c21480c30052) (w 0x2ac05183990326 0x96012802d0072 0x2ac01280f10089 0x9dc2834025805a)) (q (w 0x183c30981610db6 0x66405780510226 0x29c01680a30392 0x11621f852e8053) (w 0x28e29287fd06d1 0x1b4a014c0250052 0x440f383990166 0xa414181b90326)))))))) (q (q (q (q (q (q (q (w 0xe60168039004a 0xe41fa802502c5 0x44c08540298052 0x12e201cc05101da) (w 0x145414883470b52 0x3c429885390072 0x64c29180250052 0x117c0624025805a)) (q (w 0x7dc20b4025804a 0x140794029817e 0x61c07c40038006 0x33c08f81270122) (w 0x16078806d017a 0xb60438197024d 0x140c2828377098d 0x1a2c01240398a16))) (q (q (w 0x2462a081f280a3 0x9205ec14300a2 0x30e053839d037a 0x3161ce80950049) (w 0x29c0b640cb814e 0x30e0618642819f 0x98c152832d03e9 0x141c2d7818081db)) (q (w 0x1e1429485230b02 0xb420982c701da 0x17c097868b012a 0x29c05f80cf0196) (w 0x14c04ac0bd004a 0x28605085048197 0x5c4067c13502c9 0x2de0128095016e)))) (q (q (q (w 0x2240e2800d0659 0x2f402f80b7024e 0x22604a80250196 0xe204ac2db04ad) (w 0xe626a84c70142 0x224050c39d052d 0x2de02980a7004a 0x2f604482b70049)) (q (w 0x344201833302bd 0xab403c83870066 0x148c23180b9046e 0x4c400681b28197) (w 0xc2c065802881db 0x94163847d0606 0x2e405380bd0112 0x3b40934029816e))) (q (q (w 0xe425780948197 0xe403680ca8073 0x1edc05c82370052 0x29c044802508c6) (w 0x4ba014c0bd010e 0xe601280bf01da 0x3dc3c2806d0059 0x118c01c80b90052)) (q (w 0x33a014c089016e 0x224014817f035e 0x1edc0614029804a 0x29c050402d814e) (w 0x14201cc025005a 0x95a028c025056e 0xe402880018002 0x95a01cc0a70f6e))))) (q (q (q (q (w 0x1372028c7b71046 0x100c068803301b2 0xa404e829702aa 0x1f72044c0250072) (w 0x2242918029013a 0x118c16487848113 0x9404481350072 0x57c19683c68073)) (q (w 0x22608981350556 0x3404484cd09b9 0x940e481350ad2 0x22601c8029013a) (w 0x19e03e8067024d 0xe401282610c85 0x57a044c0890a86 0x4d42b4800d0806))) (q (q (w 0xe404480958392 0x176c1be4089804a 0x3f2050c52d0a4a 0x1ac0f587ab0006) (w 0x47c0338285016a 0x94162807d024e 0x140a0406781e2 0x5ec08980030cb6)) (q (w 0xe03380250392 0x19c001817b01e9 0x22401c8029004a 0xe404480bb018a) (w 0x57403e81268007 0xe42328025058a 0x25401240038006 0x502001c0390006)))) (q (q (q (w 0x11840e5865b02e2 0x594020800d0116 0xc01681350ad2 0x1edc0004005804a) (w 0x14052804e801b 0x15432d4005804a 0xa6c2f18083002a 0x409a82a3102a)) (q (w 0xc22f8004802b 0x404181e68007 0x9404381668003 0x1a2c00640058006) (w 0xc0128195014a 0xc0ca8024801b 0x22c02586968053 0xc012800d024e))) (q (q (w 0x93c081402d810e 0x1edc000403981e2 0x294006802d01fe 0x59c00180250052) (w 0xba000c003004a 0x2ac00282a90026 0xc000804b004a 0x1400a80fe800b)) (q (w 0x2ac052852908c2 0x3400180010052 0xc0128167004a 0x9404380ca8003) (w 0x9400181670002 0x4bc11b81b4800b 0x117c23180050246 0x1b401c80010052)))))) (q (q (q (q (q (w 0xc0148463025e 0x1600281230002 0x2bc2ed82b70eb1 0x31c002809d0156) (w 0x94000802908be 0xfdc29840018006 0xe21d82570002 0x1452002c38d0001)) (q (w 0x36000836507f2 0x1b72009c3090001 0x1bc03c852305ca 0xc006801301b6) (w 0x60c22f80de802b 0x4c000801506ca 0x174a00ac01308c6 0x137400a80010bae))) (q (q (w 0x960248506802b 0x32014c51b0001 0xc00a80130256 0xaa001c01308c6) (w 0x5605582a50102 0x14c0ed812507f5 0x1344255402b8276 0xb612c820d097e)) (q (w 0x62411b814d01ad 0x89c01f402f8ea2 0x1ce429240398972 0x1bc32480e500b2) (w 0x1ca403d880b0a46 0x14c05883d10a62 0x11c175811d0056 0x202c075807b0022)))) (q (q (q (w 0x4c001804d0e52 0x34000836507ee 0x5405085228027 0x4c05780ab013a) (w 0x41fb85310006 0x8e428a401386ca 0x3200ac2270a6a 0x1ac2015c0030042)) (q (w 0x11843294041821e 0xac02085230972 0xe0098003001a 0x361db849304e1) (w 0x12c426a81dd0a05 0x148c1c584348027 0x12610684b28057 0x4283802b000a))) (q (q (w 0xc20884b509ba 0x141a025c45f0d8a 0x1baa015c6c50056 0x414027c127077a) (w 0xac1ee83970212 0x402586450e92 0x104425a852309ba 0xe2c009402b8006)) (q (w 0x12e29a86c50002 0x12da029c2690701 0x140378053041a 0x43da82570006) (w 0x83425640538092 0x12c283805300ab 0x4a025c6c50056 0x1c425c40138d8a))))) (q (q (q (q (w 0x802029c0010986 0x14c25987a300e2 0x95a029c4dd0002 0x117c2604059896e) (w 0x4c362804b00a6 0x145a025c0010056 0xc26180538046 0x19dc26f40678002)) (q (w 0x152033c00100ce 0x12d40338049000a 0x436280130096 0xe2c29a40138056) (w 0x12628c82568057 0x8a009c01300a1 0x10f4285404b80e2 0x19e00083a100ab))) (q (q (w 0xdba035c0030821 0x1ab2036c0ab0102 0x206080807d815e 0x142c043c4f10001) (w 0x43e380ac8113 0x22e001801300da 0x21414687c1024d 0x34c06a84290582)) (q (w 0x25600183970272 0x141c35686cb0971 0x27600980ab0002 0x12fc01fc0c1007d) (w 0x141c000806f013a 0xbe0d2802e813b 0xcc00080f10f8e 0x28605580e90356)))) (q (q (q (w 0x28425f8075007d 0x148c2838001013a 0x22c05580950026 0xf04375403f8026) (w 0xe5c06a8085024e 0x141a042c39701c6 0x21432080010072 0xc0458523007e)) (q (w 0x141c003802a8073 0xae01c86450002 0x3bc36980b301c5 0xe5c2c982990356) (w 0x4031803f8006 0xac29180390026 0xae00087c703e6 0xfe41b4403988be))) (q (q (w 0x403685150a4a 0x1baa045c0130006 0x10a4379828d0776 0x27600183970156) (w 0x1b4c027c05f009d 0xc1cb8109013a 0x28624d8530813b 0x148c052c0630001)) (q (w 0xac01c808b013a 0x12da009c0510026 0x15b2015c7d50d96 0x51a01cc52700ea) (w 0x12c284405181e2 0x141a03ac4d50962 0x191400085350716 0xc03a80008117))))))) (q (q (q (q (q (q (w 0x9b41ec84a080eb 0xc34340806f0002 0xe5c335409d8006 0x1b2c3e783e0814f) (w 0x2c625c8001031e 0x12b2053c003014e 0x29c28340b58f7a 0x149c25f40a78026)) (q (w 0xf8436587d4816f 0x12dc05b40b98002 0x1bec05bc0010172 0x117c05380010a0e) (w 0x40a7802c814f 0x17442438670805b 0x170c17a803303c2 0x1c8c0008175005a))) (q (q (w 0x2d405385070026 0x1d2016c0010a0e 0x117c053802d0162 0x1d60538074805b) (w 0x431080230975 0x1c402c40b18006 0x14d401680b100b3 0x4053817500ea)) (q (w 0x1d4408852680eb 0x117c000802d0a6a 0xb404e808a805b 0x203203ac5070026) (w 0x22e00183970b26 0x41f080fb0ded 0x1d425a808b0006 0x141c009802d0c8a)))) (q (q (q (w 0xc1b3816280eb 0x17c09f8126813b 0xa8c369855f08fe 0x2dc05ac1090163) (w 0x58c0018013072e 0x141c0098075013a 0x12f4046806480eb 0xfcc0018367053e)) (q (w 0xd425e40658002 0x22c05a408d87e6 0x19425a808d072e 0x403a83ed0a6a) (w 0x137400185070026 0x1d6001836080cb 0x8c3ec408b8026 0x2760018001011b))) (q (q (w 0x19404580b584ae 0xc3418f856e8117 0xb4045805900de 0x58a045c0030026) (w 0x19404583990676 0x4a016c003005a 0x2341f0408b81ce 0x19404580010006)) (q (w 0xb6283802d096a 0xb400087b707c1 0x1c401a402d8a0e 0x401683f70976) (w 0x1b1426e80650a0e 0xd60098021005b 0x148c2c582a309cd 0xc009839706ce))))) (q (q (q (q (w 0x29c02a850f0962 0x100409f870480ab 0x84c151855f08fe 0x10041d840658006) (w 0x84c15186490f9e 0x14a435c80ab0d96 0x29c03280550002 0x175c12b8013005a)) (q (w 0x4c00080a700ca 0x1343a24055805a 0xac000408b8156 0x95c009802d0116) (w 0x141c02a800102ea 0x226044802b88be 0x23635c86cb0f9d 0xe410686710405))) (q (q (w 0x734291806f011a 0x2ac09d880b0e52 0xac044845f0002 0x27c009802d00aa) (w 0x148a015c02b00aa 0x4287849b0042 0xac01684b10a12 0x112010c01300aa)) (q (w 0x22c3ec84b70936 0xb400080350a46 0xe600980550056 0x22600084310a7d) (w 0xd429180a10001 0x15401580390112 0xac21884ba8057 0xae02a80010072)))) (q (q (q (w 0x11c07083790239 0x20c008808d028a 0x2ac026872901d6 0x4c01680010a52) (w 0x16fa009c02b0042 0x402a80130056 0x12ca009c02d0102 0x7a40394021871a)) (q (w 0x12d401084dd0002 0x426e84110a46 0xc02540218006 0x14c426e84b90002) (w 0xe3402940218042 0x4a015c0010006 0x77425c402d88c2 0x841d080490002))) (q (q (w 0x841d084330002 0xabc17440218002 0xa8c2c9855f0d0a 0xc2308463072e) (w 0x84403880fa806b 0x26a01cc6f70d72 0x118401a803908c6 0x137400180210026)) (q (w 0x8a023c19d0073 0x5d403a853100b2 0x84001800108c6 0x14c2010c0130072) (w 0xe400180010046 0x42df8021096a 0x2010c0470072 0x9a024c0030046)))))) (q (q (q (q (q (w 0x11c01084df08c6 0x1fca010c0130072 0xe5c2c982990356 0x1b43f940278006) (w 0x29201cc0210006 0xe42918021004e 0x2010c7b7005a 0x86010801309b2)) (q (w 0xce2013c1790001 0x49c21482c10266 0x46c054805f0e1e 0xb600183970026) (w 0xb435a828b0709 0x840038003072e 0x118c0be800100c6 0x15443d584610436))) (q (q (w 0x1f1c0f980130042 0xb600984630002 0x5f4000803500c5 0xb4010801308c2) (w 0x55a016c00103e2 0x8407880398006 0x11840314047805a 0x4c010817d0002)) (q (w 0x1440104013808e 0x14a40134021805a 0x68a009c0130042 0x1834009402186f6) (w 0x1e401540278006 0x1b8c04a402d8a46 0x11e013852309ba 0x137402380270059)))) (q (q (q (w 0x544291402788ca 0x9e26e802700ea 0x1374000858701b5 0x71c002851e808f) (w 0x1e4023807908be 0x9c035852309ba 0x6640f48266800b 0x10ac09183c5080e)) (q (w 0x2cc353841906aa 0x7400d8565029a 0x1a44143836f098a 0x4c001830d00fe) (w 0xb400087b508be 0x1626e8027000a 0xc6c1eb80b30831 0x182c1fe86230616))) (q (q (w 0x14161866305e6 0x14d2002c003004e 0x6e26e8001004a 0x7629880790091) (w 0x174409482a308fd 0x40d284510006 0x157c21b8018804b 0x20c18e82a3002e)) (q (w 0x127c2ac828d0846 0x1f540128033006e 0x21414a80130002 0x6b200cc003072e) (w 0x6412b8387030a 0x148c26e800100f2 0x14283800300d6 0x9621680008033))))) (q (q (q (q (w 0x1564030806f0045 0x940198037093e 0xc00088010fb2 0x40ba82570026) (w 0x64002801b0a6a 0x1e404e401b8a0e 0x148c000817504ae 0x23c00c80050036)) (q (w 0x14000801902ea 0x42aa80448033 0x6428380010a4e 0x141200cc535000a) (w 0x11412b401b86d2 0x6e3da801a8047 0x142428283f706d1 0x117c00c40258002))) (q (q (w 0x1e41c68514804f 0xce000806b0a46 0x424019881f0161 0x640028003072e) (w 0x4c26283b88067 0xed412040378006 0xc01b83df080e 0x131417c87d90386)) (q (w 0xc009838d00de 0x2004107879f093e 0x18b420340458002 0x185c01b800107be) (w 0x1bc26282f9008a 0x1e7c01e838d093e 0x4c0018801019a 0x43da8023041e)))) (q (q (q (w 0xf63018516806f 0xf409681b10ad5 0x9c403b819b033e 0x83c01b802b088a) (w 0xc00087b50046 0x14000801b005a 0x6e01380330032 0x1c1c33f828f0749)) (q (w 0x405a806f00c2 0x1f6422880030026 0x128a011c0011002 0x41fb826d07b2) (w 0x184150867e804f 0x4c12b802700de 0x1401280230006 0x1600d80330032))) (q (q (w 0xcc002801d0a45 0x2a404a400589ba 0x7c007813c8033 0x84214828d0df2) (w 0x3dc07880130152 0x1c0dd83970f0a 0x2b2007c003000a 0x14d400c801b87da)) (q (w 0x117c00280f70002 0x1b4a00ec4650033 0x3c0278003072e 0x1c00c801d0242) (w 0x143c2800301ee 0xfdc0f4818a800f 0x2a406e400f8002 0x2b4002878501ee))))))))) (q (q (q (q (q (w 0x141c11381a5001e 0x4003853107ee 0x16bc132400f8602 0x40038227001e) (w 0x1626e800502fa 0xa2003c3e10001 0x175c003400f8a52 0x1400087b70a0e)) (q (w 0x117c0558094800b 0x6600287f3000f 0x1ca200ec03b005d 0x14a400fc0ab00f6) (w 0x114400e87c28043 0x14642fd801d8a52 0x42d387cf0042 0x6422f80050026))) (q (q (w 0x194035803e8033 0x643db8021800a 0x84c2ea81a88033 0xe4042810d052a) (w 0x4c0018397000e 0x6404d4007800a 0x17ec0094007800e 0x9608381368047)) (q (w 0x840c7801904ad 0x4a003c001000e 0x840bc401f803e 0x400c800708be) (w 0x4dc2fd8102800f 0x14009800701e2 0x660118004800f 0x2b2010c0250025)))) (q (q (q (w 0xc0ba800500da 0x148a012c001000e 0x640008025054e 0x1fcc28e4025800e) (w 0x9404585070002 0x9404584a5000a 0x1c0008175000a 0x1c0ba8162804b)) (q (w 0x1f3a013c001004a 0x19c19e8519003a 0x9400c8027003e 0x7600380050002) (w 0x1bd41c480af0cb1 0x6429881030a2a 0x74078817d0ca2 0x1e00380050026))) (q (q (w 0x7600087b502e5 0x840068243099d 0x422f85070952 0x1e00c8007000a) (w 0x64003807d0205 0x1c1402d4005800a 0x26410b827f0dd6 0x118c0a480130232)) (q (w 0x1072003c0050006 0x5bc0e682b905c2 0x13ec10282170b2a 0x5243e380130132) (w 0x164c003833508c6 0x1400183970532 0xc2c2e6400d8002 0x25c0fc8417082a))))) (q (q (q (q (w 0x4c00181150502 0x1c37a800d000a 0x6ec0a482990b26 0x118c1cb806b08c2) (w 0x12006c003000a 0x340f8401988c2 0xac41e1400d8002 0x2c004814b0132)) (q (w 0x45c01840098026 0x167409381c10012 0x4c0028119002e 0x2e24483da8013) (w 0x7fa006c00d0039 0x1b9c10281cd0016 0xc00081250192 0x2e00280130232))) (q (q (w 0x2c00483fb02b9 0x2e04385328013 0x6ec14c8593000d 0xc1cb846100d6) (w 0x340514007800a 0xcd41c34007800e 0x148c26e80070002 0x1a424a401d80d6)) (q (w 0x3c43ed80570126 0x1ac0dd8299003a 0xc1cb84610292 0x1c00680050026) (w 0x5600a8000803b 0x127c40081a709d1 0xcd429a861f0002 0x34000801d000e)))) (q (q (q (w 0x1c2318004800f 0x8c003c00d0a6e 0x24401c8014801b 0x4c003810f001a) (w 0x1e0028463000a 0x36009800300b9 0xf2c29a4015800e 0xbd415c8571071e)) (q (w 0xa8c393804305d6 0x6400380350a66 0x1f442b7401d800a 0x15e430a830b0022) (w 0xc39180170086 0x1c00980050232 0x148c00180088023 0x400e80110732))) (q (q (w 0x2600a80050032 0x2429a801b0001 0x2424280008013 0x36003800d0a46) (w 0x140068035001d 0x343f9400f800e 0x4007817504ae 0x2c161870e801b)) (q (w 0x14001811b0152 0x2400687db000e 0x401a81f08007 0x153a004c005000e) (w 0x400180090fe6 0x1c020800508c6 0x50026 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h59 h67 h69 h91 h95 h112 h126 h128 h184
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R u27 Z1366 27) u59 59) u155 155),(R u128 Z2902 128),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R u67 Z556 67),(R u128 Z1651 128),Z3525,(R u67 Z556 67)⟩,⟨Z789,(R Z2063 u112 112),Z4063,Z789⟩,⟨Z1135,(R (R Z2379 u112 112) u126 126),Z1135,Z1135⟩⟩,⟨⟨(R Z193 u66 66),(R Z1469 u157 157),(R u62 Z2978 62),(R Z193 u66 66)⟩,⟨Z622,(R u67 Z1790 67),(R (R Z3909 u48 48) u112 112),Z622⟩,⟨(R u82 Z906 82),(R u98 Z2157 98),Z4114,(R u82 Z906 82)⟩,⟨Z1189,(R (R Z2615 u59 59) u179 179),Z1189,Z1189⟩⟩,⟨⟨(R u67 Z332 67),(R u62 Z1515 62),(R u63 (R u62 Z3128 62) 63),(R u67 Z332 67)⟩,⟨Z713,Z1886,Z3938,Z713⟩,⟨(R u82 Z1007 82),(R (R Z2221 u111 111) u123 123),Z4158,(R u82 Z1007 82)⟩,⟨Z1225,Z2682,Z1225,Z1225⟩⟩,⟨⟨(R u1 Z423 1),(R u63 Z1569 63),(R u128 (R u127 Z3297 127) 128),(R u1 Z423 1)⟩,⟨Z752,(R Z1982 u167 167),Z3976,Z752⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2299 u173 173),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1297 18),Z2783,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u27 Z1398 27),Z2912,(R u67 (R u65 Z125 65) 67)⟩,⟨Z606,(R u98 Z1736 98),Z3756,Z606⟩,⟨Z805,Z2093,Z4073,Z805⟩,⟨(R Z1153 u151 151),(R u63 Z2399 63),(R Z1153 u151 151),(R Z1153 u151 151)⟩⟩,⟨⟨Z288,Z1478,(R (R Z3016 u114 114) u126 126),Z288⟩,⟨Z634,(R u98 Z1827 98),Z3916,Z634⟩,⟨Z917,Z2170,Z4128,Z917⟩,⟨Z1202,Z2636,Z1202,Z1202⟩⟩,⟨⟨Z336,Z1529,(R u63 Z3138 63),Z336⟩,⟨Z718,(R (R Z1903 u69 69) u97 97),Z3951,Z718⟩,⟨(R u82 Z1012 82),Z2252,Z4163,(R u82 Z1012 82)⟩,⟨Z1231,Z2700,Z1231,Z1231⟩⟩,⟨⟨Z498,Z1606,Z3318,Z498⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z4019,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2309,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u82 Z1319 82),(R u63 Z2811 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u27 Z1404 27),Z2946,(R u67 (R u65 Z129 65) 67)⟩,⟨Z612,Z1763,Z3895,Z612⟩,⟨Z811,(R (R Z2114 u73 73) u97 97),Z4103,Z811⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1496 u95 95) u125 125),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z298 u66 66) u69 69)⟩,⟨Z648,(R u98 Z1839 98),Z3925,Z648⟩,⟨Z950,(R (R Z2195 u59 59) u171 171),(R (R Z4135 u48 48) u112 112),Z950⟩,⟨Z1213,(R (R Z2645 u119 119) u123 123),Z1213,Z1213⟩⟩,⟨⟨Z346,Z1540,(R u63 Z3238 63),Z346⟩,⟨Z723,(R u98 Z1938 98),Z3963,Z723⟩,⟨Z1037,Z2259,Z1037,Z1037⟩,⟨(R u27 Z1247 27),Z2745,(R u27 Z1247 27),(R u27 Z1247 27)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z1629 u64 64) u160 160),Z3328,(R u27 Z518 27)⟩,⟨Z777,Z2041,Z4030,Z777⟩,⟨(R u82 Z1113 82),(R (R Z2326 u111 111) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u82 Z1328 82),(R u63 Z2820 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R Z1442 u91 91),(R (R Z2961 u123 123) u125 125),(R u67 Z175 67)⟩,⟨Z616,Z1780,Z3902,Z616⟩,⟨Z820,(R u98 Z2148 98),Z4109,Z820⟩,⟨Z1182,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1182,Z1182⟩⟩,⟨⟨Z309,Z1503,(R Z3121 u123 123),Z309⟩,⟨(R (R Z670 u69 69) u73 73),Z1852,(R (R Z3931 u48 48) u112 112),(R (R Z670 u69 69) u73 73)⟩,⟨(R u18 Z981 18),Z2205,(R (R Z4139 u48 48) u112 112),(R u18 Z981 18)⟩,⟨Z1217,Z2678,Z1217,Z1217⟩⟩,⟨⟨Z401,(R u63 Z1562 63),(R u63 Z3245 63),Z401⟩,⟨(R Z748 u143 143),(R u98 Z1948 98),Z3970,(R Z748 u143 143)⟩,⟨Z1051,(R Z2271 u112 112),Z1051,Z1051⟩,⟨(R (R (R Z1282 u73 73) u81 81) u91 91),(R Z2751 u125 125),(R (R (R Z1282 u73 73) u81 81) u91 91),(R (R (R Z1282 u73 73) u81 81) u91 91)⟩⟩,⟨⟨(R u27 Z531 27),Z1646,Z3495,(R u27 Z531 27)⟩,⟨Z782,Z2053,(R (R Z4056 u48 48) u112 112),Z782⟩,⟨(R u82 Z1121 82),Z2362,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u82 Z1334 82),(R u63 Z2826 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u128 Z2903 128),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R Z561 u73 73) u91 91),(R u128 Z1652 128),Z3559,(R (R Z561 u73 73) u91 91)⟩,⟨Z791,Z2064,Z4067,Z791⟩,⟨Z1139,(R u63 Z2394 63),Z1139,Z1139⟩⟩,⟨⟨(R u1 Z205 1),(R Z1470 u157 157),Z2994,(R u1 Z205 1)⟩,⟨Z628,(R u67 Z1791 67),Z3912,Z628⟩,⟨(R u82 Z907 82),(R u98 Z2160 98),(R (R Z4115 u48 48) u112 112),(R u82 Z907 82)⟩,⟨Z1190,(R (R Z2616 u59 59) u179 179),Z1190,Z1190⟩⟩,⟨⟨(R u67 Z333 67),(R u62 Z1516 62),(R u63 Z3135 63),(R u67 Z333 67)⟩,⟨Z714,Z1892,Z3940,Z714⟩,⟨(R u82 Z1008 82),(R (R Z2222 u111 111) u123 123),Z4159,(R u82 Z1008 82)⟩,⟨Z1227,(R Z2694 u114 114),Z1227,Z1227⟩⟩,⟨⟨(R u1 Z424 1),(R u63 (R u27 Z1571 27) 63),(R u128 (R u127 Z3299 127) 128),(R u1 Z424 1)⟩,⟨Z755,(R Z1983 u167 167),Z3977,Z755⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2300 u173 173),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1299 18),Z2789,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u27 Z1399 27),Z2919,(R u67 (R u65 Z126 65) 67)⟩,⟨Z607,(R u98 Z1739 98),Z3774,Z607⟩,⟨Z806,Z2096,Z4074,Z806⟩,⟨(R Z1154 u151 151),(R u63 Z2401 63),(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z289,Z1481,(R (R Z3017 u114 114) u126 126),Z289⟩,⟨Z637,(R u98 Z1828 98),Z3918,Z637⟩,⟨(R u27 Z922 27),Z2183,Z4129,(R u27 Z922 27)⟩,⟨Z1210,(R (R Z2641 u119 119) u123 123),Z1210,Z1210⟩⟩,⟨⟨(R u67 Z343 67),Z1532,(R u63 Z3139 63),(R u67 Z343 67)⟩,⟨Z719,(R u98 Z1932 98),(R (R Z3952 u48 48) u112 112),Z719⟩,⟨Z1021,Z2253,Z1021,Z1021⟩,⟨Z1234,(R Z2721 u181 181),Z1234,Z1234⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1617,Z3324,(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),(R (R Z4025 u48 48) u112 112),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2320,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u82 Z1322 82),(R u63 Z2814 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1413,Z2958,(R u67 (R u65 Z130 65) 67)⟩,⟨Z613,Z1777,Z3896,Z613⟩,⟨Z814,(R (R Z2115 u73 73) u97 97),Z4104,Z814⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R (R Z1497 u95 95) u125 125),(R (R (R Z3096 u59 59) u64 64) u188 188),Z300⟩,⟨Z654,(R u98 Z1840 98),Z3928,Z654⟩,⟨(R u67 Z953 67),(R (R Z2196 u59 59) u171 171),(R (R Z4136 u48 48) u112 112),(R u67 Z953 67)⟩,⟨Z1214,(R (R Z2646 u119 119) u123 123),Z1214,Z1214⟩⟩,⟨⟨Z396,(R Z1551 u126 126),(R u63 Z3239 63),Z396⟩,⟨Z724,(R u98 Z1942 98),Z3965,Z724⟩,⟨Z1038,Z2265,Z1038,Z1038⟩,⟨(R u27 Z1248 27),(R (R Z2747 u119 119) u125 125),(R u27 Z1248 27),(R u27 Z1248 27)⟩⟩,⟨⟨Z519,(R (R Z1630 u64 64) u160 160),Z3488,Z519⟩,⟨Z778,Z2043,Z4050,Z778⟩,⟨(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u82 Z1329 82),(R u63 Z2821 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R Z1444 u91 91),(R (R Z2964 u123 123) u125 125),(R u67 Z176 67)⟩,⟨Z617,(R u67 Z1781 67),Z3903,Z617⟩,⟨(R Z828 u112 112),(R u98 Z2151 98),Z4110,(R Z828 u112 112)⟩,⟨Z1184,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1184,Z1184⟩⟩,⟨⟨Z310,(R u62 Z1504 62),(R u63 (R u62 Z3125 62) 63),Z310⟩,⟨Z701,Z1866,Z3934,Z701⟩,⟨(R u82 Z997 82),Z2211,Z4153,(R u82 Z997 82)⟩,⟨Z1218,Z2679,Z1218,Z1218⟩⟩,⟨⟨Z404,(R u63 Z1563 63),(R u63 Z3246 63),Z404⟩,⟨(R Z749 u143 143),(R u98 Z1949 98),Z3971,(R Z749 u143 143)⟩,⟨Z1053,(R Z2275 u112 112),Z1053,Z1053⟩,⟨(R (R (R Z1285 u73 73) u81 81) u91 91),(R (R Z2752 u119 119) u125 125),(R (R (R Z1285 u73 73) u81 81) u91 91),(R (R (R Z1285 u73 73) u81 81) u91 91)⟩⟩,⟨⟨(R u67 Z543 67),(R u128 Z1647 128),Z3496,(R u67 Z543 67)⟩,⟨Z783,Z2056,Z4060,Z783⟩,⟨Z1126,Z2364,Z1126,Z1126⟩,⟨Z1337,Z2859,Z1337,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1394,(R u128 Z2905 128),(R u67 (R u65 Z117 65) 67)⟩,⟨Z598,(R Z1653 u95 95),Z3560,Z598⟩,⟨Z794,Z2076,Z4069,Z794⟩,⟨Z1148,(R u63 Z2396 63),Z1148,Z1148⟩⟩,⟨⟨(R u1 Z211 1),(R Z1471 u157 157),Z2995,(R u1 Z211 1)⟩,⟨Z630,(R u67 Z1792 67),Z3913,Z630⟩,⟨(R u82 Z910 82),(R u98 Z2161 98),(R (R Z4124 u48 48) u112 112),(R u82 Z910 82)⟩,⟨Z1191,(R (R Z2620 u59 59) u179 179),Z1191,Z1191⟩⟩,⟨⟨Z334,Z1527,(R u63 Z3136 63),Z334⟩,⟨Z715,(R (R Z1900 u69 69) u97 97),Z3945,Z715⟩,⟨(R u82 Z1009 82),Z2223,Z4160,(R u82 Z1009 82)⟩,⟨Z1228,(R Z2697 u114 114),Z1228,Z1228⟩⟩,⟨⟨Z459,(R u63 (R u27 Z1572 27) 63),(R u128 (R (R Z3316 u112 112) u126 126) 128),Z459⟩,⟨Z761,(R (R Z2005 u111 111) u119 119),Z3978,Z761⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2302 u173 173),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z1311 u154 154),(R (R Z2805 u114 114) u126 126),(R Z1311 u154 154),(R Z1311 u154 154)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u27 Z1400 27),(R (R Z2935 u59 59) u185 185),(R u67 (R u65 Z127 65) 67)⟩,⟨Z609,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3854,Z609⟩,⟨Z808,Z2102,Z4075,Z808⟩,⟨(R Z1155 u151 151),(R u63 Z2402 63),(R Z1155 u151 151),(R Z1155 u151 151)⟩⟩,⟨⟨Z293,Z1490,(R (R (R Z3092 u59 59) u64 64) u188 188),Z293⟩,⟨Z638,(R u98 Z1836 98),Z3919,Z638⟩,⟨(R u27 Z935 27),(R (R Z2191 u59 59) u171 171),Z4130,(R u27 Z935 27)⟩,⟨Z1211,(R (R Z2642 u119 119) u123 123),Z1211,Z1211⟩⟩,⟨⟨(R u67 Z344 67),Z1534,(R u63 Z3140 63),(R u67 Z344 67)⟩,⟨Z720,(R u98 Z1936 98),Z3957,Z720⟩,⟨Z1023,Z2257,Z1023,Z1023⟩,⟨Z1235,(R Z2724 u181 181),Z1235,Z1235⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1623,Z3325,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z775 u95 95) u111 111),Z2021,Z4028,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2815 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1432,(R (R Z2959 u123 123) u125 125),(R u67 Z139 67)⟩,⟨Z614,Z1778,Z3897,Z614⟩,⟨Z815,(R (R Z2116 u73 73) u97 97),(R (R Z4105 u48 48) u112 112),Z815⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z304,(R (R Z1499 u95 95) u125 125),(R u128 Z3114 128),Z304⟩,⟨Z660,(R u98 Z1841 98),Z3929,Z660⟩,⟨(R u67 Z962 67),Z2198,(R (R Z4137 u48 48) u112 112),(R u67 Z962 67)⟩,⟨Z1215,Z2647,Z1215,Z1215⟩⟩,⟨⟨Z398,(R u63 Z1557 63),(R u63 Z3240 63),Z398⟩,⟨Z726,(R u98 Z1943 98),Z3966,Z726⟩,⟨(R Z1044 u17 17),Z2269,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z1260 u17 17),(R (R Z2748 u119 119) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z1631 u64 64) u160 160),Z3491,(R u27 Z522 27)⟩,⟨Z779,Z2044,Z4053,Z779⟩,⟨(R u82 Z1119 82),Z2329,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u82 Z1331 82),(R u63 Z2823 63),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨Z184,Z1447,Z2965,Z184⟩,⟨Z618,(R u67 Z1782 67),Z3906,Z618⟩,⟨(R Z829 u112 112),(R u98 Z2152 98),Z4111,(R Z829 u112 112)⟩,⟨Z1186,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1186,Z1186⟩⟩,⟨⟨Z320,(R u62 Z1507 62),(R u63 (R u62 Z3126 62) 63),Z320⟩,⟨Z703,Z1880,Z3935,Z703⟩,⟨(R u82 Z998 82),(R (R Z2217 u111 111) u123 123),Z4154,(R u82 Z998 82)⟩,⟨Z1222,Z2680,Z1222,Z1222⟩⟩,⟨⟨Z405,(R u63 (R u27 Z1566 27) 63),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z405⟩,⟨(R Z750 u143 143),(R u98 Z1950 98),(R (R Z3972 u48 48) u112 112),(R Z750 u143 143)⟩,⟨Z1058,Z2276,Z1058,Z1058⟩,⟨(R u18 Z1290 18),(R u62 Z2755 62),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z545,(R u128 Z1648 128),Z3521,Z545⟩,⟨Z785,(R Z2061 u112 112),Z4061,Z785⟩,⟨Z1129,(R (R Z2376 u112 112) u126 126),Z1129,Z1129⟩,⟨(R (R (R u27 Z1363 27) u59 59) u155 155),(R u128 Z2899 128),(R (R (R u27 Z1363 27) u59 59) u155 155),(R (R (R u27 Z1363 27) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u27 Z1395 27),(R Z2908 u119 119),(R u67 (R u65 Z118 65) 67)⟩,⟨Z605,(R u98 Z1735 98),Z3613,Z605⟩,⟨Z804,Z2091,(R (R Z4070 u48 48) u112 112),Z804⟩,⟨(R Z1151 u151 151),(R u63 Z2398 63),(R Z1151 u151 151),(R Z1151 u151 151)⟩⟩,⟨⟨Z287,(R Z1473 u157 157),Z3001,Z287⟩,⟨Z632,(R u98 Z1826 98),Z3914,Z632⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2163 98),Z4127,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1192,Z2623,Z1192,Z1192⟩⟩,⟨⟨Z335,Z1528,(R u63 Z3137 63),Z335⟩,⟨Z716,(R (R Z1901 u69 69) u97 97),Z3946,Z716⟩,⟨(R u82 Z1011 82),Z2233,Z4162,(R u82 Z1011 82)⟩,⟨Z1230,(R Z2699 u114 114),Z1230,Z1230⟩⟩,⟨⟨Z497,(R u63 Z1573 63),Z3317,Z497⟩,⟨(R Z772 u111 111),(R (R Z2008 u111 111) u119 119),Z3979,(R Z772 u111 111)⟩,⟨(R u18 Z1077 18),Z2307,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u82 Z1316 82),(R u63 Z2808 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u27 Z1401 27),(R (R Z2938 u59 59) u185 185),(R u67 (R u65 Z128 65) 67)⟩,⟨Z611,Z1746,Z3866,Z611⟩,⟨Z809,(R (R Z2112 u73 73) u97 97),Z4077,Z809⟩,⟨(R Z1176 u95 95),Z2488,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1495 u95 95) u125 125),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z296 u66 66) u69 69)⟩,⟨Z647,(R u98 Z1837 98),Z3924,Z647⟩,⟨(R u67 Z949 67),(R (R Z2193 u59 59) u171 171),Z4131,(R u67 Z949 67)⟩,⟨Z1212,(R Z2644 u123 123),Z1212,Z1212⟩⟩,⟨⟨(R u67 Z345 67),Z1538,(R (R (R u62 Z3201 62) u64 64) u190 190),(R u67 Z345 67)⟩,⟨Z721,(R u98 Z1937 98),Z3959,Z721⟩,⟨Z1025,Z2258,Z1025,Z1025⟩,⟨(R u27 Z1236 27),(R Z2726 u181 181),(R u27 Z1236 27),(R u27 Z1236 27)⟩⟩,⟨⟨Z512,(R (R Z1628 u64 64) u160 160),Z3327,Z512⟩,⟨(R (R Z776 u95 95) u111 111),Z2040,Z4029,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R (R Z2325 u111 111) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u82 Z1325 82),(R u63 Z2817 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1437,(R (R Z2960 u123 123) u125 125),(R u67 Z172 67)⟩,⟨Z615,(R u67 Z1779 67),Z3900,Z615⟩,⟨Z817,(R u98 Z2145 98),Z4108,Z817⟩,⟨(R (R Z1181 u95 95) u119 119),Z2525,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z308,Z1500,(R u128 Z3115 128),Z308⟩,⟨(R (R Z669 u69 69) u73 73),Z1850,Z3930,(R (R Z669 u69 69) u73 73)⟩,⟨(R u18 Z972 18),Z2200,(R (R Z4138 u48 48) u112 112),(R u18 Z972 18)⟩,⟨Z1216,Z2652,Z1216,Z1216⟩⟩,⟨⟨Z400,(R u63 (R u27 Z1560 27) 63),(R u63 Z3244 63),Z400⟩,⟨(R Z747 u143 143),(R u98 Z1944 98),Z3969,(R Z747 u143 143)⟩,⟨(R Z1046 u17 17),(R Z2270 u112 112),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1268,(R (R Z2750 u119 119) u125 125),Z1268,Z1268⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z1632 u64 64) u160 160),Z3493,(R u27 Z524 27)⟩,⟨Z780,Z2047,Z4055,Z780⟩,⟨(R u82 Z1120 82),(R u62 Z2339 62),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u82 Z1332 82),(R u63 Z2824 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z185,Z1464,(R u62 Z2966 62),Z185⟩,⟨Z621,Z1789,Z3908,Z621⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2154 98),Z4112,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1187,Z2594,Z1187,Z1187⟩⟩,⟨⟨(R u67 Z331 67),(R u62 Z1510 62),(R u63 (R u62 Z3127 62) 63),(R u67 Z331 67)⟩,⟨Z704,Z1881,Z3936,Z704⟩,⟨(R u82 Z1000 82),(R (R Z2219 u111 111) u123 123),Z4156,(R u82 Z1000 82)⟩,⟨Z1224,Z2681,Z1224,Z1224⟩⟩,⟨⟨(R u1 Z417 1),(R u63 Z1568 63),(R u128 (R u127 Z3295 127) 128),(R u1 Z417 1)⟩,⟨Z751,Z1958,Z3975,Z751⟩,⟨Z1064,(R Z2297 u173 173),Z1064,Z1064⟩,⟨(R u18 Z1293 18),Z2782,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u67 Z547 67),(R u128 Z1650 128),Z3524,(R u67 Z547 67)⟩,⟨Z788,(R Z2062 u112 112),Z4062,Z788⟩,⟨Z1130,(R (R Z2378 u112 112) u126 126),Z1130,Z1130⟩,⟨(R (R (R u27 Z1364 27) u59 59) u155 155),(R u128 Z2900 128),(R (R (R u27 Z1364 27) u59 59) u155 155),(R (R (R u27 Z1364 27) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
