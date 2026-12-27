import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685058197) (lf 136905641107641) (lf 9518817198302440800262)) (node (lf 954862087250813074) (lf 139101174472861) (lf 3293509) (lf 954862087250813074)) (node (lf 1400995) (lf 132505178579089) (lf 10469228572) (lf 1400995)) (node (lf 11879686315) (lf 136905372803303) (lf 12885606464) (lf 11879686315))) (node (node (lf 13355901063) (lf 31339772813337) (lf 1024121) (lf 13355901063)) (node (lf 7969822190145161576596) (lf 811075) (lf 3457383) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 66526963769431) (lf 1875998) (lf 56628540203047)) (node (lf 97318524510351) (lf 1630361895557480490) (lf 786510) (lf 97318524510351))) (node (node (lf 918828891648401546) (lf 136902151184537) (lf 3211529) (lf 918828891648401546)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 3539315) (lf 8117414157133615890572)) (node (lf 7046897705) (lf 16980353181) (lf 15436374118) (lf 7046897705)) (node (lf 106114751783057) (lf 139104127393965) (lf 16643981408) (lf 106114751783057))) (node (node (lf 114909770817679) (lf 1548349) (lf 3506479) (lf 114909770817679)) (node (lf 53328528777241) (lf 14832738507) (lf 126453501706256) (lf 53328528777241)) (node (lf 58827831861259) (lf 1876195) (lf 12214599734) (lf 58827831861259)) (node (lf 3691405331) (lf 203417436569650) (lf 136355548954736) (lf 3691405331)))) (node (node (node (lf 1204363) (lf 1396146674501828646) (lf 136905573990584) (lf 1204363)) (node (lf 30238650343447) (lf 9298010295745849426076) (lf 3490127) (lf 30238650343447)) (node (lf 1384611) (lf 14228807826) (lf 10469769244) (lf 1384611)) (node (lf 11879686285) (lf 136904835915945) (lf 126456722931776) (lf 11879686285))) (node (node (lf 110512261177481) (lf 136901614297269) (lf 991345) (lf 110512261177481)) (node (lf 32437673631771) (lf 1876169) (lf 3309929) (lf 32437673631771)) (node (lf 127005875314855) (lf 103972048137830297449857048) (lf 16912449566) (lf 127005875314855)) (node (lf 96768768655502) (lf 129758144512170) (lf 16643981390) (lf 96768768655502))) (node (node (lf 25840603766799) (lf 1531963) (lf 3408159) (lf 25840603766799)) (node (lf 1288046537603203086) (lf 15638143177) (lf 3219847) (lf 1288046537603203086)) (node (lf 15637749927) (lf 6510288929) (lf 16643981347) (lf 15637749927)) (node (lf 132504104607917) (lf 1974385) (lf 16107044965) (lf 132504104607917))) (node (node (lf 7674638247921714299016) (lf 68723570860061) (lf 3473719) (lf 7674638247921714299016)) (node (lf 53330676293657) (lf 15906611405) (lf 138548129792016) (lf 53330676293657)) (node (lf 102815948431499) (lf 1892455) (lf 138550679928886) (lf 102815948431499)) (node (lf 837769598330101922) (lf 139104933028053) (lf 837769598330101922) (lf 837769598330101922)))) (node (node (node (lf 2617319431) (lf 101717107957927) (lf 139104664527069) (lf 2617319431)) (node (lf 100615582834835) (lf 106115557105825) (lf 3490135) (lf 100615582834835)) (node (lf 1876137) (lf 14832836821) (lf 136349911810076) (lf 1876137)) (node (lf 1433647) (lf 8855486620552901755048) (lf 138551351017536) (lf 1433647))) (node (node (lf 11476787339) (lf 101717107875993) (lf 925761) (lf 11476787339)) (node (lf 12550627475) (lf 125358554317000) (lf 3506539) (lf 12550627475)) (node (lf 6715398561535624495238) (lf 1810635) (lf 12885426211) (lf 6715398561535624495238)) (node (lf 26941189333009) (lf 110016824881924623227781164) (lf 16107044950) (lf 26941189333009))) (node (node (lf 783705509597364358) (lf 1414162721943142426) (lf 3522847) (lf 783705509597364358)) (node (lf 35736342749213) (lf 58829174317131) (lf 85771570872336) (lf 35736342749213)) (node (lf 8560118009301034123400) (lf 7181492323) (lf 105564793733166) (lf 8560118009301034123400)) (node (lf 132503030800529) (lf 132507057856721) (lf 16912449637) (lf 132503030800529))) (node (node (lf 12013707411) (lf 139101174472891) (lf 3440955) (lf 12013707411)) (node (lf 106113677893777) (lf 1504245711217672206) (lf 105563317338136) (lf 106113677893777)) (node (lf 129204361715851) (lf 128108608643239) (lf 12483035194) (lf 129204361715851)) (node (lf 3825639475) (lf 1135043461982748852) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 11208302727) (lf 101167352135846) (lf 139104597410012) (lf 11208302727)) (node (lf 119307280507029) (lf 106115490054304) (lf 3375457) (lf 119307280507029)) (node (lf 1026919682631073954) (lf 14832803989) (lf 12885426206) (lf 1026919682631073954)) (node (lf 1360113478899417102) (lf 58830516477995) (lf 16107044931) (lf 1360113478899417102))) (node (node (lf 7453250302387237781643) (lf 136902151184565) (lf 3449251) (lf 7453250302387237781643)) (node (lf 121506840682637) (lf 13423403142) (lf 3482023) (lf 121506840682637)) (node (lf 3825541159) (lf 120960373571738) (lf 1335382) (lf 3825541159)) (node (lf 132503030849709) (lf 139104127639757) (lf 1876064) (lf 132503030849709))) (node (node (lf 95667109314694) (lf 103366643826858) (lf 3326245) (lf 95667109314694)) (node (lf 53328528793625) (lf 128656552321162) (lf 105562780467216) (lf 53328528793625)) (node (lf 58827831877675) (lf 827491) (lf 136351119769646) (lf 58827831877675)) (node (lf 32439284441139) (lf 132506990739664) (lf 138553901154406) (lf 32439284441139))) (node (node (lf 14161436819) (lf 106115557138589) (lf 3375425) (lf 14161436819)) (node (lf 105563922071696) (lf 62128917192783) (lf 126454038577176) (lf 105563922071696)) (node (lf 8633913990596238000266) (lf 127558852591782) (lf 136351925076026) (lf 8633913990596238000266)) (node (lf 12148170901) (lf 8121131065) (lf 12148170901) (lf 12148170901))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 136904835801273) (lf 1138823)) (node (lf 954862087519248530) (lf 139100905971869) (lf 3359055) (lf 954862087519248530)) (node (lf 1466531) (lf 132505178546321) (lf 105563585773596) (lf 1466531)) (node (lf 12684992683) (lf 132506789404873) (lf 12885688384) (lf 12684992683))) (node (node (lf 13356032135) (lf 31339772715033) (lf 1024113) (lf 13356032135)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 3506535) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 53332287348761) (lf 15435874334) (lf 100617059377319)) (node (lf 792729753094504590) (lf 130307900334251) (lf 1876046) (lf 792729753094504590))) (node (node (lf 918828892453707914) (lf 136901614182553) (lf 3293449) (lf 918828892453707914)) (node (lf 1288047087694594070) (lf 15638012103) (lf 3342709) (lf 1288047087694594070)) (node (lf 11879653543) (lf 139103053717661) (lf 15704809578) (lf 11879653543)) (node (lf 132504104607919) (lf 8855504637150434525356) (lf 16912449632) (lf 132504104607919))) (node (node (lf 97317584773261) (lf 35738222026781) (lf 3522863) (lf 97317584773261)) (node (lf 53328528777233) (lf 15906480331) (lf 128652524994576) (lf 53328528777233)) (node (lf 102816082665643) (lf 1908965) (lf 15369420854) (lf 102816082665643)) (node (lf 102816619602099) (lf 203416228479026) (lf 138554572243056) (lf 102816619602099)))) (node (node (node (lf 1335435) (lf 1396146674501828630) (lf 136904768684216) (lf 1335435)) (node (lf 47830836387863) (lf 11806208974138999439392) (lf 3539279) (lf 47830836387863)) (node (lf 1482915) (lf 5973385299) (lf 15369207836) (lf 1482915)) (node (lf 15906250925) (lf 136905372803273) (lf 128655746220096) (lf 15906250925))) (node (node (lf 900812294115631238) (lf 106115288719529) (lf 991329) (lf 900812294115631238)) (node (lf 10537361555) (lf 1745101) (lf 3391851) (lf 10537361555)) (node (lf 100617059360903) (lf 136903762026649) (lf 11678277678) (lf 100617059360903)) (node (lf 96218677297294) (lf 129758144315562) (lf 16912449614) (lf 96218677297294))) (node (node (lf 43432789811215) (lf 1414163272303001642) (lf 3440927) (lf 43432789811215)) (node (lf 1318945) (lf 14564270217) (lf 3416479) (lf 1318945)) (node (lf 12416589993) (lf 6510223393) (lf 16644333688) (lf 12416589993)) (node (lf 132503030833297) (lf 7584194665) (lf 16108003440) (lf 132503030833297))) (node (node (lf 7674638256168252850312) (lf 106115557187765) (lf 3506487) (lf 7674638256168252850312)) (node (lf 53330676293649) (lf 15906480269) (lf 85772107743256) (lf 53330676293649)) (node (lf 129205167038635) (lf 1612345848116297766) (lf 105565599039546) (lf 129205167038635)) (node (lf 819754100241744018) (lf 139104933028021) (lf 819754100241744018) (lf 819754100241744018)))) (node (node (node (lf 1543626759) (lf 101717107957911) (lf 139104664527037) (lf 1543626759)) (node (lf 100615582834823) (lf 106115288670369) (lf 3539287) (lf 100615582834823)) (node (lf 1482925) (lf 16443449557) (lf 138548935098396) (lf 1482925)) (node (lf 26941189316623) (lf 9150666052578913616040) (lf 786499) (lf 26941189316623))) (node (node (lf 13624270987) (lf 136901614297257) (lf 794689) (lf 13624270987)) (node (lf 12550627467) (lf 1630279) (lf 3539307) (lf 12550627467)) (node (lf 8486285992611741450374) (lf 1810587) (lf 12886237248) (lf 8486285992611741450374)) (node (lf 35737416622097) (lf 139104396091627) (lf 16643981398) (lf 35737416622097))) (node (node (lf 79174434898054) (lf 103916399648939) (lf 3178789) (lf 79174434898054)) (node (lf 53328528793629) (lf 15772262603) (lf 9663922192) (lf 53328528793629)) (node (lf 1400875) (lf 126459139874978) (lf 11677728814) (lf 1400875)) (node (lf 132504104607889) (lf 132507057856689) (lf 16913309820) (lf 132504104607889))) (node (node (lf 10403111059) (lf 139100906021045) (lf 3473723) (lf 10403111059)) (node (lf 106113677861009) (lf 1712209) (lf 10201186328) (lf 106113677861009)) (node (lf 129205167022219) (lf 127558852821190) (lf 15369453626) (lf 129205167022219)) (node (lf 7852204085) (lf 1117027413064843444) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 10134610055) (lf 101167352135830) (lf 139104597409980) (lf 10134610055)) (node (lf 119307817394327) (lf 106115489988768) (lf 3514795) (lf 119307817394327)) (node (lf 1368103) (lf 1540279456911376406) (lf 639006) (lf 1368103)) (node (lf 1360113478899384334) (lf 1630362445917470794) (lf 16643981379) (lf 1360113478899384334))) (node (node (lf 112710479093899) (lf 136901614280857) (lf 3482023) (lf 112710479093899)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 3391859) (lf 8117288054694580748428)) (node (lf 2751782921) (lf 1810525) (lf 786467) (lf 2751782921)) (node (lf 106114751783081) (lf 139104127639725) (lf 15435874400) (lf 106114751783081))) (node (node (lf 82209907429036952849072140) (lf 103366643826842) (lf 3408175) (lf 82209907429036952849072140)) (node (lf 35736342749201) (lf 1679437) (lf 9664315408) (lf 35736342749201)) (node (lf 32438747488267) (lf 860261) (lf 138550143057966) (lf 32438747488267)) (node (lf 3691421747) (lf 132506990739632) (lf 131957099724906) (lf 3691421747))) (node (node (lf 86321931657363) (lf 139101174472885) (lf 3522881) (lf 86321931657363)) (node (lf 352291) (lf 53331750412305) (lf 131951596797976) (lf 352291)) (node (lf 1417261) (lf 127008761233574) (lf 138550948364346) (lf 1417261)) (node (lf 16443154611) (lf 8121032761) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 136905574121688) (lf 1204359)) (node (lf 1237015) (lf 139100905906333) (lf 3440975) (lf 1237015)) (node (lf 1859747) (lf 114912656949392) (lf 10469621788) (lf 1859747)) (node (lf 15906218155) (lf 132506789404841) (lf 12885729344) (lf 15906218155))) (node (node (lf 9740205152083657170950) (lf 66524279136281) (lf 1024097) (lf 9740205152083657170950)) (node (lf 7969822190145161560200) (lf 1679561) (lf 3539303) (lf 7969822190145161560200)) (node (lf 127005338443943) (lf 66526426882073) (lf 16107044894) (lf 127005338443943)) (node (lf 96768768688294) (lf 130307900137643) (lf 15704342606) (lf 96768768688294))) (node (node (lf 1171471) (lf 7084382990303170461848) (lf 3457297) (lf 1171471)) (node (lf 1288047087694594062) (lf 14564335817) (lf 3449251) (lf 1288047087694594062)) (node (lf 12416524455) (lf 139103053652125) (lf 16107044899) (lf 12416524455)) (node (lf 132503030849681) (lf 9298226494919463764140) (lf 15436914790) (lf 132503030849681))) (node (node (lf 114910844690577) (lf 33539064504349) (lf 3408183) (lf 114910844690577)) (node (lf 35736342700049) (lf 14832771277) (lf 131951059927056) (lf 35736342700049)) (node (lf 96218878664843) (lf 1941733) (lf 131953610063926) (lf 96218878664843)) (node (lf 100617462112403) (lf 2007157) (lf 138555109113976) (lf 100617462112403)))) (node (node (node (lf 1335443) (lf 1396146674501730326) (lf 1121530463204868280) (lf 1335443)) (node (lf 47832447000599) (lf 106115557171377) (lf 3424599) (lf 47832447000599)) (node (lf 1417385) (lf 7852433491) (lf 126454307012636) (lf 1417385)) (node (lf 15906349229) (lf 136905372803241) (lf 131954281152576) (lf 15906349229))) (node (node (lf 10403029131) (lf 106115288719513) (lf 991297) (lf 10403029131)) (node (lf 10537361547) (lf 1876173) (lf 3441003) (lf 10537361547)) (node (lf 127005875364007) (lf 136903761928345) (lf 12215148598) (lf 127005875364007)) (node (lf 1450033) (lf 129207784521898) (lf 786518) (lf 1450033))) (node (node (lf 43433863553039) (lf 1414163272303001626) (lf 3473695) (lf 43433863553039)) (node (lf 18144022470681) (lf 15638012041) (lf 3383707) (lf 18144022470681)) (node (lf 15637815465) (lf 12986944727638820388896) (lf 16912449571) (lf 15637815465)) (node (lf 106114751733905) (lf 7584194609) (lf 16643981413) (lf 106114751733905))) (node (node (lf 5570224147) (lf 106115557187757) (lf 3522871) (lf 5570224147)) (node (lf 88521223381137) (lf 1504246261309063182) (lf 10200793112) (lf 88521223381137)) (node (lf 102816082649227) (lf 1612345848116068390) (lf 12482887738) (lf 102816082649227)) (node (lf 837768498751226002) (lf 136905641074869) (lf 837768498751226002) (lf 837768498751226002)))) (node (node (node (lf 4764917767) (lf 100617327796375) (lf 139104664395965) (lf 4764917767)) (node (lf 83573018345606) (lf 869298094524989600) (lf 3211609) (lf 83573018345606)) (node (lf 1876141) (lf 14564368533) (lf 1335326) (lf 1876141)) (node (lf 11142049619144025096206) (lf 1925227) (lf 1876035) (lf 11142049619144025096206))) (node (node (lf 11476885643) (lf 136901614297241) (lf 3162371) (lf 11476885643)) (node (lf 837755303000948874) (lf 56630687948871) (lf 3342701) (lf 837755303000948874)) (node (lf 8486322021408760414342) (lf 14832722075) (lf 1335363) (lf 8486322021408760414342)) (node (lf 62125695688721) (lf 132507057873101) (lf 16912449622) (lf 62125695688721))) (node (node (lf 95667176464522) (lf 103916399648923) (lf 3195173) (lf 95667176464522)) (node (lf 18144022437905) (lf 13758980235) (lf 100065222246416) (lf 18144022437905)) (node (lf 32438747504683) (lf 128658163130530) (lf 15369355310) (lf 32438747504683)) (node (lf 8855234388183685070992) (lf 132507057660081) (lf 131956831289446) (lf 8855234388183685070992))) (node (node (lf 12013723795) (lf 139100906021037) (lf 3506491) (lf 12013723795)) (node (lf 88521156264080) (lf 44535523155985) (lf 10201251864) (lf 88521156264080)) (node (lf 6862972516324592599178) (lf 127558852821158) (lf 126456320278586) (lf 6862972516324592599178)) (node (lf 12416622771) (lf 1135041811574325428) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 11208351879) (lf 101167352037526) (lf 139104597278908) (lf 11208351879)) (node (lf 119307817394325) (lf 106115221553312) (lf 3408231) (lf 119307817394325)) (node (lf 30239724216359) (lf 1540278906820018198) (lf 704542) (lf 30239724216359)) (node (lf 1360112928808026126) (lf 1630362445917470762) (lf 16912449603) (lf 1360112928808026126))) (node (node (lf 95118293082253) (lf 106115288604825) (lf 3514795) (lf 95118293082253)) (node (lf 8117414157133615939732) (lf 4899528713) (lf 3424627) (lf 8117414157133615939732)) (node (lf 3825606697) (lf 16980353237) (lf 1335392) (lf 3825606697)) (node (lf 97318524493969) (lf 139104396091597) (lf 15704342624) (lf 97318524493969))) (node (node (lf 82209907429036952849072136) (lf 103366643761306) (lf 3440943) (lf 82209907429036952849072136)) (node (lf 53328528793617) (lf 7315497035) (lf 9664462864) (lf 53328528793617)) (node (lf 58827831894059) (lf 893029) (lf 105565330604086) (lf 58827831894059)) (node (lf 32439284424723) (lf 132506990543024) (lf 136355146301546) (lf 32439284424723))) (node (node (lf 99516339658901) (lf 106115557073053) (lf 3547567) (lf 99516339658901)) (node (lf 811043) (lf 62127843434513) (lf 136349643374616) (lf 811043)) (node (lf 3288703019) (lf 1908841) (lf 12885450816) (lf 3288703019)) (node (lf 12685090997) (lf 136905641238745) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 1335431) (lf 1499191) (lf 136905574121656) (lf 1335431)) (node (lf 30238247673875) (lf 7084401006900703232156) (lf 3457359) (lf 30238247673875)) (node (lf 10773348927599370633250) (lf 1728595) (lf 10469687324) (lf 10773348927599370633250)) (node (lf 12685025453) (lf 136904835915977) (lf 15369502784) (lf 12685025453))) (node (node (lf 110511187435657) (lf 106115288719541) (lf 1024065) (lf 110511187435657)) (node (lf 1269787) (lf 1745097) (lf 3211625) (lf 1269787)) (node (lf 100616656707719) (lf 66526963769369) (lf 16643981342) (lf 100616656707719)) (node (lf 96768768688270) (lf 129758144512202) (lf 16107044942) (lf 96768768688270))) (node (node (lf 25839664226315) (lf 9150418326558640242840) (lf 3359007) (lf 25839664226315)) (node (lf 1288047087694561294) (lf 15638077641) (lf 3187075) (lf 1288047087694561294)) (node (lf 11342766217) (lf 6510288977) (lf 16107462768) (lf 11342766217)) (node (lf 106114751766673) (lf 9298240007367613317292) (lf 15705350250) (lf 106114751766673))) (node (node (lf 7674566190327676371080) (lf 33539064438813) (lf 3424567) (lf 7674566190327676371080)) (node (lf 53328528744465) (lf 15906513101) (lf 136349106503696) (lf 53328528744465)) (node (lf 129204361732267) (lf 2007269) (lf 136351656640566) (lf 129204361732267)) (node (lf 102816619585683) (lf 112434676557187076642734132) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 89070240874630) (lf 1396146124410372118) (lf 2072701) (lf 89070240874630)) (node (lf 47832447049751) (lf 106115557171361) (lf 3473751) (lf 47832447049751)) (node (lf 1482921) (lf 16443416787) (lf 131951865233436) (lf 1482921)) (node (lf 8707709976289488486540) (lf 136904835670185) (lf 136352327729216) (lf 8707709976289488486540))) (node (node (lf 10403045515) (lf 136902151184567) (lf 925793) (lf 10403045515)) (node (lf 12550643867) (lf 1876181) (lf 3457387) (lf 12550643867)) (node (lf 127005875298439) (lf 119311240331416) (lf 12483584058) (lf 127005875298439)) (node (lf 26941189365777) (lf 1941613) (lf 1876054) (lf 26941189365777))) (node (node (lf 43433863667727) (lf 1414163272302936090) (lf 3490079) (lf 43433863667727)) (node (lf 18144022470673) (lf 1663051) (lf 83572547584016) (lf 18144022470673)) (node (lf 15637881001) (lf 1859683) (lf 16912769148) (lf 15637881001)) (node (lf 132504104607913) (lf 13577312604388730732592) (lf 16644874360) (lf 132504104607913))) (node (node (lf 10403094675) (lf 106115557187741) (lf 3391803) (lf 10403094675)) (node (lf 106113677893785) (lf 1504246261309030414) (lf 100065759117336) (lf 106113677893785)) (node (lf 129205167055019) (lf 1612345298024710182) (lf 12482953274) (lf 129205167055019)) (node (lf 1482805) (lf 139104664330421) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10134560903) (lf 828762948696850582) (lf 139104127525053) (lf 10134560903)) (node (lf 1253401) (lf 106115490054320) (lf 3318163) (lf 1253401)) (node (lf 1876149) (lf 16443482325) (lf 12214255646) (lf 1876149)) (node (lf 1360113478899417126) (lf 59930565173323) (lf 15704342595) (lf 1360113478899417126))) (node (node (lf 13624500363) (lf 106115288703129) (lf 3350935) (lf 13624500363)) (node (lf 121506840682651) (lf 47834057990151) (lf 3457393) (lf 121506840682651)) (node (lf 1384489) (lf 1663131) (lf 1335374) (lf 1384489)) (node (lf 106114751783085) (lf 132507057873069) (lf 827488) (lf 106114751783085))) (node (node (lf 95667176464518) (lf 102816351084699) (lf 3309861) (lf 95667176464518)) (node (lf 35736342749209) (lf 15772246155) (lf 102264245534736) (lf 35736342749209)) (node (lf 58827026571307) (lf 1876069) (lf 131953073193006) (lf 58827026571307)) (node (lf 1466419) (lf 132506789224625) (lf 136354877866086) (lf 1466419))) (node (node (lf 12013756563) (lf 139100906021021) (lf 3522875) (lf 12013756563)) (node (lf 105563922071704) (lf 44535523123217) (lf 10201333784) (lf 105563922071704)) (node (lf 8633859947400709554314) (lf 1044962122311188646) (lf 131953878499386) (lf 8633859947400709554314)) (node (lf 12685058227) (lf 2039929) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 11208417415) (lf 1515577) (lf 139104060407996) (lf 11208417415)) (node (lf 6789122479188201341064) (lf 614467) (lf 3424615) (lf 6789122479188201341064)) (node (lf 30239724199943) (lf 1777753) (lf 786462) (lf 30239724199943)) (node (lf 97318524510375) (lf 1630362445917274154) (lf 704590) (lf 97318524510375))) (node (node (lf 918820095555379338) (lf 136902151184553) (lf 3547567) (lf 918820095555379338)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 3473779) (lf 8117414155484147122316)) (node (lf 7046832169) (lf 16980353229) (lf 1335397) (lf 7046832169)) (node (lf 132503030849705) (lf 139104396091565) (lf 16107044960) (lf 132503030849705))) (node (node (lf 88520417992845) (lf 102816283967642) (lf 3457327) (lf 88520417992845)) (node (lf 53330676293663) (lf 14027432139) (lf 15369109520) (lf 53330676293663)) (node (lf 58827026554891) (lf 958565) (lf 12214517814) (lf 58827026554891)) (node (lf 3959873587) (lf 132506722107568) (lf 138554169589866) (lf 3959873587))) (node (node (lf 954848893111279762) (lf 139101174472877) (lf 3195205) (lf 954848893111279762)) (node (lf 1368227) (lf 62128917192721) (lf 138548666662936) (lf 1368227)) (node (lf 3020251149) (lf 108807751488355205353373736) (lf 12885540928) (lf 3020251149)) (node (lf 16443187381) (lf 136905641238713) (lf 16443187381) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179e26e81b50aa5 0x111a2f4c2c50561 0x131422e4447899a 0x1422f5c49f08bb) (w 0x10fc23d45ed8062 0x128621d84a088f7 0x11422f7c2df0bd1 0x4840cb4451887e)) (q (w 0x24c095821c8be3 0x117c25c844c8be7 0x17de042821a8beb 0x13722fcc15d0331) (w 0xeaa06dc0df01b6 0x3122fdc1a70066 0xecc1ec45fd8bea 0x18061d983a68bff))) (q (q (w 0x121a301c2370231 0x73c14e46058972 0x122624d84888c0f 0x10e4233460988c2) (w 0x1836265846e8c17 0x10cc2b8460f8892 0x109c2e146118ad6 0x14ce299800e884f)) (q (w 0x3a29ec53d001d 0x8f4301452f8a5e 0x117e21d845e8c07 0xa8c24a84c908fd) (w 0x83421e846a88ff 0xd9c20c4495889e 0x1314246461386ca 0x185e18d844b0c2b)))) (q (q (q (w 0x3a30cc60b0895 0x10fc231452d8a5a 0xc6c30a848488c7 0x6dc14d448585de) (w 0xac230ec27f0c37 0x10f4227461f867e 0x174c2a78602887b 0x462227c26d04e2)) (q (w 0x14e408c4621836e 0x40c12c45398b5e 0xd9c20d45af8202 0x16bc301862386ca) (w 0x174c2a781188b5f 0x8dc11e85af0a9f 0x41c21b84588ba7 0x11660dd8620886f))) (q (q (w 0x9b414b818104b1 0x1886138825a8c07 0x189612d803504b1 0x14f2313c27104b9) (w 0xa5a314c55302da 0x1834232462b8386 0x18be107824d0c5b 0x120a318c1df0499)) (q (w 0xe042f14483899a 0x70c2f144cd8bb2 0x181422646338ab6 0x170231bc2ef0c6b) (w 0x149a31cc4250842 0x18f628f863b8856 0x18fe214842f0b81 0x163e2c1842b0b1d))))) (q (q (q (q (w 0x163c219842d0b81 0x158421585668b1f 0x117622e84668c83 0x862233c1c90535) (w 0x31a321c0ff0206 0x191629285a70c6e 0x31a323c1f70431 0x121428d46498c2e)) (q (w 0x191c22c44858a3a 0xde222cc643025a 0xbbc2cf4643825a 0x10ec24684870636) (w 0x31c225844d0872 0x14ac0074439890a 0x121e29b800e890b 0x20a246c3510b79))) (q (q (w 0x10ac2eb408383f2 0x17d406341f98b76 0x3fc099452b8336 0x48c0dd81a88267) (w 0x148c054850c8a6f 0x10ac2f0450d8aea 0x9622bac63f0b7e 0x101a2cfc26b03c6)) (q (w 0x86a2f0c36306ce 0xf7a323c09103ce 0x12da325c2c50592 0x6341d5443b8876) (w 0x131425e44b78306 0x193e1f084710c9b 0xf12328c0af01e9 0x7f412d465386ca)))) (q (q (q (w 0x11740ce465583ea 0x114c263843488bb 0x57c000c1070002 0x132c25d415f82ae) (w 0xae165802a886b 0x77c125862d041d 0x114e0c081788597 0x11bc263c4cb08b5)) (q (w 0x195e0ef820a88df 0x19662bc815d0ab1 0xdba21fc43f08ed 0xd841a944778242) (w 0xecc1d44353820a 0x1976130841c8cb7 0x1062316c62d0411 0xcf430f465f8766))) (q (q (w 0x12ee26384ba8c3f 0x1062257c4b9095d 0x69a330c41f0406 0xfca331c183030e) (w 0x132c255466583f6 0xdba333c4650997 0xc3c184466986a2 0x19b611582968cd7)) (q (w 0x12b21eac3d50785 0xf62256c4bd098a 0x46c1bb44bd8706 0x12ae26384aa8cdf) (w 0x1072263c317083d 0x131424f467184e2 0x13162378250893f 0x1622339c3110561)))))) (q (q (q (q (q (w 0xb0415846698cd2 0x102c0ff83f48ceb 0x53c1c84677880a 0x6aa33cc4050812) (w 0x7f414d467b82e2 0x774000467d853a 0x42400741d983b2 0xa640a582468213)) (q (w 0x9b412e41dd8536 0xa740c38298848f 0x44401482b08cff 0x109421985908053) (w 0x10140a784088b23 0x1a0e04580c28d03 0x934342c60f0189 0xb1c15f83788d0f))) (q (q (w 0x1a0c307824e8d13 0x1864063468b8152 0xba41e2468d8416 0x1a3e0e783da878b) (w 0xa62348c38107bd 0xdf41ef469381de 0x7ec10182588d2b 0x1a6605480c28d2f)) (q (w 0x1a0c04583230c2d 0x1a6e1dc83a68d07 0x30a30cc6190415 0x1a7604786178c2e) (w 0x1a7e094838506e9 0x8c609382310439 0x1a4a350c26f0d25 0xd3c1d646a38502)))) (q (q (q (w 0x1a9e1e884048d4b 0x11b2248c49b0921 0x73c14b446d88fa 0x86c00f813288fb) (w 0x23c061449b8432 0xdd40a2840a8d53 0x4a41ba46ab8712 0x8c15c46ad8712)) (q (w 0xeaa357c37306ea 0xe42358c153059e 0x120415146b38292 0x120613082968547) (w 0x31235ac38107b1 0x7c10c46b78096 0x18dc06246b98436 0x8bc20446378096))) (q (q (w 0x1c603880828d77 0x4c2041c10303d9 0xd9c1f9413181fe 0xfce1b383f483db) (w 0x7aa1aac10506a9 0x4040ba41eb8206 0x5e6080817882eb 0x4d20bbc10102ed)) (q (w 0xd9c1f8413581fe 0x7a608181e887e3 0xe421e1c3650785 0xd8c1c9439186c6) (w 0xf1e1b283c68727 0x19921fac10108a5 0xd6c1bf445386ce 0xf9e1af83e686ff))))) (q (q (q (q (w 0xf521d8c35d0761 0x24c11843d586ca 0x113e22785d28463 0x57a22cc28d08b1) (w 0x1154083415f81f6 0x41e22b810688ab 0x1152222c4b90889 0x125c22144558992)) (q (w 0xa8e24b82a28887 0x3a07fc0ff001d 0x414007410b8216 0x406080800e820b) (w 0x3a081c103001d 0x14fc00744578a6a 0x12e628a800e892f 0x3a264c541001d))) (q (q (w 0x152c00745158a8e 0x3e2a1800e8a6b 0x462003c0070231 0x3408c400b8016) (w 0x4661b08354801b 0xf521aac30f08a5 0x9c42d743d585ce 0x14fe066868a88a7)) (q (w 0x9322a0c0d90d05 0x1c08145438c1a 0xba41ee45478016 0x16be01a81768a97) (w 0x194a2e9c6350189 0x19961ec83df0316 0x1212341c685049d 0x1a2e005800d000e)))) (q (q (q (w 0x12c17e85d305d9 0x1af6138841e8ba7 0x1a2a240c21f0901 0x1afe2aa8239047e) (w 0x752151c2a30951 0x12a614e8299030e 0x1b060e4826d0535 0xf6a361c3e90831)) (q (w 0x80c20f46c5876e 0x107c10181ec8d8f 0x155434546c98832 0xd0c1a282b08d17) (w 0x12d621b84b48687 0xf6a365c1d30535 0xb62366c3dd058e 0xb4c1d346cf85c6))) (q (q (w 0x74c14e46d1876a 0xdec16183748da7 0x9740fb81ea8587 0x6042d746d584be) (w 0x5ac12e46d784b6 0x54c12546d984da 0x1b761f284068db7 0x4c236fc22f052d)) (q (w 0x8e1ba83730046 0x1b861b982c10d5d 0x1b8e196832b0561 0x17a618882e50bd1) (w 0x1b96153838b0ced 0x1b9e1dd84b7083d 0x101a374c2410815 0x1a6a375c3eb0452))))))) (q (q (q (q (q (q (w 0x9d420f469b85a6 0x9cc20e46ed8776 0x1dc0f546ef87d6 0x1bc612c807784ba) (w 0x107a379c20307e5 0x102a37ac3bb050a 0x1be61c486f78466 0xfca37dc3eb0d15)) (q (w 0x8a1c8c391021e 0x22406146fd8d56 0x1c061df841a8dff 0xac2381c26d052d) (w 0xfb420443b5876a 0xe341c081328e0b 0x1c261f482b08e0f 0x1bf620582350df9))) (q (q (w 0x1b0e30f86c30561 0x1c2e13f827b0d15 0x1072386c08f018d 0x3c414c470f8e16) (w 0x1c4e11782988e23 0x1bf238ac3850d1d 0xef436447178702 0x90c20546c98556)) (q (w 0xaac1e147198712 0x1c760eb82188e37 0x1c3a38fc3eb0811 0x1072387c38d07fa) (w 0x73c345870b07d6 0x1c3c1ec83df077e 0x1c2c174841a8e1f 0xb241c683fd0562)))) (q (q (q (w 0x1c22390c3110aaa 0x1c2c20f841d077a 0x1c8e2aa838b071a 0x1afc34583eb0819) (w 0xf641ef83bf039e 0x106c0e486fa8e4b 0xa5a37dc70b07ba 0x1bec1df83d30d7e)) (q (w 0x1bee392838d0e16 0x100c1c6870b052d 0xc5c158472587ae 0x1c8c38582e50836) (w 0x155416383d1071a 0x1a2c1f5841a8e47 0xf6c34781c90e16 0x1ca620982968e4f))) (q (q (w 0x1afc34583eb080d 0x101a395c1c9039e 0x1cac1df86bf0e52 0x10642f484048d7f) (w 0x1cbe044868c8e5b 0x1c2a398c4890961 0x1c8c20e840d047e 0x1544395864a881b)) (q (w 0x156c21585590866 0x1c842178557084a 0x15442aa870f0c3e 0x155c21585590866) (w 0x1556212855b085e 0x1c9a385c23f0815 0x156c39286bf8d7e 0x15542a885590aae))))) (q (q (q (q (w 0x10cc215842f084a 0x62c20d45558aa6 0x1c8621785528e1f 0x156e2ad84250aa5) (w 0x1afe37d87230d7d 0x1afc2a884330aa5 0x155439085570ab6 0x156421585528aab)) (q (w 0x6b414b45558aaa 0x156618983f28aaf 0x54c1ce455b880e 0x1c860a981988d7f) (w 0x158c006800b0a59 0x1c8e057825c8a5b 0x14b2392c1c30349 0x5bc12e452d800e))) (q (q (w 0x1cce1a983ac8e4f 0x107239ac1b9034d 0xfd40d5473783ee 0x22c32443f58352) (w 0x14b62b1852c8c93 0x158e0e6823d0539 0x9e439cc2370531 0x1cf60a481348e77)) (q (w 0x14b239fc18707b9 0x14023a0c237047a 0x98412740e381c6 0x19dc1c886788e87) (w 0x19de1d7839c8723 0xc123a2c1fb03d5 0x1d408142df85be 0x5b60b686d48e8f)))) (q (q (q (w 0x6aa36ac12d0439 0x8223a4c10101fe 0x11bc127474b83be 0x15c40ae85bc8e9b) (w 0x18b6316824c8e9f 0x86a237c46f0495 0x17842e747518106 0xa841ac80008ea7)) (q (w 0x1d560e4870286b3 0x67224ec4cb0939 0xff420c446f88de 0x1c7608d871c8eaf) (w 0x118c21f81970496 0x1d6e09085ba8eb3 0x107a34ac2f30d29 0xd441ce43c18782))) (q (q (w 0x192c1da475d82ba 0x1d7e1c583d8876b 0xb8e1d482e30759 0x1d86026804f09a5) (w 0x1d8428d804909b5 0x1d8e15a82ee8ec3 0x13623b2c75b0ac1 0x1d9e2c1851901ba)) (q (w 0x15b428d80a90a09 0x1494054850e8a0b 0x2a4284456d8aee 0x1dae1db83a88ed3) (w 0x1db6292842f0a3d 0x14623b7c08f0d19 0x1a3b8c57f009e 0x151a3b9c1bb036e)))))) (q (q (q (q (q (w 0x14ba3bac1bb036e 0x1dde2b9800b000e 0x1c08080ff0349 0x148400547798016) (w 0x1df629080068ef7 0x1dee3be877b0971 0x96a3bbc00d0eed 0x343bc477d83d6)) (q (w 0x1484006877a8ef3 0x106c18b81ec8ef7 0x34299477f883e 0x1e062c380070016) (w 0xf6c1ef82e70ca5 0x1e0e16182b88ca7 0x1e162c482b50b01 0x6923c3c1fd04b1))) (q (q (w 0xdea3c4c14b028a 0x9d4378478b8566 0x131e26381ec8f1b 0x1e3e0d5816707e9) (w 0x9723c8c3bb0751 0x1e1a3c9c1630cc6 0x131c1f8478783ea 0xbec17f85a687e3)) (q (w 0x131e03c808285ff 0x1a3cac3b307b5 0x1df23cbc239047e 0x9ac14c477d8caa) (w 0xf0e17483c28f33 0xa721bbc11906ed 0xf0c20e479b847e 0x7c0d443c38836)))) (q (q (q (w 0x8643cec7470036 0x10cc28f479f843a 0x1e8e30f841e8f43 0x1aca3d2c183030a) (w 0x1e9e20384090592 0xc4c15386b30815 0x41a359c7a707e6 0xaac18241078886)) (q (w 0xd412d4443854e 0xd60fd82030d2e 0x1ea60d4803102f1 0x52c0a2810d0f12) (w 0x1c8e13b87228f13 0x197a3d5c271052d 0xf6a32fc3b30d8e 0x10cc28c46c78702))) (q (q (w 0x1ebe1a080f48f5b 0x69a3d8c7a10a31 0x9cc20d47b3808a 0x8e43d647b587d6) (w 0x1ede28f83eb080e 0xe34205823f0f61 0xe340a583de8f73 0xf623ddc5210bd2)) (q (w 0x17a43dd84070822 0x1ee61c685210f72 0x1eb23ddc23f0f55 0x1ca23dec407047e) (w 0x146434781cf047e 0x147c340838d0866 0x1ca611c87b08d03 0x10223dfc3b30835))))) (q (q (q (q (w 0x1a043bd83eb0e52 0x107413d87ac8d03 0x1dec30f83fd0a3e 0x1a04290838d0716) (w 0x1edc3dc877a8e53 0x73c3d847ad8e52 0x1ef23dbc3df0f63 0xef4158851f07d2)) (q (w 0xb1429087b107b6 0x1ca4340877b0f6e 0x10740fe84068a43 0x1ca43d6852107d6) (w 0x1a06199825a8a43 0xe72394c3030561 0xe241ba47ad82ba 0x1ede304819a8f63))) (q (q (w 0x17923dcc22f0e05 0x179631c85c30856 0x109e2c884270b05 0x102a2c8c22f0431) (w 0xc9427b47bd845e 0xc8c2e043218642 0x13d2190c32109fa 0xa72192c5ad064e)) (q (w 0x7ec26343278456 0xc8419285b2898f 0xc960fd82188643 0x1f060db827f052d) (w 0x20a018c0310349 0x1f0e10e821900ea 0x1f1613e82790ef5 0x6a22fdc1710bf5)))) (q (q (q (w 0xbac02040318062 0x2f4060841f005a 0x101c18983b4805b 0x6a2060c40b0ca6) (w 0x194a1dac14d0292 0x33437f47c7871a 0x2c006800e8dff 0x8fc11c85c70f2e)) (q (w 0xc7c20583208f2f 0xd8c19784048f93 0x1f2e1548367055e 0x9be120826f0531) (w 0x36c26980eb0a3d 0x73c0e4852c81b7 0xfb61f682b08f9b 0xac2052c07d0149))) (q (q (w 0x8ec05247cf87de 0x62c1ea40a58dc6 0xf161b283c487ab 0x1d9a3a0c22d0e81) (w 0x3bc39d476781b6 0x1f4607985628e77 0x151a137c0ef04dd 0xaa43724547801a)) (q (w 0xd6607e83588dcb 0x1f1a3d3c5e10f4d 0x45c05247d3821a 0x1540018056814b) (w 0x15e004816c80ab 0x1bea0b6c1c30e55 0x134177440d881a 0xa5a37dc2b505f6)))))))) (q (q (q (q (q (q (q (w 0x34c289472b83fe 0x15cc3bb47d58b86 0xc00280b48eef 0x1f5e20183da816b) (w 0xdaa3ecc61f0831 0x1de434547db86a2 0xf7c1ee8363031a 0x89c13d82968fbb)) (q (w 0x16ac17d84e88fbf 0xc40c281788fc3 0x89c14b47e3834a 0xdb615a836c8fcb) (w 0x1f9e022811b0351 0x20e04180050265 0x1fa61b1836507b5 0x1fae2d582b50bb1))) (q (q (w 0x1f0a3f6c12d0f4d 0x1fb410e47ef821e 0xdd416183928fdb 0x1fc609487c28727) (w 0xea41d3803702e9 0x1fd6146841a8fe7 0x16823fbc1430f85 0xf1a3fcc4dd05fa)) (q (w 0x1d22171c3a905c6 0x6ec3b9800b001a 0x3429a4749836e 0x1dce2e780070016) (w 0xe4a3c1c78306f5 0x187c20e47fb8232 0x9b413587788ffb 0x20060e487b88fff)))) (q (q (q (w 0x96a2adc55b0f79 0x16bc12d407380e6 0x9ac089859f1007 0x19b60e7866c900b) (w 0x1c02403c3bf083d 0x962404c3bf07e2 0x34082480b830a 0x4161b080070016)) (q (w 0x1c0a406c1e30a8d 0xc3c1f9480f836e 0x204e0dd82969023 0xc5c1c84815847e) (w 0xe464068804862f 0x203240bc12906a5 0x86a40cc1c7039a 0x7e00f8127101a))) (q (q (w 0x7b240dc7870de1 0x7b61e1877f0e36 0x102238dc3c303fe 0x87240ec3e90622) (w 0x102a40fc01d0036 0x692410c2c7058a 0x78c1f94823829a 0x4ae09581aa904b)) (q (w 0x7b60f6818b0efd 0x862413c1b509a5 0x4a44064829825a 0xa5a415c21b043a) (w 0x26c04a482d84a6 0x50c3de821d105f 0x1b7c14c880d029a 0xbcc177483184b6))))) (q (q (q (q (w 0x20d61c6855a9067 0x20de29484250a3d 0x20e620385590815 0x340058007001d) (w 0x1c080400f8b8e 0x1c24345c7801a 0x168e2d1800d0016 0xf6c1ef83bd0609)) (q (w 0xac41de87a29077 0x12743d6483d87d2 0x86224ec12106d6 0x24c07a41e583ca) (w 0xf4c203483f843a 0xf82420c2970836 0x12b61a887ad095a 0x12b23e6c2190f99))) (q (q (w 0xe04011484383be 0xf8425d8196908b 0x13241a881210977 0x1f3410381df108a) (w 0x57407f8105035a 0x96429781c90d16 0x1c080865b001e 0x4142a3800d0016)) (q (w 0x21041f2836707d6 0xa5c0e4847d0c56 0xf841be86dc88fb 0x484250864d06d6) (w 0x1324239847106a2 0x6440ae88450496 0x1a2a297c1df040e 0x196c007852f0e4a)))) (q (q (q (w 0x404138877704c2 0x2c00380ff020a 0x9fc1fb8753001a 0x14b2297c47d04f6) (w 0x1c07f852f0432 0x1d4c0058547001a 0x11f413d827f07ee 0x101c209868e8a5f)) (q (w 0x11f6297847d071a 0x964206849d0eed 0x4041d7828f0ef2 0xf4c1be822f0a5a) (w 0x13241a8840307fe 0x2c00680070702 0xefc00783650a8e 0x11f411f82390766))) (q (q (w 0x1eb433382088807 0x1f740ef840d8242 0xebc10f82710eee 0xf441e9822f0a5a) (w 0x1c1c084c906a2 0x3c1b2800b001a 0x8fc11c83b3077e 0x100c14d449d88fa)) (q (w 0xe2c30f849d07a6 0x5b40d2440386ca 0x1c08080ff0d16 0xd941df800d0016) (w 0x100c23e823f0472 0x77c1a8840c82db 0x12761388258881b 0x8c264840d0eee)))))) (q (q (q (q (q (w 0x404201816d0322 0x151c0068007001e 0xefc29681050016 0x87c1b283af0766) (w 0x11f411f822f0472 0xb7418682a282db 0xf8415d813f06fe 0xdac1b783a107c6)) (q (w 0xd440ae840d032e 0x11a425784a108be 0x77c1048465086a 0x196c3cb413f8242) (w 0x12743bb8209827e 0x40424b84570992 0x87c1fb83c90206 0x8fc082822f0a5a))) (q (q (w 0x822151c47d0472 0xfdc1e4824902ea 0x414117852d043e 0x64423e8239047e) (w 0x100e138841a8413 0x16542e282090ae6 0xa8c003836706ae 0x5b423e823f0472)) (q (w 0x1e5c3fa87948413 0x17142018777027e 0xd9c1ab83630b2a 0xfdc1e482090016) (w 0x8bc296816d043e 0x82623e8239047e 0xa343ca813f001d 0x14b410f83f70792)))) (q (q (q (w 0x17142ca8357045e 0xd9c201877706c6 0x8fc0b68209001a 0xd9c20d847d0472) (w 0x8e40b68209001a 0x644422847d047e 0x8e411f8105045e 0x1fa43bc420988fa)) (q (w 0x82434581c30547 0x82623e823f0472 0x11f41ed83ff0e01 0x5b4104827f0392) (w 0x23c04484f482db 0x34003853c8413 0x5e40d343578016 0x5e609a8003003a))) (q (q (w 0x824277808b0abd 0x35406c84dc8413 0xd5e2dc835681ab 0xbb2201c27b0531) (w 0x175a206c1990c12 0xbc222bc5670242 0x832178c2b5009e 0x2a437f447d811e)) (q (w 0x13be0b58790892f 0xf1a27ac0d70a3d 0xe2438542eb85d6 0x109c1f5858e8a5b) (w 0x157e027852a8a5f 0x6b42b9c51f0b42 0x14bc14c82970196 0x86408d85530406))))) (q (q (q (q (w 0x7fc0fd821b010a 0x32c14c852e8b2b 0x7fc101804f018e 0x54c32d85bc8b8b) (w 0xf840cc85f9069e 0x11342ba843508be 0x32c0d680c70892 0x77c2978299052e)) (q (w 0x7fc10183e507d6 0x199e2ca85610aa6 0xf842dd834f1089 0x6b42af81df0242) (w 0x179421182970b7e 0x80c1f2810f084e 0x10d42ca856103fe 0x199c2e185c50892))) (q (q (w 0x16b22e2c553009e 0x117c3904667811e 0x15c422686970d17 0x154c02785c5018e) (w 0xa5c0d682990196 0x199c2d0820303fe 0x165628f85950ac2 0x199c28f45c58a5e)) (q (w 0x96410881a48ccf 0x1b7616b83ac8423 0x4be09780930439 0x1ec237fc381080d) (w 0x2a42834701824a 0x1c9621285ac8a0f 0x93c307c60f0191 0x7dc0fa862a8f23)))) (q (q (q (w 0x1ec61c287948f2f 0xefc20f86cd0685 0x27c00c802a8687 0xae0fe82010142) (w 0x1cf2050c6cd0c3d 0x46c0d24201803a 0x10cc2d6473d82a6 0x1b8c20547cd8b02)) (q (w 0x1f7612183bd071a 0x192c36684110809 0x1e543c444118716 0x10ac2d64789829e) (w 0x10bc2d647f58b66 0x112430686309083 0x5b442085b0908f 0x1f3439285b50fea))) (q (q (w 0x210623a86308feb 0xdac1b782bb06fd 0xdfe30782508577 0x762307c7250b69) (w 0x5540ad811f023a 0x1c9611c829882ab 0xf72424c1ad0335 0x82428e484b8766)) (q (w 0x213e2fa8198909b 0x21460c0818b0755 0x1e72180c3010e51 0x4b436a82190062) (w 0x1e9c0fd86b28dab 0x1ca60fe841a8d67 0x1ca23c4c1bf0f11 0xc43cf472983fe))))))) (q (q (q (q (q (q (w 0x1e761a0841e8063 0x1b0a3cfc6cd0f45 0x4b43fd46c38da2 0x214e1c387fc8ff7) (w 0xf7a1d8c4b50761 0xde2181c3830606 0xfac1e142c18582 0xe1c196840a896b)) (q (w 0x7f410c4855846a 0x10842d9485783ee 0x5743a685f890b3 0x43c01582168e9b) (w 0x3041ed402b83ee 0xe040e1849a8183 0xacc1bc4217845e 0x1c3402785a890b7))) (q (q (w 0x31c2fa819c90bb 0x46c04281530beb 0x217e10c821b04be 0x14aa430c18504b9) (w 0x2cc29e48638092 0x2196323821b0126 0x46c0c981a90aa9 0xce20c9c1ad008a)) (q (w 0x12c2d243098612 0x1d842aa816f09c6 0x16960b787d289c7 0x186604786190d51) (w 0x30223bc2b508ed 0x1e4c2aa4867871a 0x21a637184088f27 0x21ae0c681870d8d)))) (q (q (q (w 0x21b612e8291034d 0xde2437c2530349 0x46c15987eb099a 0x181410782ef0ec6) (w 0x1c34225844d0c16 0x23c2d587e10096 0x1094217856909d2 0x21c60eb80f30196)) (q (w 0x21c4439c4250a51 0x73c43348718bca 0x14ac0d680c090eb 0x133415983790236) (w 0x1f8437d82ef0bb2 0x1c3422686050b56 0x180c1fb87530092 0x133604785e309d2))) (q (q (w 0x18cc31588670ffd 0x15a42f184cd0aaa 0x3cc0658425085e 0x90430183f70ea6) (w 0x13362f2887310e2 0xbfc26d82f909c9 0x29c436855485ff 0x1aa4022876109c6)) (q (w 0x2032271c0cb0e1a 0x91a319c801071a 0x2a123c7030302 0x1aec0a480ff006a) (w 0x180c04d80930dd2 0x156a01ac21b0432 0x109421785e30c66 0xd411685e103c6))))) (q (q (q (q (w 0x133411685e10c8e 0x1d243bc4035884e 0x1242aa880f0a6e 0xd42f244cd808a) (w 0x70c437862a806b 0x1ba42ca85588a6f 0x4842dd83810dfe 0x108c2df85370aa6)) (q (w 0x112c305820f0236 0x170c2d0804b0e1a 0x147c2b0808f09ba 0x1e4a29bc5e503ae) (w 0xd5c05380450ec2 0x8f411b86190ede 0x147c0eb8537043e 0x54c35245378ac2))) (q (q (w 0xbc40ce836f059e 0xca2178c121056a 0xc6c18e830b08fe 0x1d8c15a82f705ea) (w 0x102404e820485eb 0x9ac3158595013b 0x18e42df887506ae 0x170c2dc86030846)) (q (w 0x109c07980350a6e 0x9042f242f78196 0xbde21382f70617 0x16fc40088751019) (w 0x17942e185b90846 0x217c314431d845a 0x16e443284cd04be 0x24c29e862504d6)))) (q (q (q (w 0xc7411686470436 0xd426e851f05ee 0xd6065842701e6 0x16fa17bc31d0a6d) (w 0xb24197431d8846 0xc4620484070622 0xca6104808d09d9 0x31a23fc16b0ed5)) (q (w 0x48c0d444cd809e 0x2c2e341bd837a 0xfac11d84088a6f 0x2fc1dc80408aa7) (w 0x614004807b02ee 0xac2020c41f03d6 0x1894080455b871e 0x1b8a080c6b904b2))) (q (q (w 0x9cc1ab45958772 0x50c01145c784ea 0x106c0fd877e8c53 0x18e613a880a8c67) (w 0x96a352c72104b1 0x9dc05786ef0082 0x10607c87230682 0x1de089818500ed)) (q (w 0x107a390c80304b1 0x7441ed46818d02 0x14dc1d4476f871a 0x9d403b4793820a) (w 0x200e13a88608fff 0x200c12e81810f3d 0x9d4403480b84ea 0x1dbe3ee876e900f)))))) (q (q (q (q (q (w 0x217e4058333100d 0x1bbc2a9832d0c3d 0x1dbc42f878110c3 0x10cc21785870b1a) (w 0x217c430835690cb 0x160c21885bf0ede 0xd402088650b72 0xdc1d281768083)) (q (w 0x107c1aa88030672 0x9dc057841d04b6 0x149a1aac7230682 0x163a401c56710ba) (w 0xe9436740418082 0x107c3358339006e 0xd0413b80af083a 0xb5c1d540378e46))) (q (q (w 0x217607f82188d9f 0x272433c0070016 0x171c1ab880d07d6 0x10c42df876f10be) (w 0xdc07c88650b06 0x8d432385e1006a 0x13426c40418082 0x1042c7409d8afe)) (q (w 0x1f741df83568083 0x72c36345c78b72 0x21b60b586f090cb 0x20ca020c0410f99) (w 0xde42de85ff0566 0x18142dd85f90702 0x113408d812108be 0x16fc38681b30a56)))) (q (q (q (w 0x16842b084dd0cce 0x1d8430884330862 0x6ce21387cd0196 0x1ede09087b70ec5) (w 0x1042aa81b30f41 0x2a442386988367 0x147c284866704c6 0x3b430884330ac2)) (q (w 0x163c02080cb0366 0x56e0ad81d88367 0x83c0ce81af0362 0xe041bc811b0abe) (w 0xbbc2c482b3056e 0x182c22f86050df6 0x23c386844b089a 0xbec2be85310b0a))) (q (q (w 0x16342bf8519009a 0x32c26c858f085e 0x15742c187cd0aaa 0x76602081b30ad6) (w 0x1e043c283bf10c9 0xc7c1a3855305de 0x161c217858d0ede 0x5f409e815a9067)) (q (w 0x157c23e820f033a 0x1e141c083790236 0x20cc34e82b3056e 0x10bc2c6857f0ee2) (w 0x117c30284270b1e 0x1aa4225844d0c16 0x140c28c80a9011e 0x15742b581d901da))))) (q (q (q (q (w 0x1614298857d0b06 0x1f342aa80cb0366 0xa142a3413d8082 0xe341c0849b107a) (w 0x102c20485530716 0x171a0adc2350bc2 0x109c20e841f0a5e 0x50c1ed417d8b1e)) (q (w 0x171c1ab838d0f86 0xd040be82850506 0x6ce2c78235084e 0x1ae404d87070815) (w 0x76611a821b0432 0x142413180a90d0d 0x32c2d0804f0366 0x75c02086110aaa))) (q (q (w 0x10cc21885bf03b2 0x10cc28f813d0b1e 0x72c1a987f28367 0xade1d9884b0d6a) (w 0x1e4c23ec8170f85 0xecc37a865f0fe6 0x107426383388cbf 0x92c1288261014e)) (q (w 0x103422d82cf0c1a 0x131e0ae81d70bf2 0x1b8c41d83bd0ead 0x131c0d6815b065a) (w 0xbec1a0865f0b16 0x15ac2c384d901f2 0x16340ec8235084e 0x4f42c78583085e)))) (q (q (q (w 0x15540d987710afe 0x1943cf40f98082 0x9842c583b3056e 0x1834128824d02ba) (w 0x140c05480c50892 0x32c3b880f901da 0x1042b585870aaa 0x16340ec81d7084e)) (q (w 0x163c0d98583085e 0x1b3416f4041827a 0x1961d983ab1096 0x1060d980410a31) (w 0x14da076c3810815 0x151a07cc2590c72 0x1de31180f900ee 0x3e603b886d0f25))) (q (q (w 0x97209ec077083d 0x1c20adc27502d2 0x1c6051809f062a 0x2c605980b1090d) (w 0x151a09ec6ef0279 0x64038416983f6 0x1c604986b9043a 0x6ce36682df07b9)) (q (w 0x41400588450991 0x102215bc007001a 0x294371802707da 0x2960e586c4804f) (w 0xa0c01383450839 0x102a013c23b07d6 0x72e37182b10716 0x126a18ac38d0815))))))))) (q (q (q (q (q (q (q (q (w 0x178442a838f0a8e 0x1f404f43ed846a 0x126c10a80a2890f 0xfa41588855059a) (w 0x1784371840b0812 0xd141e040a3846a 0x28c3e142cd850a 0x8d4089810d059a)) (q (w 0x10241f68708859b 0x178437185530816 0x5243e143c1846a 0xa0c01643ed8816) (w 0x1c07f402d80fa 0x17841f687c30016 0x131e2a3886680fb 0xec05d80990ea1))) (q (q (w 0x1f426382310212 0xee1a282350bc2 0x3410e8147013d 0xee01d807b0122) (w 0x8740038019090d 0x217200cc0930462 0x1ee05680ab0206 0xee11a85e10075)) (q (w 0x1ec01d80270059 0x178416683c10032 0x1f0a00cc341046a 0x4341df86c70266) (w 0x80c143402d8226 0xcfc1de841f0832 0xb611a802d0782 0xf7a01dc6590bb9)))) (q (q (q (w 0x117c352407b870a 0x1c34346844d03ae 0x216c2dd407d811e 0xc7c0a182f50636) (w 0x1dbc20583db09ba 0xd5c04cc243071a 0x185430285c710be 0x112c22688610b7e)) (q (w 0x13c38684270862 0x25c2b0808f0b42 0x16e42c985b70aaa 0x27e21985c10b5a) (w 0xaac19f82d50611 0x14f41e080ab8166 0xdc2df807110be 0x8d432384270862))) (q (q (w 0x17042dc8041013e 0xd0409e409f8866 0x10c413b85bf0ede 0x36c2e085b9084e) (w 0x10cc04f80d10a12 0x191c01b8426815b 0x34428480ad046a 0x10b421985c1013e)) (q (w 0x2b622e820e813f 0x2ee20d85c507e1 0x98c10f81ad0515 0x187c28481cb0822) (w 0x16e41a0833f067a 0xd5c2e380988267 0x16dc04b82850506 0x18c204cc5b90b26))))) (q (q (q (q (w 0x98404c85090152 0x181423c813302fa 0x111c2df860d0c2a 0x10c4224844b089a) (w 0x1c34213858f085a 0x16fa04cc08f009e 0x9c2e381338862 0x4ca09ec41f0b72)) (q (w 0x4f414283570ede 0x109c1a0858f004e 0x26406880db0a12 0x66a013c5b90ac2) (w 0x117c0d6824d0e3a 0x1124226802d0c1a 0x2a421880c50b7e 0x8d4284807104c6))) (q (q (w 0x13c213858f0032 0x27c2b885a1004e 0x1042aa84330b5a 0x92c38e819c8133) (w 0x32605380c881b7 0x9c21380190b1d 0x16b404f85710b42 0x34428480410aaa)) (q (w 0x1c5a013c4330132 0x176204cc3810dc2 0x16542a9409f8f6e 0x90c18a40d18f6a) (w 0x4f6090836c8267 0x2c003800d0a29 0x104c1dc88688017 0x60c3f941478bc2)))) (q (q (q (w 0x98436d417d8752 0x20842f787a30756 0x72e39683e90816 0x17fa013c0270f41) (w 0x98e1c083b30e5a 0x294428868905bd 0x90c3a582b70236 0xda40ef81cb043e)) (q (w 0xecc35a86c70702 0xadc13a80f8814b 0x1dc417840f986d2 0x181425085190afe) (w 0x72e249848f08c6 0x1224386834b0ec5 0x11dc25284a308a2 0x15fc3b8858106a2))) (q (q (w 0x162c2c185890a32 0x18d438642438aba 0xc6c1a383490ec6 0x16043c2808f0396) (w 0x162428c857f0ee2 0x154412185830aba 0x75c10741cb804e 0x1b8437e424384b2)) (q (w 0xade1838338850f 0x1d9c1bc82b30871 0x1dbc0a182f3063e 0x3e43ca85ff0e32) (w 0x1e2a068c0d10702 0x50c36340f98236 0xe0442283750fba 0x11b421f80a4859b)))))) (q (q (q (q (q (w 0xd3c0ef83e10982 0x29613183e5059a 0x15ac2c0808f01a1 0x98c2978771014a) (w 0x10bc2c682cd0232 0x14640e584270b1e 0x15442c185870aba 0x1d8c2c040a5804e)) (q (w 0x72e198841e81a3 0x17e2131c3a702fa 0x3140d6844d08be 0x1c406980a9005a) (w 0x154412480190a06 0x2ac2994019846a 0xdc42f80710782 0x1dc400c856b0c8e))) (q (q (w 0x15442c380410a32 0x2942c78235084e 0x9c2c1842f0b1a 0xf0200cc0270b16) (w 0x196c131869b02d6 0x109c00c83b306a6 0x9c2c1842f0b1a 0x26200cc0a50b1e)) (q (w 0x160c217858d0232 0x1e0a016c019004e 0x4bc34d86ad0146 0x7dc20f4037846a) (w 0x1b9c1e087810772 0x8641c4874705ae 0x8d40978379043a 0x1c62c388550c3e)))) (q (q (q (w 0xb4c37586e70f01 0x1c409480a306e2 0x161c15c861f006e 0x109c11a812f10aa) (w 0x9c0528019005a 0x14da00cc58f0082 0x1d8c29140278302 0x4843ed402d8a36)) (q (w 0x10602780ac806f 0x1fd42928071811e 0x169c2bb815d03be 0x28e21785650242) (w 0x1d8417f87b70b61 0x1eac14c81ad01e6 0x17542ed80a304e2 0x10bc0b685a70aca))) (q (q (w 0x1fd403885268147 0x19042bc865903be 0x16ca052c42b0b52 0x1d84293852b011e) (w 0xa640d681d30196 0x177405282710f56 0x28c320857508ae 0x28e2aa80190856)) (q (w 0x77c33380410a3d 0x4842d0804182ba 0x199c29540a58ac2 0x32c07987610a3e) (w 0x9c43d58299035a 0x158409080a50ae2 0x6405185bd0b76 0x1dc3bf40a38aaa))))) (q (q (q (q (w 0x4fc2bc407784e2 0x2962cd85cd0bba 0xd5c055c27f1011 0x15d40fc80a50856) (w 0x8dc03b86410c7e 0x28c10f8241047a 0x1c8203bc5550032 0x1564379811303f6)) (q (w 0x28e37484070656 0x96c12f826d0a6d 0x183c0388528814b 0x4842bd815d03be) (w 0x1f5438640718ad2 0x11442da8529009e 0x28c1be836b094a 0x4841a8807104de))) (q (q (w 0x15a42ec85ab0bbe 0x1c62f28241084a 0xa72020c1210081 0x147c01a804f1092) (w 0xdac25284630b5a 0x1042b880a306fa 0x15842dd812106a2 0x90403885a10b7a)) (q (w 0x155400c80770bca 0x1c605480c48083 0x8dc227880903d9 0x103c14d82990482) (w 0x114c2ab407784e2 0x54c31987ff0332 0x28e138862704b6 0x177c2ed816d0bb9)))) (q (q (q (w 0x169c0b685a8825f 0x1a8c2b6837e84bf 0x5740ef87f5011e 0x15942928577009e) (w 0x1a137c24102da 0xae639d82811012 0x2a4335865d0f21 0xae405a85110672)) (q (w 0xc00286c905b2 0xb0c3c183850c3e 0x23c056811b06ea 0x196402781df0fea) (w 0x159c2bc85750b9e 0x4bc2aa826f0c7a 0x104217842b084a 0x6412f80190232))) (q (q (w 0x178a05ac42b085e 0x109421785e50132 0x10408c80b504bf 0x9be054837e816b) (w 0x1424333851f009e 0x77c0ae82410d46 0xae41378508859b 0x46c1ba8783070a)) (q (w 0x199c28f804f015a 0x16842dc82cd0aea 0x16fa137c1df02ba 0x170c2f284230132) (w 0x15842b8826f0133 0x155400c80b50b7a 0x14aa05ac0410232 0x16c4047864501f2))))))) (q (q (q (q (q (q (w 0x159417f8525035a 0x1d84120816d0f56 0xf4c22987aa81f3 0xacc35e880706e6) (w 0x181405182ef0666 0x16cc401844d08be 0x16a42ba84e705f6 0x32c079876101f2)) (q (w 0x10bc215825f00ee 0x46402080b50aaa 0xe2401340778032 0x1eac43082870de2) (w 0x28e13885b90482 0x1eac0e783d30045 0x15d405d83bf08a6 0x26408c82710146))) (q (q (w 0x46402080b500ee 0x9ec08240418032 0xa740e7807784fe 0x119c08240998532) (w 0x26411e823700ee 0x34c06e84d08133 0x9fc13d87728147 0xb440d883b0816b)) (q (w 0xe840cc826504ce 0x132c22f824f0f5a 0x314224844d0c1a 0x1964273863d0152) (w 0x16a42e685490a22 0x3e62aa87610af2 0x73c0e485470e41 0x97e016851c8363)))) (q (q (q (w 0x314133c8270a49 0x9be23184510336 0xa1e21784250bc5 0xae62bb815d0bb5) (w 0xab41b183050cc9 0x1c0c29c42ad8552 0x1ce2166c2410fa6 0x9ec39c42d184d6)) (q (w 0x131c054850a85a7 0x75c10d80910ef6 0x1dea16ac24f0496 0x11cc22f8199009e) (w 0x3c3bb815d05aa 0x98416986a30b46 0xa740d6829904fe 0xb4c3fb800f845a))) (q (q (w 0x1772169c22d053a 0x3426342d58856 0x7e41a880f885b3 0x103c08c869f0856) (w 0x3cc0b682d50792 0x1a8c2aa82d30196 0xa5c13f827b05b2 0x10400c822d0fd2)) (q (w 0x17e405485fc81f3 0x10ac31e85790a22 0x5b416a80f9035a 0x1d84065822d0d46) (w 0x155402082d301e6 0x10bc2ed40f98032 0x15b4341852485ab 0x98421785770572))))) (q (q (q (q (w 0x32c07980f90ec2 0x10411686a305a6 0x752178c5550032 0x17e217ac10f0226) (w 0x15dc2b685250bfa 0xbc414b81ad085e 0x3cc3b080f905aa 0x155435182d30196)) (q (w 0x3e600c8041045a 0x92a169c0f30da5 0x57405481d70d0a 0x15ec289852903b2) (w 0x10ac21285e5025e 0x32c07782610ec2 0x3e42aa829d052e 0x10411682d30792))) (q (q (w 0x38c26942d58032 0x14ac31d40a38146 0x126c3b086ff0146 0x80c0fb811b010a) (w 0x155414888570056 0xab416c873b035a 0x73c0e480f905a6 0x64020822d05aa)) (q (w 0x2a40eb84c48057 0x14a40ec815d0bf2 0x1794097857b0a26 0xa643b0842b084a) (w 0xab416c873b0056 0xb540d681c9039e 0x8b42aa83c905a6 0xae07c80190082)))) (q (q (q (w 0x1124306815d01b5 0x11ba06dc44d08be 0xac14340e382ba 0x78c390402b81f2) (w 0x1eac31181c90362 0xb342f240f984e2 0xa7414b803504d6 0x201416c41b1845a)) (q (w 0x6c40e481cf101a 0x8b416980f9055a 0x6c601580190082 0x1d1c059815b1061) (w 0x9c408086230126 0x9c40f6822d0c8e 0x1492080c22d0f56 0x10f405380c5085e))) (q (q (w 0x66c4068461048e 0x86c10e811b0286 0x3cc17a87610202 0x188c14c81ad0196) (w 0x8b42aa82710f56 0x6c401580190082 0x169c0da84da8057 0x6c4015828682b7)) (q (w 0x9842ab85f88057 0x6c622680db08be 0x142428f80a90d6d 0x147a0f6c0cb01de) (w 0xd5c39d85090152 0x61c0d681cf0e9a 0x7b414c829d04c2 0xb4c26e804d0362)))))) (q (q (q (q (q (w 0xd42d642ad845a 0xb5611682cd853a 0x7240e7839106ad 0xab42b880f905aa) (w 0x16e400c822d0aaa 0x36c0f640f98b7a 0x3cc13084dd0ec2 0x1684116829d052e)) (q (w 0x3c21185c281b7 0x1d0a007c0f30ac6 0x142414c860d0152 0x17e435181ed08b6) (w 0x13428f85c30362 0x6b400784dd0846 0x8b42b8815d01b6 0x3e42df85bd0032))) (q (q (w 0xac2aa80410b42 0x643d582cc801f 0x71c168835681b7 0x8620d8c0f30ac6) (w 0x12a4138814305ee 0x6c426e80cf0532 0x8b435085090a3e 0xccc35e42ad8032)) (q (w 0x50c1ab82470316 0xab401a8101043a 0x36c0d882f50b5a 0xac2d080f9001e) (w 0x3e00c8041045a 0x27a015c36502f9 0x10942f285690dfe 0xecc04c82628083)))) (q (q (q (w 0x27e212854e8133 0x36e0e781870e76 0x10943f080410fe9 0x36c1448203035a) (w 0x61c2aa82d30ec2 0xa640078099053a 0x10942d540418032 0x3c04c804101b7)) (q (w 0x5540cd40418032 0x183422f824f049a 0x2a435b8449089a 0x147c39d8509019e) (w 0x15842b8835709ba 0x16dc29d85930b42 0xb4c0e787610082 0xa640c382610aaa))) (q (q (w 0x10600c829d035a 0x5f407cc1470ae9 0x6414c856300ee 0x15b442380c48203) (w 0x10bc2bb85650a4a 0x4040518761028f 0x10414c8261001e 0x40600c86a30aaa)) (q (w 0x117c1bc875b0335 0x31431b844d0566 0x13428f80a9019e 0x5340a187f909ba) (w 0xd5c2df85090ac6 0x4042d085610ae2 0xa640c386a304f6 0x1554020829d035a))))) (q (q (q (q (w 0x10414341018032 0xc742e141b18202 0x10408081b1055b 0x40636483048083) (w 0x5b442586cd0c3e 0x6c61d9826306c2 0x12f400181310d11 0x187c1d5835302ea)) (q (w 0x73c0e4841f0662 0x98c1b081b10522 0x6cc25b41758766 0x1fac3fa41b3876e) (w 0xa5c0d980c10702 0x940f78106859b 0x5fc008813b057a 0x1740cc819b0a9e))) (q (q (w 0x6b40e781c900b6 0x1134222845f059a 0x14a405480c50c6e 0x16ac27487e10a26) (w 0x1d4c2bd854d0ba2 0x5d421584250bca 0x3bc065800f012e 0x155402080f30ec2)) (q (w 0x9840a341078032 0x1d8407780cb052e 0x642aa804101e6 0x99422a4147820e) (w 0x940aa8441049a 0x5fc008813b057a 0x16c02e819b0332 0x1134306844508be)))) (q (q (q (w 0x15b431b80c50892 0x166428784e50a4a 0x169c2b285450b92 0x51c0d6842f0aee) (w 0x1d8407780cb012e 0x3cc08382ff0aaa 0x1d0a008c0190082 0x96032829702a6)) (q (w 0xecc01282910175 0x18c2012c57102da 0x158401285c304d2 0xf3a012c5090ae2) (w 0xebc1bc805b86fa 0x48415983ab0b76 0x18dc16781530236 0x1fe42e981990336))) (q (q (w 0x117c01285bf0bce 0x1124226860d0876 0x137428f81ed0152 0x16842b085710a12) (w 0x3bc07987610022 0x155400780410196 0x1b343d240118032 0xa4c1b0810500ca)) (q (w 0xecc04c826301e6 0x3c2f28237047a 0x15d400c80110482 0x4600c80110482) (w 0x151c1d683370149 0x1b043f481050a6e 0x3cc0e9856305a2 0x114c0b58064804b)))))))) (q (q (q (q (q (q (q (w 0x1792020c0250f56 0xa5c135853910ea 0x1fa4381829d006a 0x106020830b0082) (w 0x9ac02ec09f06ad 0x73c0e4816d0133 0xa6401a860e813f 0x27e020816d013e)) (q (w 0x188c3c981fb0d01 0x72413883b30836 0x3c0088041039e 0x4404f85e50032) (w 0x137a04fc019001e 0x1f42a380a581ba 0x2ee057853904b6 0x2ec051807d0a71))) (q (q (w 0xa343a083570ef6 0x1d8404f821f046e 0x1040d681cf0392 0x642aa800f004a) (w 0x10bc2e540258022 0x4141ab82e30a6e 0x9c4135826d0083 0x1b6419b885080fb)) (q (w 0xa5c07981d5013f 0x64007807d0532 0x10205dc0250022 0x1f4436823708a6) (w 0x6400780bb046e 0xa1a020c0250022 0x9413882ad04e2 0x16c203ec0190022)))) (q (q (q (w 0x10bc2b2852509c6 0x54c0cc8461087a 0x15543b083950de2 0x43c14b81ad0532) (w 0x10411e87d100fa 0x640078011004a 0x1bc4345844c804b 0x158428f85ad09c6)) (q (w 0xa6414b81ad004a 0x8f43e8876100fa 0x15540088041021e 0x4600783950032) (w 0x961d9807704c5 0x1063f481b305b1 0x61c082802b0a8d 0x1792015c1f70082))) (q (q (w 0xac012829d03b2 0x3c008822d05a6 0x29426340418032 0x8b4051873b0f8a) (w 0x296295887280fb 0x8b4169876100fa 0x33c284407d896e 0x13742af873b0177)) (q (w 0x1f42d0851f06ae 0xb5c25b8041035a 0x214048811b01fe 0xac10d82190d72) (w 0x155411682d3004a 0x9600c800f0022 0x1dc131836505b1 0x3fa015c27f04f6))))) (q (q (q (q (w 0x86c10c86b90122 0x87441f87468083 0x135c05484d080fb 0xa1a07fc56d036a) (w 0x44116802b004a 0xac1568019001e 0x3c008822d004a 0x31c31e40258032)) (q (w 0x46c0ca8461087a 0x86c10c8153010a 0x41419881fb0756 0xecc131841f0836) (w 0xa64065855502da 0xae14b81c9035a 0x21408d80a50ae5 0x6b4065821b0432))) (q (q (w 0x3cc3b0802b052e 0x8b401285550532 0x29600c800f0022 0x1b8c083c3530da1) (w 0x4ee11686ff0d76 0x4ea0a3c5070add 0x8b42f0854703f6 0x72401580a50bca)) (q (w 0xa640798761052e 0x3c008822d004a 0x1372015c5550032 0xa1c2d0857103da) (w 0x46c0cd8461087a 0xcc4020807d083e 0x6040c588510d9e 0x6b43b0802b03aa)))) (q (q (q (w 0xa64349829701e6 0x8b40078555004a 0x126a012c0190022 0xd9435783a904a6) (w 0xb6408282a906c6 0x12e2015c26b04da 0x46c05884850abe 0x1ae412d8625010a)) (q (w 0xd203ec21b0432 0x78c40685390c46 0x32c0d6807d013e 0x191c0158299052e) (w 0x44116800f004a 0x1fdc14e40258032 0xae087822d01de 0x97a03ec2d70211))) (q (q (w 0x118421e8489018e 0x1f43998153033a 0x214048811b0252 0x32c118821b0432) (w 0x66c304802c8123 0xb63b082670a3a 0xbb416780f90755 0x117c0ce815302b6)) (q (w 0x314137844d0916 0xbfc016876101fe 0x51c3b1850c813f 0x10f424480c50a0a) (w 0xb404f819b08c2 0xbfc3f7811b0252 0x43c08682890ec2 0x75c2a1402d8196)))))) (q (q (q (q (q (w 0x7b405480910892 0x16fc26e85090ff2 0xb42d085710a3e 0x1d84116829d0362) (w 0xac14482610fa2 0x6400780110aaa 0x1fdc012810f021a 0x44012810f045a)) (q (w 0x1fdc14b402b8032 0x94087822d0056 0x2162015c0190022 0xa7401a85b510ea) (w 0x8b4088810d039e 0xbac01c402d84e2 0x42405981730d9e 0x1f40868271005a))) (q (q (w 0xb6118822d0c8e 0x87404d86e90ae9 0xa5c0e7814d0286 0x154015802d0532) (w 0x4411680250fa2 0xa5a007c019001e 0xc4420e40118392 0x13c2012c3eb0033)) (q (w 0x13b2015c0df01b2 0x13aa016c0df01d2 0x140201ac0d901a6 0xd601a84ed01c2) (w 0x2a01cc3b30e29 0xad42ea400b8b96 0x1f61df879e80ab 0x1c7a048c0b7083d)))) (q (q (q (w 0x14dc24e409f8452 0x13fc19185b4814b 0x2ce41586b28163 0x31606e80e709d9) (w 0x31426980d9099d 0x34e1158606818b 0x192206ec2810e21 0x1e7407a40df856a)) (q (w 0x2aa070c1c70316 0xecc3f940ab8226 0x3be087847c81cf 0x3e62bd815d0bbd) (w 0x201207fc10f0fe1 0x43c41a410983c6 0x9fc00841298456 0x4ee38783c28023))) (q (q (w 0x86c10e81431019 0x51e13886230f56 0x4340e783850ca5 0x56e0c581d482ab) (w 0x20e24d80830f85 0x16c20bac5fd0331 0x119a0bfc4fb0646 0x81c194419584fa)) (q (w 0x2ae0b680aa8363 0x85a039c07500e5 0x5b40944075871a 0x6ce08a880a8253) (w 0x1fc20eac23307d9 0xd741d841d98466 0x7be08a834283db 0x30210bc16d10e9))))) (q (q (q (q (w 0x43c0ea40c18fd2 0x76608781d883ab 0x85a0f7c28503dd 0x151c05242178222) (w 0x107436487ce814b 0xcba118c1170c3e 0x6040bb424d87d2 0x98e0e6832684bf)) (q (w 0x18da132c2270805 0x1d420342678152 0x1d611781f70406 0x40a134c2fd0ec5) (w 0x4b41c9410383ce 0x137405d851e84df 0x19f415140bb8146 0x34e06985550386))) (q (q (w 0x1422146c27d0c35 0x9f41ab4293819a 0x9f40db82968547 0x3fe11580fe8553) (w 0x96215ec7a90349 0x14da0cfc219033e 0x20340cf42cd82c6 0xac0168518833f)) (q (w 0x5c60b886dc805b 0x39e32d818301cd 0x1cda050c4170141 0x1e142bf42d183f6) (w 0x16243ae856a85a7 0x3a426742d58b16 0x52c16640e981d6 0x2fa075c1a90356)))) (q (q (q (w 0xd941ec40bf815e 0x6c442641ab86c6 0xb8e18b867885af 0x1f4a175c1890085) (w 0x21141c083750286 0xd841b283a685e3 0x13dc06a851e85eb 0x9e439240c5818a)) (q (w 0x13dc07284dc81ab 0x73c3cd40e581d2 0x2144172854a81d3 0x74c33e42e585c2) (w 0x65406a835685ef 0xe3437b40d581d2 0x4441b18022832b 0x71418142fb86c2))) (q (q (w 0xbf61d986cc838b 0xbe628d82f90a49 0xbfe21784330b19 0xc0e2d0842b0b51) (w 0xc1e1ab842b0ee5 0x57401d842b0b79 0x1352185c2490aaa 0x168218ac4e10242)) (q (w 0x4842b240db81b6 0xa1c15643178baa 0xab624a84cc850f 0x188c193c3b30f45) (w 0x4ae00d812a8653 0x1552195c08b0c2d 0x69c2aa40eb81d6 0x1c2a19bc045009a))))))) (q (q (q (q (q (w 0x8e43824343871a 0x82416b8516868b 0x2b609080ac8413 0x4d216bc04f0c91) (w 0x8e43bc401d803a 0x8040d34135847e 0x9ac0394347834a 0x164400f8095001a)) (q (w 0x4a42f0880d0436 0x1bc2006c22f1002 0x7e3d582710472 0x7c11c86230599) (w 0x7e3d582710f76 0x1552166c04b018d 0xd260d681b50daa 0xc9611483250811))) (q (q (w 0xf6034803d01ed 0x31a1a5c04f05dd 0xd86024835d909e 0xda600180090129) (w 0x1aa1b6c3bf0e7d 0x61c0e5403d807a 0x252035c3bb10a2 0x8cc10d412b8256)) (q (w 0xbfc37f858e8397 0xf6c1a8867686e3 0x5dc38081bf0b12 0xe340a9858b0232) (w 0x1e040dc808286ff 0x1ad41ec838d07fe 0x17e21c8c3eb07ba 0x1e040dc8555013a)))) (q (q (q (w 0x17a43668195035a 0x161c1c883010f46 0xfac20f858305fe 0x163c213841b07d2) (w 0x6e400743938ad6 0x20840a58781048a 0xfac2c387a30d9a 0x88c0f643958836)) (q (w 0xb54111c4f10442 0x162c2aa800f027e 0xb6c172817b0372 0x16241c682b10f02) (w 0xf7435a83d90ebe 0x103c1fb855d072a 0x15f429885850b0e 0x107c2c182ff085e))) (q (q (w 0x109c20d83e907d6 0x160216ac56b0b1e 0x162423084890df6 0x4642c583730726) (w 0xb1c18084d9057e 0x6e42aa83e90afe 0x107c2f481950f02 0xe443d186cd07d6)) (q (w 0x109c2c7841b05aa 0x1ac2c182ff0b0e 0x17a436681950f02 0x161c16a83910f46) (w 0x106c1f5858305fe 0xb56213841f0b1e 0x1554167809d05d9 0x1e042c581b910a2))))) (q (q (q (q (w 0x1b342bf81950726 0x1e8c2f484630912 0x12cc25882f30602 0xbfc2c382d50722) (w 0xfa41f5841f0b06 0x2762c784270836 0x107c2c3875f0c3d 0x163c213858305fe)) (q (w 0x1e0419981b285ab 0x27416a85e9032a 0x107c2c182ff0b0e 0x163c213841b07d6) (w 0x4fc1118842813b 0x1554007858b0ad6 0x6040dc82e50de2 0xac43c082db02f6))) (q (q (w 0xf643af8589071a 0x15741ca83dd0d6a 0xf941f583e9013a 0x163c1fb841b083e) (w 0x16142c38427081e 0xbfc217857d0a62 0x17a4204409d8b06 0x5ee10181fd0cc2)) (q (w 0x3c2058821065d 0x1cb40df814b07d2 0x163c111c38d07b6 0x160c17f8587084e) (w 0x18c4054851885ab 0xd441f084c1087e 0xc0403281df0b16 0x109c2c783e507d2)))) (q (q (q (w 0xb6e2c182ff0b0e 0x3c39a82010349 0x10642f48409048a 0x5ec130820705b6) (w 0xf6c0c1810d0b0e 0x162413a856b030e 0x163c2c182ff10d6 0x109c04e82850a06)) (q (w 0x1b342c387d88403 0x2742c182ff030e 0x12240684207884e 0x162c1a8836b0946) (w 0x15fc032811b066e 0xffc18087c309b2 0x8042ae820707d2 0x21ac1ed858906fa))) (w 0xbfc0c1818704ea 0x2740bd82f30b06 0x1962c784270b0e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028404384168011861222355525255174),(3,1026919682631073927),(5,1080962878159519856),(6,9187564022332975931544),(7,1425561),(8,1139543209829400749),(12,9335174031757284933784),(14,1035927981128999055),(15,76473745438471547291828399),(17,8560329705972183711912),(18,9335174000970690896024),(19,1026919682966642856),(20,954875282531164297),(21,864774697848676383),(22,105563317608481),(24,828762948562706598),(26,85772108308513),(27,13208350699117684908079),(28,9335137998015349399721),(29,9150639005139001606187),(30,515041091276092816812334497928),(32,828762948696744074),(42,8855473044873370263623),(43,842273197621723275),(45,13577853039093062697008),(46,138550546104488),(50,1062964423910858816),(53,139103992946861),(56,10551803340134145040398),(57,103366643605651),(58,75264524470952838343073969),(59,1139535513248047272),(61,1085494517749383337),(62,9335137994164172882093),(65,69520097645399546329940136),(72,9335115454173991379099),(76,9298028311794096111784),(78,129755258519616),(79,1139547609419407541),(80,9335137994166387581104),(81,85771571437601),(82,76472970675220451356410024),(85,139104395731117),(86,31131869222130632009891854),(88,1134990677303369817),(89,343046002946017638736012063498856568250518),(90,9335169500120178032760),(93,10470162465),(95,8117414171977022865548),(96,76171514199765411257778348),(98,10201727009),(100,1288114707659669518),(105,8892199938872944361518),(106,9187564022331163779168),(109,2064462),(110,1139516820946133137),(111,255042247670909129261354000398),(112,76471679380611795522953368),(113,32340979549720044529565710),(114,83572547919905),(115,76473450479738993235148974),(116,1121528811319795872),(117,68915671633582328581832750),(118,1121528813870317752),(119,1022419382344016041),(124,9298212957725321977899),(127,1040437629278412969),(128,76473708761174325740503184),(129,842273747645841542),(130,124806650757288),(131,132506923614413),(132,8633945524040772264110),(133,99515601338502),(140,1917155),(148,1121528811319910569),(149,6752296554381175873682),(151,8633945489401927565418),(152,819750800968704134),(153,1121528812863299737),(154,75264044855604722401665196),(157,9335151511563211866289),(158,108202698242195238399959087),(159,19940691831599649017217128282678812719),(163,76471679376112044857458838),(170,9298244509318174482601),(173,8855504605810728960144),(175,2170465435547780508135207559380998),(180,1103507265045233832),(182,139104932995265),(184,129207784300683),(186,14508844018487257410519054),(187,1053937981860438154),(188,4746653355894328173782950527434919),(189,76473745632148873069174965),(190,8707921672960839467182),(191,1080947480969617497),(201,3288653839),(202,1121528812863414441),(207,4624854911611423452702424729747624),(213,16175112400),(216,83568722632727),(217,1139543209426657434),(222,824254950418817166),(226,1085494517279613073),(229,1121496924475957398),(234,1121515066954801321),(236,1121523313292009641),(238,74960522106096258303393944),(242,828762948898177171),(244,102266796671155),(245,100067639189650),(246,307042983687456028022492430370),(247,1139543208688459933),(252,16644882534),(260,12215058455),(264,56826413437437686773571754),(267,9187564022332774514857),(273,76473745654671270527770793),(280,9335169526509195460789),(289,93698687838172068329078806),(291,869297544769151130),(294,9335174032308987035800),(303,1053939631262097546),(305,869295344739156113),(306,1139516820879220896),(307,198094285153408133201679065105),(308,100949475365900790123339790),(311,74962256293718160435437736),(323,2064624),(326,869290946961080477),(329,702614320642777113),(337,7121294491748782022752),(340,869295894897729693),(342,195611453197918226425913270294),(347,120959836307539),(348,8855491099955487432747),(349,891425031574052344718489354278),(350,8633913992795529773222),(352,1044962121707233446),(353,127008761258150),(357,2213875031462549700630),(358,10551893412126692392977),(360,139102986346675),(361,126456722677824),(362,1062964423910826048),(363,217903743965704388027491803161),(364,8412544060560386654376),(367,114912589840528),(369,623997044287575777869322453192),(373,918831641232777354),(376,623997044324487282064853745838),(378,15772459210),(379,1085473625216385169),(380,131947905556510),(381,127008962429102),(382,1139543212648112304),(383,16107700321),(384,1085492868750647441),(385,2031694),(387,136351522848936),(388,990908479811305618),(389,1117021362125758507),(392,1121530462466408600),(394,8486322008206566809616),(395,8855473083357954695207),(398,16107151456),(400,16644243545),(402,1121515066753458342),(403,9335137998015148130492),(404,1139543212648104124),(405,26599578080260235488083993),(417,1121528812863496361),(418,1121515068766822581),(419,8597218666330316988586),(420,8523224524998146662417),(421,12322785372643577421855),(425,1884387),(426,1139547057717362845),(427,98967590600800),(428,29922832695026112912244742),(430,14508844018487257410486286),(432,14508844018487257410486289),(436,10201784459),(438,1139543210836074669),(440,1099005315557818465),(443,1053969871657287846),(447,60152617726016580695158018111316246592),(474,128104850071694),(481,9335151511563211866284),(482,1135037413930541228),(483,1135039063399170220),(490,130307833077937),(499,13724936103172250435636),(505,138554908508340),(506,8633913992245169733770),(518,24181431311148993462222862),(531,2064576),(538,3416435),(539,15089887040847405711394),(541,3481969),(542,3514655),(543,3547451),(545,14295900304),(551,7121285487298574753916),(552,3547423),(554,14499591230488700059682),(556,69823878667341090608521391),(559,3481903),(561,3547439),(566,3547447),(573,3547457),(575,1085496717980688557),(576,106114683740217),(577,3383631),(582,128649773473888),(584,3514711),(587,10551803352778528759833),(590,1139516821147631786),(591,3449191),(592,3481959),(596,72542670448848202592682128),(597,2973999),(598,35062833747485956266934319),(599,3481963),(602,76473745650166568704188588),(603,129206173802669),(605,35062464555869065940647974),(606,1085497268072218825),(613,3416427),(614,10551893420373096783894),(631,1139539913509134509),(634,52780920479769),(650,1080944184179867760),(656,1139547611097038878),(661,14508844000472858901004302),(662,1121523315305357481),(663,16443244725),(666,1116972981198831736),(670,80273610948704),(671,26296350451642499535708185),(672,3579060201952221806617),(675,1026919683100868776),(681,1139547609419391129),(682,1425454),(685,9187528012779088347305),(687,23878056036510077672480790),(698,2031856),(711,2031808),(712,1121502422369714342),(719,869297544702107818),(722,623997044324275582642374926505),(727,1053937981860438171),(738,134702322532448),(752,16711983288),(754,2064632),(755,783705507583754289),(756,125359158403281),(757,2941231),(758,783720353071489158),(760,11142297321521979711530),(761,828762948495417479),(762,14206428078128464511811598),(763,101167352135703),(765,1062978716488294539),(768,1139543212648317130),(769,869297544769192109),(770,3481935),(773,3449143),(774,3416379),(776,12886425658),(777,16980418780),(778,3449175),(780,26296202859679909463449626),(782,1139516820342284448),(783,139103523545288),(784,1139516821147631770),(785,16980418748),(786,103366643826827),(787,1139516821147566234),(788,70126220951324129169359015),(789,1085473625686343855),(790,18136064262251954405949466),(791,18136064257745605194104854),(792,1414163272303042586),(798,2031646),(799,2031729),(800,16644489270),(801,1044962120432017583),(804,26599578080260235488075790),(805,132505715417264),(806,3449203),(807,173180866805810),(808,842261651407437968),(810,102816753819802),(811,1396148323836420118),(816,139104060407989),(817,103915594293390),(820,108207347222533174555312166),(822,1085473625686335657),(823,1044962122311188519),(824,1139544860908855483),(825,1026942225639637192),(826,1026940026280837319),(829,1058442130840731787),(830,106115020226720),(831,106115221528736),(832,1139540460714811570),(838,16926990841650492131688462),(839,1085497268139204777),(840,1121528813870252208),(841,869298094524833945),(842,132502963167313),(843,134702725243050),(844,10551803340134145040406),(845,139103993348301),(851,9187577559523492823249),(852,10551929453568162258970),(853,1121523315976634537),(855,127558852821192),(856,129758143275051),(860,101167352135815),(861,1121530462130938039),(862,1139540462862344379),(863,1630397080600928354),(864,1085473625619144864),(865,626472924403067052013064569032),(866,1085496718383251629),(867,1121528814205984944),(869,1085473625686147217),(870,132506990485680),(874,1040432681274704047),(875,70729097265498520244568235),(879,1121502422705299632),(881,1121521666105114777),(882,1135044011470029001),(884,1121523865061171353),(886,1139539913106481325),(887,1139547609687875765),(888,846779546498138282),(892,1121523315305275561),(895,1121530463808970936),(896,1121523315976298665),(897,869297544769175725),(902,10551929453568162258958),(905,1121502422705299616),(906,1085497268072095913),(909,76473708756678421285118124),(911,1139547609419415733),(912,8633923006042299809964),(913,139100771664029),(914,1121502422705283232),(915,1058449279075868826),(916,139104060121269),(917,1103488024195801264),(919,16926990841650492131713038),(920,2974031),(925,106115020071065),(926,96768767647783),(930,134702389682322),(931,98416425255046),(932,8412584591307564245134),(933,1396148323836420134),(935,1053944573828915243),(937,15369437304),(938,1085473625619234989),(940,1072111691360620170398830813226),(943,1121528814205796553),(944,9664061455),(945,12322888959833724805134),(946,1035927976296177703),(947,12886081569),(948,702614322387607579),(949,1085496717980573866),(950,1966110),(952,105557411618831),(953,1116991675178483832),(954,68915892971992665942253714),(956,8412526042313250930856),(958,6936818046562150334610),(959,1139547061005811892),(960,864790096045736000),(962,1035933472713662528),(963,102816753819818),(964,9335137971074227364009),(966,9334894774494990540970),(967,6862977020473640075402),(970,1139543212648366256),(971,1085473625216540847),(972,869297544769216672),(973,1121502421899878560),(977,1139540463399272636),(979,9187577558973266985127),(981,1139516821147680944),(983,1139532212565377168),(984,9335137998015349260457),(985,96768768688143),(988,9187347846252058771629),(989,9335174003719671251113),(990,1121523865061171383),(991,1139544862318485692),(992,1139516820946280621),(993,837770698043064486),(995,76171514199766510232502441),(996,127555698098265),(997,16711983256),(1000,106114214731921),(1003,9187564045974489211056),(1004,1139544861982884040),(1005,1612347497450889254),(1007,1139516820879220912),(1009,8744810635517526139046),(1010,869298094457921712),(1011,96768767614991),(1012,16175112368),(1013,1135033558256771143),(1014,75264635363083714307678358),(1017,8707921672960638042284),(1018,86),(1019,6863017558368784359593),(1020,79172421288017),(1021,74962256307231708096618664),(1022,1139544861445783740),(1024,9187564022332975931565),(1031,869297544769167533),(1032,138554908500148),(1033,869298094524981417),(1034,1121502422705234089),(1036,68915893003520062491336849),(1037,846779546699481258),(1038,1139547609755197624),(1039,101167351849095),(1040,136903225057464),(1041,1049434931854647462),(1042,9298262511619103187123),(1044,1040432681274720431),(1046,7121285486749288890539),(1047,977369639960068230),(1051,2064414),(1052,1135044010865787060),(1056,1927573629823279130),(1061,1139543212648169648),(1065,76473745668180420343922876),(1067,103916131229862),(1073,14508844000472858901004305),(1077,1121528813870096557),(1081,16912228382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e02068c00f065d 0x163c0bd806505aa 0x19604e8587084e 0xe343c0861f0cc1) (w 0x1941ec875f06da 0x161c2c182ff013a 0x1f62032c4270b1e 0x16fc3af84270b72)) (q (w 0x163c03284330862 0xd5c0c387a2813b 0x1d7c1c6809d07d6 0x109c2c783dd07b2) (w 0x10cc21885bf0b72 0x99c308409d80ca 0x7bc13a82b50a12 0xe041eb87a30b76))) (q (q (w 0x16e4213858f0716 0x27417984310b7e 0x13742d0851f0b5a 0x7be3b380650866) (w 0x22c308815d06b9 0x16f419984f70366 0x1ac20f8555001e 0xf6c0d681870372)) (q (w 0x13743b3804b03de 0x16b421885bf084e 0x19421985a10a3e 0x14bc0bd841a8367) (w 0x10cc2dc84270b1e 0x88a0bdc09d00ca 0x10cc21885bf0b72 0xfa418081b28373)))) (q (q (q (w 0xd5c21885bf0b72 0x163c213809d0372 0x6ce032843302f6 0x106c20c81870141) (w 0x5ec0dc83570366 0x10c42dc85bf013a 0x109c2c780650866 0x11402780ea80cb)) (q (w 0xad41bc85ba813b 0x13d414540eb8566 0x181410682ef0326 0x124c247847b08da) (w 0xc7c17980eb0636 0x2340a28261043e 0x7f41ab82330ac2 0x101c1df85e9083a))) (q (q (w 0x1b8c27b85ad07a2 0x10c42df83bd0d4e 0x1941b284270b06 0x1bc2075c5a10b1e) (w 0x11242b884cb0d7e 0x22439780c703be 0xd4428f85610096 0x87c2dd84f701ca)) (q (w 0xafc1b981950266 0x13742d0864b1042 0xd5c18082b10232 0x3ac20983eb07d2) (w 0xd942c783d507a2 0x16f41de83bf075e 0x160c21885bf0766 0xd5a072c42700ca))))) (q (q (q (q (w 0x3ae37181330aa6 0x10140fe838b0ff9 0x2a430c417b8812 0x96c308819383be) (w 0x15841a083330a12 0x7f40fa8229083a 0x3ac27b80d7043e 0x10c42df83bf077a)) (q (w 0x163c213806506ca 0xcaa0cac52f0b06 0xad414186110ed2 0xc442dd841d0dde) (w 0xc7c2d681950dfe 0x147c06b852f02f6 0xefc1de80eb09ee 0x1941b284310b7e))) (q (q (w 0x5ee2c1858f084e 0x13418f80df0b59 0x155420584dd0b76 0x52c0e8811906ea) (w 0xe341ef8143037e 0x147c06b817b06ae 0x3ac27b80e50766 0x10c42df83bf077a)) (q (w 0x109c03283650b06 0x15aa026c5a10b1e 0xccc281825b0326 0x107402684330682) (w 0x87c0158581084e 0x8a42ae823b03ea 0x7f402684330b1e 0x13421985190a5e)))) (q (q (q (w 0xb4c054854081cb 0xa0c2b585030a32 0x13c4188841d0dde 0x10241b886e30b02) (w 0xd942c7852f01ca 0x109c03282ff077a 0x1e12072c04d0866 0x19a2075c2b306e6)) (q (w 0x15543f187010236 0x1e041d9858b0b1e 0x109c17f83bf01ca 0x50e026843300ca) (w 0x6f40d3805706fd 0x12bc0e881430aa2 0x1dc424784d90942 0xc6c05380450096))) (q (q (w 0x46407585410c92 0x3943c0838d0766 0xbfc0328427077e 0x25c01683230b1e) (w 0x160428c808b0afe 0x4ca02bc04d0866 0x15c278408b8dc6 0xef407287810116)) (q (w 0x13417f8433077e 0x163c213806506ca 0x15e0fe841c809b 0x12ea032c5210a4d) (w 0x19ba045c12103be 0xecc36140978566 0x3ae3a481a881cb 0xa5a099c22b1025)))))) (q (q (q (q (q (w 0x9ac4078133033e 0x740d24143822e 0x1e40f5401d834e 0x5ee0c2877e80f3) (w 0x106a0cac1130969 0x16ba0cfc2730d2e 0x1ca43c386550766 0x6e611b862a8367)) (q (w 0xa6c14c814b004d 0x6fe0b68568837b 0x7b20e8c67f0099 0xac2c141ed85ba) (w 0x63420b83c48057 0x7f6055857483df 0x50a100c04d0bca 0x9b41084143844e))) (q (q (w 0x81e40781b702c6 0xa7c150839b0b2d 0xa416280688423 0x1ee40f540298562) (w 0x97412d825f02ee 0x7ae0a9840c80d3 0x1dfa0bac04902e9 0x208c41c419f833e)) (q (w 0x88e2f085470246 0x9543a380330671 0x1eac14b82e31022 0x4a437c814d071e) (w 0x84c2f0801b03c6 0x972114c6bb0f7a 0x60440c8051005e 0x151c381880f04da)))) (q (q (q (w 0x178400d81e30452 0x20bc25442298426 0x1c0c40787551032 0x6c0f181e70a8e) (w 0x8a611482130bc2 0x17b4028802f0c4d 0x178414387bb1032 0x6c11481290426)) (q (w 0x1eac12982228037 0x43400d81bb102a 0x6e10981e30452 0x132028c2cd0b41) (w 0x207c10a81e301d6 0x3ae10985e10206 0x9dc1a080af0179 0x2fa05ec06705d6))) (q (q (w 0x3dc03182770682 0x13da031c1cd017a 0x16ec28f85ad01be 0xd740a98722817b) (w 0x15543b680c50ec2 0x9c438980f502da 0x54403181ad009a 0xb2441082a5103e)) (q (w 0x19c05b80f680c7 0x62c0c4825d083e 0x9e13a803d004e 0x78c01388190f55) (w 0x56c04880f4804f 0x5b412387ab0952 0x9c026803d84ea 0x20e40318007800e))))) (q (q (q (q (w 0x207c10a80850592 0x208407585e1002e 0x24c15380810426 0x9e0f181e70206) (w 0x102c412838f000d 0x5c40f80270812 0x84c41080eb0bc2 0x78c0818093054e)) (q (w 0x1c4c40c8650800f 0x79c13887ab00d2 0x34143801783c6 0x84c2f08093009a) (w 0xa72013c10301d6 0x35c01540639032 0x18c01684f70a3e 0x1492015c0cb018a))) (q (q (w 0x147c026842f001a 0x1f240a68546805b 0xa1c18d84ef0f56 0x134225800d0c2a) (w 0x78c15a802d099a 0x24c2f0802b010a 0x1752015c3530426 0x16ec217804d001a)) (q (w 0x13400685b0805b 0xb401585ad085e 0x3ac2aa80270126 0x1fac16b400d8206) (w 0x14a405885b509fe 0x5c02640278b86 0x24c2f080eb0b56 0x5e00681030426)))) (q (q (q (w 0x36a015c48d0b75 0x5e0068017081e 0x16ac072842f0b4d 0x178400385a1084a) (w 0x5c00683530426 0xa1c30f86ec801b 0xe2408c81050702 0x1c006837b06f2)) (q (w 0x85410981e30bc2 0x68a003c1030042 0x252006c775105a 0xe00181e7001e) (w 0x79c00d800d0aa9 0x84c2f0821503c6 0xc003400d809a 0x20e2001c00d0322))) (q (q (w 0x872003c233071a 0x151c11980070166 0x1f2a003c00303c6 0xa1a006c5e1046a) (w 0x80200bc5e51002 0xf43bf401b845e 0x6c381818b1032 0x9b408a810d03c6)) (q (w 0x5e00b8207001e 0xc00dc35501e9 0xa6414b81471032 0x151c099822b001e) (w 0x5c0f182710c46 0x1a016c5e50007 0xb41fb822f0ea6 0xb62001c0170006))))))) (q (q (q (q (q (q (w 0x42a003c1430246 0x9ac084817300e6 0x1d4c00382d90b3e 0x20e2003c22f07ee) (w 0x1ae4003810f0292 0xc2c886030436 0x10bc29e4007845e 0x5b431280730a2a)) (q (w 0x86c35c800704e2 0x14d2003c003045e 0x1894039853d0856 0xc35c821b000e) (w 0x5c13885e4802f 0x89c1834017800e 0x1c2f2402d8456 0x964113817a807b))) (q (q (w 0x5c001802d04da 0xc2001c03d000e 0x1e0dd81230456 0x18ac2ba4017816a) (w 0x5c0998773044e 0x179400bc42b03fa 0xa740e080a28063 0xa3401a80cb045a)) (q (w 0xe642ef403d8196 0xdac17684b7049e 0xbcc03082df0152 0x144c29485d906fa) (w 0x1b341ed83dd0af6 0x4b414380db084a 0x198c0d280450236 0xa741308183031a)))) (q (q (q (w 0x8bc36f87c10552 0x183424f86050062 0xc224844b089a 0x1c42944063836e) (w 0x114212857b0a26 0xf43e082a90cc6 0x6dc001822f0dbe 0x16b201ec03100c6)) (q (w 0x11417985a10ec6 0x18c1ee831c80c7 0x114038844d0c0a 0x1424065851f0b76) (w 0x1b540c686630b86 0x1b7c3e082a9053a 0xf42b881b7045e 0x18e2ba803d8006))) (q (q (w 0x19e2f2827f00f9 0xf403181b7022a 0x114406580c2807b 0xdbc14384a501a6) (w 0x13da031c5bb0056 0x5c40a980410a7e 0xad41a980630752 0x147c2d085ad0152)) (q (w 0x9ec13085710322 0x215c08d82790a12 0x86c04288290b76 0x1c1ab822703ee) (w 0x18fa020c03d0006 0x16fc143841b07d6 0x1a620d828680c7 0x89c020862b00c5))))) (q (q (q (q (w 0x10601e800706ae 0x4b4192867b0ff5 0x26c35d85e480c7 0x1f7c13c820301ea) (w 0x1c611381c30c56 0xacc1a4805b0c85 0x1fe413482ef0b76 0x16b402580710b7e)) (q (w 0x113421d86050b42 0x1041d784dd00a2 0xf40038357044e 0x10628f80cb010a) (w 0x1794195831f0d75 0x2a42d085ad056a 0x142427b82030b76 0x3cc3ef82970daa))) (q (q (w 0x147c02081c101e2 0x89c00185710196 0x10601e800706ae 0x11643d384290b81) (w 0xa642df88570406 0x16e40c880d3053a 0xf40038357044e 0x16fc3f6863e8097)) (q (w 0x10410d879703f6 0x1c1ab82270096 0x1fb40184041807a 0x10410d879703f6) (w 0xc4020404b844e 0xfac04d80188063 0x70c0188287013e 0x6602582270522)))) (q (q (q (w 0x15ea028c4250bb1 0x1fac27f85410152 0x109429485130b6a 0xc01886bb0136) (w 0x9e43ef804b0082 0x89c00c82970406 0xaac17483088033 0xcc08c83ab078e)) (q (w 0xbc00b826f0342 0x26c085832500c6 0x43c020803d0be6 0x1b540e181e50096) (w 0x5e1138019025a 0xfd41bd83a300d1 0xda4095881f0042 0x45c22c8003012a))) (q (q (w 0x20a40fd81c303ca 0x4b436a804b002e 0xc200bc2270032 0x215c10184590f4e) (w 0x5c069829d0532 0xf40c88117044e 0x8bc00682d8802f 0xc40038017007a)) (q (w 0xb6410b8286800f 0x3611783f70ea6 0x5e11780030f85 0x3d402180590051) (w 0xa741fb875306d2 0xa9411782970502 0x3c00181d5065e 0x1d642604019800e)))))) (q (q (q (q (q (w 0xac1f0815d079a 0x16fc2dd85bd095a 0xc00385550ae2 0x92c1a8864e8043) (w 0x15dc2ea82b90bb6 0x72c0eb8021085e 0x5b400385550032 0x8bc14b826103b2)) (q (w 0x104c077817d0006 0x49c3d383e507d2 0x7643fb8297002e 0x1c16c800d02da) (w 0x8bc1fb87530006 0xa5c4358082801b 0xc003810d0392 0x1b7a00bc00d045e))) (q (q (w 0x5c143827f01c2 0x8bc00381d1001e 0x98c062400d801a 0x342ba40178196) (w 0xd5c00885e48033 0xc006801901fe 0xb40e480668023 0x16e400c80bd0022)) (q (w 0x1684027800f0642 0x1c2aa800d0c7a 0x1b2c15185088023 0x32c06280cd002e) (w 0x13dc00c800d0c7a 0x460088007001e 0xcac15a80ff0bad 0x36419083030b66)))) (q (q (q (w 0x1444054800f09fa 0xb416c866d0502 0x179400c85cf0402 0x4421585790c7a) (w 0x360068003000e 0x21431e87610a55 0x7ec10c821b0236 0x32c3df81ad03a6)) (q (w 0x99413d87df02da 0x1c00682270aaa 0x32c2af85288023 0x36c08d8085035a) (w 0x86c3f28299084a 0x17140fd82030432 0x3411380070aaa 0x32c17b80c4802f))) (q (q (w 0xa6403a85e48033 0x3411382650cfa 0xc7c21280bc8043 0x179437f86bb004e) (w 0x641138555002e 0x5e003800f001a 0xec185842b0ae1 0xb442fb835c804f)) (q (w 0x74c07a8341004e 0x1f7c0b68011035a 0x89c2aa804f002e 0x3c00680190006) (w 0x36a001c021000e 0x21ca008c30302da 0x18f400bc51f02da 0x92001c0110006))))) (q (q (q (q (w 0x3c2ba828704f6 0xc0068227000e 0x137421584e68007 0x360548174800f) (w 0x1ff200cc1130f19 0xa52010c2a707d2 0x132012c1cd047a 0x4402640038006)) (q (w 0x9607980248023 0x1e8a010c2af0041 0x44c0d940298c46 0xbe1c080c0805b) (w 0xc613886230149 0x13da017c86b005d 0x14a019c0350526 0xc1201ac0050012))) (q (q (w 0xf7c1de8301057e 0x274397403b87b6 0x87c2d0856109ee 0x10639882ec807b) (w 0x2ea021c0890559 0x169a025c0c50e76 0x1b8c374405380aa 0x195c240863080ab)) (q (w 0x112c30584490c1a 0x15e0ff805680b3 0x1e6202dc6a90fe9 0x4e41b540638472) (w 0xb9c34840678282 0x130c1f340698d8e 0x1394024852480e3 0x10ac212812e80e7)))) (q (q (q (w 0x3f41ce4075809a 0x1c940de407d81f6 0x20e04484cc8103 0xaf2042c2fd064d) (w 0x92a048c10d0292 0x11b421f874b0e7a 0x5b427d409383be 0x256215842f09fa)) (q (w 0x1c9a04dc42509fe 0x9c433883c30666 0xfac2ba409d8386 0x6ec018809d0386) (w 0x19541998056813b 0xd4057877c80af 0xf7c0d4806101ea 0x15c3bc814f028a))) (q (q (w 0x206c227816f0e36 0x27414b829b003e 0x9c4311840f0006 0x7c0b18018803f) (w 0xf428f401f8006 0x169c241834a806b 0x10bc24c80530a4a 0x10bc0bf403d869a)) (q (w 0x10c2d3403d807a 0x2542178565062e 0xb0c01a803d05f2 0x9c431187f50c3e) (w 0xc2aa821f0676 0x9c414b8119003e 0x15942178560806b 0x5ac0558034807b)))))))) (q (q (q (q (q (q (q (w 0x1af431181bd0196 0x44c0c2877f0482 0x14098862103ae 0x640c082970efa) (w 0x43400f800304e2 0xd604d84f6800b 0x95c13881850d01 0x160018019000a)) (q (w 0xc43dd81cd0f5d 0xc37881bd000a 0xfac00cc2710c46 0x640fa831080a7) (w 0x1bc03f401980a6 0x8e410240578632 0x1eec0e680f480df 0x2dc02b806f0062))) (q (q (w 0x6412d82590102 0x14138862300a6 0x6f4328825a8033 0x9c400186f10c46) (w 0x1bbc01887bb039a 0xce2029c0050032 0x95c0048177074a 0x1bc4029874500f2)) (q (w 0x6433886bd0dde 0x1400f82710006 0x54c30582428033 0x48406385f50896) (w 0x1954199867080a7 0xc14c81dd03fe 0x15d202bc01904e2 0xc104406f8032)))) (q (q (q (w 0x1fe00c830280f3 0x20c106822500c9 0xc6c249845108da 0x1fc0fc8121056a) (w 0x1bc2aa80cb000a 0x1fd400c832100ae 0x13ca032c079003e 0x13e42768053009e)) (q (w 0x1554065827100ca 0x14e03c801f00ae 0x14c02bc0190c81 0xc02b40538006) (w 0xc6c159837680af 0x75c105846b0922 0x53c2ba87b10e42 0x73414b821f028a))) (q (q (w 0xb414b406584e2 0x194018806f03a6 0x9c43fa83210412 0xc00c8005003e) (w 0x6a002c05700a6 0x1600c8005003e 0xc0ee802d0ae9 0x9c400282990032)) (q (w 0x1600f800f003e 0x5b415c842f0e9d 0x139200cc555004e 0x10ac21784e702da) (w 0x155400c836109ba 0x9e21780748037 0xb613881950de1 0x3e2013c0270b79))))) (q (q (q (q (w 0x13400c8571084a 0x66013815d0322 0x47c0f081db02bd 0x14e106820b023a) (w 0x5b4074806300b9 0xc202bc04d0d82 0xa6414d87870296 0x1b0402b85e504e2)) (q (w 0xb42ba4031809a 0x64018802d850e 0xc60a9804d0006 0xb602680030059) (w 0x16ea031c01902a6 0x10942c9405180a2 0x196026816d0b3a 0x10842ce8271033d))) (q (q (w 0x8441d780650b36 0x132c026806302a6 0x10942db406f8892 0x7c422a40758ba2) (w 0xaec1078079894e 0x16ec015876500ce 0xc029811905e2 0x9c0ab80fb0322)) (q (w 0xfdc24f860b0792 0x134031816d00ea 0x50403c82ba8057 0x48401b8351041e) (w 0x46402982f10bb2 0x55c07d81910006 0x1d41fb83c9004e 0x19e026806302da)))) (q (q (q (w 0x127c305802b084a 0xac00285e48057 0x124063844b00de 0x13400c80310196) (w 0x1eac0e980068057 0x112c305820b043e 0x5b40eb80a70186 0x32c026849d0c4e)) (q (w 0xc08c82f0800f 0x1e621284dc80df 0x9ac14b806703a6 0x182c0318065009a) (w 0x73c3e34067893e 0x1343aa806700ba 0x6401580070bca 0x19e0a9803100c6))) (q (q (w 0x182c033821f00a5 0x17940328075004e 0x54c00c802b000e 0x13a2029c03100c6) (w 0x133406d406580f2 0x1c06580530896 0xc403180190056 0x10940df400782a6)) (q (w 0x13400185610c82 0xae04787f48033 0x1e0318019000e 0x9b404c40198c7a) (w 0x5c00c4031809a 0x1e026800700c6 0xda00bc0350099 0x15a200cc5f10bd6)))))) (q (q (q (q (q (w 0xd60018561084a 0xde00c837d080d 0x7ec37f8051006a 0x6b42f2805d0472) (w 0x14e02681c9039e 0xc320808f0c79 0x9c029816d0fea 0x18f2031c04d000e)) (q (w 0x64414c80cb0036 0x14026816d03ea 0x5b418381d3035a 0x724003802700a6) (w 0x6e031804d039e 0xa1a029c36702d1 0x33c00640638036 0x1d14004825e801b))) (q (q (w 0xc09d81950de2 0x240ca81e88013 0x6c0c880030aea 0x140f4400980c6) (w 0x13414b81f50006 0x13c06d401b8012 0x20dc01a872f00c7 0x32c2f28241002e)) (q (w 0x2414d8297043e 0x2600d81d7009a 0xc00dc27103d1 0x19e00481f7009a) (w 0x19c031c063106d 0x15c4215857880eb 0x484435805080f3 0x98412480e30512)))) (q (q (q (w 0x15ea03fc0350bca 0x2b2040c571084a 0xc40aa80510056 0x240eb8007009a) (w 0x55402e402b806a 0x1fc090827d00a2 0x20dc015808101c6 0x13403a8067006a)) (q (w 0x240fb826103ae 0x6c143402b804e 0xac0fb804d0006 0x10c06d40098012) (w 0x32c10f8241002e 0x48441b829b052e 0x6e02685e5006a 0x12c015c70d0fe9))) (q (q (w 0x1940248035009a 0x10942844043906e 0x10f4021404b8a26 0x7242f8805d08c2) (w 0x6c0d681cf03a6 0x6e01a8007009a 0x32c01980d901a9 0x48402680630bea)) (q (w 0x1c2f2806f00a2 0xd400b80890322 0x340254033906e 0x174032808104f2) (w 0x61c0e781d300ae 0x179402681ad0522 0xa74065802a801b 0x18c0ce8461087a))))) (q (q (q (q (w 0x6c0198241001a 0x20dc03780510242 0x64402685e5006a 0xfbc20e400d800e) (w 0xef418382b104f6 0x184c026816d077e 0x1c5433083068037 0xae00d804d02da)) (q (w 0x13413f827b060d 0xa5c0a7868e8067 0xa2021c04d039e 0x13c31e404b8d9a) (w 0x4840ef80e300af 0x1c540fc80030c82 0x10c138807904c2 0x340b68011004e))) (q (q (w 0x1041cf4043809a 0x38c04b82ee8083 0xe1403d82f300ae 0x12bc1ce835103f2) (w 0x77c12584730c0a 0x1904130827100f2 0x1340e7800302da 0x224064833880c7)) (q (w 0x114400b863d061e 0xcf42458025083a 0xacc01d82ef0886 0x444001816d0c82) (w 0xe72012c04d039e 0x4841a8819d0956 0x10416780248077 0xe1403d837305e6)))) (q (q (q (w 0x18c02b803b03f2 0x73c02183af0232 0x19040138011000e 0x134001800d02da) (w 0xa430f801a804b 0x1340b680330c46 0x46401181f88037 0xc32081910076)) (q (w 0x1340b68027000e 0x6c163800d004a 0x7e200dc00d004a 0x190401380070076) (w 0x34026816d0006 0xe741a780228053 0x6b40cc845b0996 0x1c0c8838307be))) (q (q (w 0x6c0128003004e 0x2ac01540238052 0x94026800d0c3e 0x6c01481ab0046) (w 0xc1c25e82308037 0x1340b680330392 0x1c8404580788047 0x7e41a8841b07ca)) (q (w 0x9c00481910046 0x1c0d680030c82 0x15c00d83af0392 0x5b401280330022) (w 0x1e2011c00d009a 0xf941f081df0e42 0xbcc20683970836 0x66422d84350046))))))) (q (q (q (q (q (q (w 0x1c0c881ad0392 0xc32080270012 0xcc02b801b075e 0x340b68011004a) (w 0x1cac1834023809a 0x5b401980ab0836 0x6c1d78023009a 0x340b6802500ae)) (q (w 0x1272006c011009a 0x10bc2b8401b8dae 0x10bc28440238aee 0x10bc1ab40258a1e) (w 0x6d418b400b8016 0xc0ce8199062a 0x652014c00d000e 0x10bc039402b84f6))) (q (q (w 0xee3b6804909ba 0x1340e381cd0015 0xa6c13f800a8083 0x10e143804d0f36) (w 0x22c10f83e5006d 0xe7414f83cb027e 0x116c1ad84cb0742 0xfdc2f883510032)) (q (w 0x16ec21785d48033 0x1263148374806f 0xc17d811910a6 0x2a43b640638322) (w 0x5c044835c80cf 0x32c349876d0076 0xfac1ff80410532 0x6b40068007009a)))) (q (q (q (w 0x8c03380250276 0x1340c880090036 0x10401d406f801a 0x117c0cc806307d6) (w 0x124037825108e6 0x8c0ef8019006e 0x4640d680070006 0x644004801b001a)) (q (w 0x140264009809a 0x183403382508037 0x2340ef865708ca 0x94078803a8093) (w 0x1db40ef80490d1a 0x6c01187f5011a 0x32c10f8241002e 0x134004829b052e))) (q (q (w 0xf4013800d000e 0xf2004c00d0006 0xd62024c00d0006 0x8840098087008e) (w 0x83c0ce83e1035e 0x46c1f281970e96 0x1c1c48375080e 0x13411f813703be)) (q (w 0x6bc11081ec8027 0x6409f83a1073a 0x1394009803706a2 0x1c2a285c90b32) (w 0x4dc01383f7001a 0x640098036808f 0x11c21785e709ba 0x9c00680070322))))) (q (q (q (q (w 0x3401d80288027 0xe2419686ae8033 0x4c00b80190d56 0x117c257860b0c9a) (w 0x77c125847308e2 0x1c08c80230016 0x9fc130840f001a 0x134004827104f6)) (q (w 0x1f4400b40138092 0x92c23a843d092e 0x2c012876d03be 0x98400680070046) (w 0xa04138827b04fe 0x4c024804d0012 0x34143800d0aea 0x2608983f2800f))) (q (q (w 0x1d8c09e81ad0d29 0x118c30284a10336 0x360908493091e 0xe9c1d482cf03d5) (w 0xad4006831a8027 0xd1437282b0801b 0x8e4005401982da 0xb241dc86728053)) (q (w 0xfac203841b083a 0x11e026823904f6 0xde2006c04f0019 0x48402880ed0cea) (w 0x1340b680350236 0x5b443188368093 0x8e410182990196 0x5f414b404f809a)))) (q (q (q (w 0x7241db875506a6 0xffc1c6801900ba 0x5b400381910702 0x1b1200cc04d06ce) (w 0x172031c04d0392 0x1be026823f0472 0x1c00c80630816 0x13a00cc04d02da)) (q (w 0x234032805d0092 0x5c0d681d3039e 0xff437180630182 0x1fd400c84010626) (w 0x1340b68035000e 0x644068401986ce 0x12600c82ab054a 0x6402480ed020d))) (q (q (w 0x1340b6806f000e 0x1340b680088093 0x2600c80490556 0x5b4004806f080d) (w 0x3441b4019809a 0x1bfc028803501b6 0x1340b6800900de 0x1bfc083400d863e)) (q (w 0x24026816d00de 0x343fa4049800e 0x1b8c0d887f4801b 0x5b401a800d0092) (w 0x3600c8363009a 0x102200cc0a900b1 0x1340b6806f001a 0x60c3b540098012)))))) (q (q (q (q (q (w 0x240e48007052e 0x7243638353009a 0x1340038009076e 0x128409e8010801b) (w 0x11fc040874b08d2 0xdf4028812106a6 0xedc0e486c700c6 0x5b40048007006a)) (q (w 0x1fd4006821f009a 0x13411f80288013 0x102c0a6800a801b 0xa600682870e3e) (w 0x87c06581930ed9 0x9403582970536 0xc3fa803d0682 0xeec20f80050046))) (q (q (w 0xa1c026800704fe 0x37401240498012 0x8c38686990076 0x1240068287000a) (w 0x2401e876d011e 0xee02680030fea 0xa0413d80410175 0xec0658299053a)) (q (w 0x23c107846b087a 0x12400687f50eda 0xa1c002802303be 0x1340018009007a) (w 0xf401b81210077 0x2a01bc0090006 0xac41c4802104f6 0x12416183750d36)))) (q (q (q (w 0x134001819105f6 0x1c01b803b0236 0xb02020c009050e 0xa4068804f870e) (w 0x64402682970042 0xec08d8049001a 0x860048287006e 0xe24027824d080d)) (q (w 0x10401080770a5a 0xdc007803b0236 0x241438049001a 0xca2004c191009a) (w 0x1c2ba80390066 0x3e00485e5009a 0x18140cc86b105d9 0x6b426084bf08c6))) (q (q (w 0x4402b84bd05e6 0xecc3118085001e 0x13400380390066 0x8600485750bca) (w 0xf840ef800500f1 0x1efc1f280030c82 0x179402680390066 0x840048575000e)) (q (w 0x141a78012800b 0x12f4179801100ae 0x188c04281ad001e 0xecc02680390066) (w 0x242ba80070bca 0x1fcc19a8620800b 0x1efc0e481cf00a6 0x644311841f010a))))) (q (q (q (q (w 0x15d430083b3009a 0x3e00380090bca 0x134007827101cd 0x17942ba80070322) (w 0x1600283530012 0x15542ba81c30095 0x187a003c04d000a 0x155402681c30fd2)) (q (w 0x1eba004c575000a 0x70c14d8009038a 0x1c1df83070372 0x15d40028555009a) (w 0xc1c31581ff083a 0x15540268007077e 0x1f8a004c575000a 0x142aa800302f2))) (q (q (w 0x1fa40428009003e 0x142aa804d0386 0x1e2ba8007077e 0x18ac003801b0f11) (w 0x13400285550aea 0x8c00c8496800f 0x90400b8089036e 0x2054015800b0f82)) (q (w 0x5b401e80050aaa 0x260268003000e 0x142aa81630059 0x77c3d9872e801f) (w 0x941a0841f030a 0x5c00780230012 0x1f04065821f0482 0xac005861d036e)))) (q (q (q (w 0x155440a8003007a 0x134003816d000a 0x134003816d0eda 0x360b6800c8013) (w 0x1c7a007c04d000e 0x243118007008e 0x5b440a800b001e 0x142aa804d000e)) (q (w 0x17c170803e800f 0x17ec1d5841f0172 0x59c1dd81a7031e 0x24003861d036e) (w 0x1e02680050aaa 0x26203881d0ab5 0x3e00380a10ae9 0x9fc17a80090ef1))) (q (q (w 0x142aa841504f6 0xcfc003804d051e 0x44418340098662 0x1c13d827f001e) (w 0xed43ca400f809a 0x9ec13f83070aea 0x142aa804d000e 0x26004800e8023)) (q (w 0xa74003827f0019 0x26007804d0012 0x18417e81011095 0x15d44258789053a) (w 0x184c3bc82710022 0x142aa827f0012 0x36026800704f6 0x3e21e805b0ed9))))))))) (q (q (q (q (q (w 0xc01e879b0196 0x8c140802500ce 0x1340b6800704e2 0x8c01280671082) (w 0x1de4006816d007a 0x98400180090c26 0x9c413d828104fe 0x142aa804d000e)) (q (w 0x70c0dd800a8013 0x142aa80090017 0x134003827b04fe 0x1400585548013) (w 0x134003827b04fe 0x1b40f980008017 0xd6c00a816102b2 0x1f410883e307c2))) (q (q (w 0x19343ed836f073a 0x11cc23884a1095e 0x984318862d0c5e 0x77c08d83af026e) (w 0x4940fc802706a2 0x15d404883db0fc6 0x2c004804d04e2 0x1c01980050aaa)) (q (w 0x149c05485108003 0xa0425087db07f6 0x1c2006c04d000e 0xd7c1fc81f3086e) (w 0xf8407d8159061a 0x11cc25f824b07c6 0x1c130840f001a 0xb3c15b400d86a2)))) (q (q (q (w 0x12cc260839b07c6 0x4053800d0126 0x9c13081df06a2 0x46c0f783af026e) (w 0xf6c3f1812503f2 0x13413885750122 0x142aa800b0012 0x11d2000c0070066)) (q (w 0x32c1308631001e 0x40b6800b0086 0x19c026800704f6 0xa04000816d004a) (w 0xf2000c04d000e 0x134001864102da 0x5b401140018002 0x13400382710002))) (q (q (w 0x1c138800100f2 0x1e2f28001809a 0xa1a004c001106d 0x4143400b8386) (w 0x3e435801c801b 0x74086823f0181 0x1c0008003068e 0x13400285550386)) (q (w 0x87c01782968023 0x31c225860b041a 0x1a402a80170112 0x1c06580110702) (w 0x69408d87e90012 0x15540e181a7008a 0x401a804d000a 0x3a4007806e8023))))) (q (q (q (q (w 0xc008829d0536 0x1340e180070002 0x414380050aaa 0xa6c0c181348007) (w 0x1fa40018007053a 0x142aa804d0386 0x1f6c08d878e801f 0x11a439784a1008a)) (q (w 0x594065865703be 0x59c01381630102 0x1441ed837d043e 0x2240e181850d8e) (w 0x60c3158241002e 0x13400285550006 0x4003800f006a 0x80c02e4011801a))) (q (q (w 0x1bc14b84090686 0x340e180070002 0x3602680050aaa 0x10f438687e70595) (w 0x54c0ef824b08ea 0x155402681c30006 0xd404780cb000a 0xc2007c001001e)) (q (w 0x4400640138b4a 0xc0008012801b 0x142aa804d0386 0x340044011800e) (w 0x6143eb862a8013 0x142aa804d0306 0xe0048003000e 0x2043fa800f106d)))) (q (w 0x1bc14b82610022 0x1c000804d0006 0x40058001050e 0x2680050aaa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h64 h95 h97 h109 h111 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1331 82),Z3113,(R (R u1 Z18 1) u2 2)⟩,⟨(R Z509 u66 66),Z1542,Z3639,(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,(R Z3940 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1103 82),Z2678,(R Z4068 u107 107),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1397,(R u64 (R u63 Z3265 63) 64),(R u65 Z129 65)⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z3789,Z614⟩,⟨Z935,Z2229,(R Z3974 u79 79),Z935⟩,⟨Z1158,(R (R Z2726 u55 55) u61 61),(R (R Z4105 u103 103) u112 112),Z1158⟩⟩,⟨⟨(R Z296 u66 66),Z1439,Z3352,(R Z296 u66 66)⟩,⟨Z723,(R u98 Z1827 98),Z3841,Z723⟩,⟨(R u18 Z985 18),(R u109 Z2365 109),Z4006,(R u18 Z985 18)⟩,⟨Z1216,Z2799,(R Z4139 u112 112),Z1216⟩⟩,⟨⟨Z388,Z1500,Z3542,Z388⟩,⟨Z790,(R u98 Z1936 98),Z3912,Z790⟩,⟨Z1043,(R u98 (R u82 Z2577 82) 98),(R Z4041 u112 112),Z1043⟩,⟨(R u57 Z1251 57),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4163,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u31 31) u59 59),(R (R Z3120 u123 123) u128 128),(R u65 Z28 65)⟩,⟨Z518,Z1551,Z3686,Z518⟩,⟨(R u82 Z901 82),(R (R (R Z2114 u97 97) u107 107) u121 121),(R Z3952 u112 112),(R u82 Z901 82)⟩,⟨(R u82 Z1114 82),Z2682,Z4073,(R u82 Z1114 82)⟩⟩,⟨⟨Z186,Z1424,(R u64 (R u63 Z3269 63) 64),Z186⟩,⟨Z621,(R u98 Z1737 98),Z3799,Z621⟩,⟨Z952,Z2249,(R Z3980 u79 79),Z952⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R Z4112 u103 103),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z308,Z1447,Z3462,Z308⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1839 98),Z3868,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),(R u64 Z2454 64),Z4013,(R u82 Z1000 82)⟩,⟨Z1223,Z2859,Z4145,Z1223⟩⟩,⟨⟨Z402,Z1510,Z3577,Z402⟩,⟨Z796,(R u98 Z1948 98),Z3917,Z796⟩,⟨Z1057,Z2594,Z4049,Z1057⟩,⟨(R Z1283 u121 121),Z3003,(R Z1283 u121 121),(R Z1283 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1369,Z3220,(R u1 Z91 1)⟩,⟨Z541,Z1646,Z3722,Z541⟩,⟨(R u82 Z909 82),(R u98 Z2154 98),Z3959,(R u82 Z909 82)⟩,⟨Z1129,Z2696,Z4078,Z1129⟩⟩,⟨⟨(R u65 Z232 65),Z1428,(R u64 (R u63 Z3273 63) 64),(R u65 Z232 65)⟩,⟨(R u109 Z663 109),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3808,(R u109 Z663 109)⟩,⟨Z964,(R u111 (R u109 Z2304 109) 111),Z3987,Z964⟩,⟨Z1188,Z2779,(R Z4120 u107 107),Z1188⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1473 u31 31) u61 61),Z3467,(R Z347 u79 79)⟩,⟨Z780,Z1855,Z3896,Z780⟩,⟨Z1021,(R u57 Z2499 57),Z4019,Z1021⟩,⟨Z1227,Z2897,Z4151,Z1227⟩⟩,⟨⟨(R u65 Z440 65),Z1530,Z3593,(R u65 Z440 65)⟩,⟨Z817,(R (R Z1984 u47 47) u55 55),Z3925,Z817⟩,⟨Z1065,Z2624,(R Z4056 u112 112),Z1065⟩,⟨(R u18 Z1290 18),(R Z3013 u121 121),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),(R (R Z3224 u125 125) u128 128),(R u65 Z117 65)⟩,⟨Z595,(R (R Z1655 u95 95) u128 128),Z3758,Z595⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2161 98),(R Z3966 u79 79),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2719,Z4095,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1433,Z3333,Z244⟩,⟨Z712,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3830,Z712⟩,⟨(R u18 Z972 18),(R (R u109 Z2327 109) u125 125),(R Z3996 u107 107),(R u18 Z972 18)⟩,⟨Z1212,Z2787,(R Z4134 u112 112),Z1212⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1495 u95 95) u125 125),Z3496,(R (R Z352 u79 79) u103 103)⟩,⟨Z784,(R (R Z1901 u97 97) u103 103),Z3903,Z784⟩,⟨Z1032,(R u34 (R u18 Z2551 18) 34),Z4032,Z1032⟩,⟨Z1236,(R (R Z2906 u119 119) u128 128),Z4157,Z1236⟩⟩,⟨⟨(R u65 Z452 65),Z1538,Z3614,(R u65 Z452 65)⟩,⟨(R (R Z827 u79 79) u112 112),Z2019,Z3934,(R (R Z827 u79 79) u112 112)⟩,⟨Z1074,(R (R Z2645 u119 119) u123 123),Z4063,Z1074⟩,⟨(R u82 Z1322 82),(R u64 Z3084 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),Z3117,(R u65 Z24 65)⟩,⟨(R Z510 u66 66),Z1545,Z3680,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2056,Z3946,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1107 82),Z2679,(R Z4070 u112 112),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1402,(R u64 (R u63 Z3266 63) 64),(R u65 Z130 65)⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),Z3791,Z616⟩,⟨Z948,Z2230,(R Z3975 u79 79),Z948⟩,⟨(R Z1176 u95 95),Z2733,(R Z4107 u103 103),(R Z1176 u95 95)⟩⟩,⟨⟨(R Z298 u66 66),Z1440,Z3357,(R Z298 u66 66)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1828 98),Z3849,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z997 82),Z2374,Z4008,(R u82 Z997 82)⟩,⟨Z1217,Z2802,(R Z4140 u112 112),Z1217⟩⟩,⟨⟨Z393,Z1503,Z3543,Z393⟩,⟨Z792,(R u98 Z1937 98),Z3913,Z792⟩,⟨Z1051,(R u98 (R u82 Z2583 82) 98),Z4043,Z1051⟩,⟨Z1262,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4164,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1364 u31 31) u59 59),(R (R Z3122 u123 123) u128 128),(R u65 Z29 65)⟩,⟨Z519,(R Z1627 u31 31),Z3688,Z519⟩,⟨(R u82 Z903 82),(R u34 Z2119 34),Z3954,(R u82 Z903 82)⟩,⟨(R u82 Z1115 82),Z2690,Z4074,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1425,(R u64 (R u63 Z3270 63) 64),(R Z190 u66 66)⟩,⟨(R u109 Z651 109),(R u98 Z1739 98),Z3803,(R u109 Z651 109)⟩,⟨Z960,Z2265,Z3982,Z960⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R Z4113 u103 103),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z309,(R (R Z1469 u31 31) u61 61),Z3463,Z309⟩,⟨Z777,(R u98 Z1840 98),Z3875,Z777⟩,⟨(R u82 Z1007 82),(R u64 Z2455 64),Z4014,(R u82 Z1007 82)⟩,⟨Z1224,(R u64 Z2870 64),Z4146,Z1224⟩⟩,⟨⟨Z404,Z1527,Z3578,Z404⟩,⟨Z797,(R u98 Z1950 98),Z3918,Z797⟩,⟨Z1058,(R (R Z2616 u55 55) u59 59),Z4050,Z1058⟩,⟨(R Z1285 u121 121),Z3004,(R Z1285 u121 121),(R Z1285 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1370,Z3221,(R u1 Z99 1)⟩,⟨Z546,Z1649,Z3724,Z546⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3960,(R u82 Z910 82)⟩,⟨Z1135,Z2699,(R Z4085 u112 112),Z1135⟩⟩,⟨⟨(R u65 Z233 65),Z1429,(R u64 (R u63 Z3274 63) 64),(R u65 Z233 65)⟩,⟨(R u109 Z664 109),Z1746,Z3809,(R u109 Z664 109)⟩,⟨Z966,(R u111 (R u109 Z2306 109) 111),Z3988,Z966⟩,⟨Z1190,Z2781,(R Z4122 u107 107),Z1190⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1478,Z3488,(R (R Z348 u79 79) u103 103)⟩,⟨Z781,(R u109 Z1886 109),(R Z3897 u79 79),Z781⟩,⟨Z1023,(R (R Z2538 u97 97) u121 121),(R Z4025 u112 112),Z1023⟩,⟨Z1228,Z2898,Z4152,Z1228⟩⟩,⟨⟨(R u65 Z443 65),Z1533,Z3594,(R u65 Z443 65)⟩,⟨Z820,Z2011,(R Z3928 u103 103),Z820⟩,⟨Z1069,(R (R Z2641 u119 119) u123 123),Z4058,Z1069⟩,⟨(R u18 Z1303 18),(R Z3015 u121 121),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),(R (R Z3225 u125 125) u128 128),(R u65 Z125 65)⟩,⟨Z598,(R (R Z1656 u95 95) u128 128),Z3763,Z598⟩,⟨Z917,(R (R Z2195 u47 47) u59 59),(R (R Z3969 u79 79) u103 103),Z917⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2721 u55 55) u61 61),Z4099,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z282,Z1436,Z3335,Z282⟩,⟨Z719,(R u34 Z1802 34),Z3835,Z719⟩,⟨(R u18 Z973 18),Z2329,(R Z3999 u112 112),(R u18 Z973 18)⟩,⟨Z1213,Z2788,(R Z4135 u112 112),Z1213⟩⟩,⟨⟨Z377,(R (R Z1496 u95 95) u125 125),Z3538,Z377⟩,⟨Z785,Z1905,(R Z3906 u103 103),Z785⟩,⟨Z1037,(R u34 (R u18 Z2557 18) 34),Z4033,Z1037⟩,⟨(R u57 Z1239 57),(R (R Z2907 u119 119) u128 128),Z4158,(R u57 Z1239 57)⟩⟩,⟨⟨Z486,Z1539,Z3619,Z486⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,Z3936,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1076,(R (R Z2646 u119 119) u123 123),Z4064,Z1076⟩,⟨(R u82 Z1323 82),(R u64 Z3089 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1337,(R (R Z3118 u123 123) u128 128),(R u65 Z25 65)⟩,⟨Z512,Z1546,Z3683,Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2059 u103 103) u112 112),(R Z3949 u103 103),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1109 82),Z2680,Z4071,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1404,(R u64 (R u63 Z3267 63) 64),(R Z165 u2 2)⟩,⟨Z617,(R u98 Z1735 98),Z3792,Z617⟩,⟨Z950,Z2233,(R Z3977 u79 79),Z950⟩,⟨(R (R Z1177 u95 95) u119 119),Z2736,(R Z4109 u103 103),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1441,Z3395,Z300⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1836 98),Z3861,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z998 82),Z2375,Z4009,(R u82 Z998 82)⟩,⟨Z1218,Z2804,Z4142,Z1218⟩⟩,⟨⟨Z399,Z1506,Z3574,Z399⟩,⟨Z794,(R u98 Z1942 98),Z3914,Z794⟩,⟨Z1052,(R u98 (R u82 Z2586 82) 98),Z4046,Z1052⟩,⟨Z1264,Z2965,Z4167,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u31 31) u59 59),(R Z3123 u128 128),(R u65 Z31 65)⟩,⟨Z522,Z1643,Z3719,Z522⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3955,(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),Z2691,Z4075,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1426,(R u64 (R u63 Z3271 63) 64),(R u65 Z225 65)⟩,⟨(R u109 Z653 109),(R u98 Z1740 98),Z3805,(R u109 Z653 109)⟩,⟨Z961,Z2269,Z3984,Z961⟩,⟨Z1182,(R (R Z2752 u119 119) u125 125),(R (R Z4115 u107 107) u112 112),Z1182⟩⟩,⟨⟨Z310,(R (R Z1470 u31 31) u61 61),Z3464,Z310⟩,⟨Z778,(R u98 Z1841 98),Z3881,Z778⟩,⟨(R u82 Z1009 82),(R Z2457 u47 47),Z4015,(R u82 Z1009 82)⟩,⟨Z1225,(R u64 Z2874 64),Z4149,Z1225⟩⟩,⟨⟨(R u1 Z421 1),Z1528,Z3579,(R u1 Z421 1)⟩,⟨Z814,(R (R Z1982 u47 47) u55 55),(R Z3919 u79 79),Z814⟩,⟨Z1063,(R (R Z2619 u55 55) u59 59),(R Z4053 u103 103),Z1063⟩,⟨(R Z1286 u121 121),Z3007,(R Z1286 u121 121),(R Z1286 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1381,Z3222,(R u1 Z103 1)⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1653 u95 95),Z3726,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z912 82),(R u98 Z2158 98),(R Z3962 u79 79),(R u82 Z912 82)⟩,⟨(R Z1150 u31 31),Z2700,Z4088,(R Z1150 u31 31)⟩⟩,⟨⟨(R u65 Z237 65),Z1430,Z3317,(R u65 Z237 65)⟩,⟨(R Z665 u79 79),Z1763,Z3817,(R Z665 u79 79)⟩,⟨Z967,(R u109 Z2311 109),Z3991,Z967⟩,⟨Z1192,Z2782,(R Z4123 u107 107),Z1192⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1479,Z3489,(R (R Z350 u79 79) u103 103)⟩,⟨Z782,(R u109 Z1887 109),Z3901,Z782⟩,⟨Z1025,(R (R Z2539 u97 97) u121 121),Z4027,Z1025⟩,⟨Z1231,Z2901,Z4154,Z1231⟩⟩,⟨⟨(R u65 Z446 65),Z1535,Z3595,(R u65 Z446 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z2015,(R Z3929 u107 107),(R (R Z825 u79 79) u112 112)⟩,⟨Z1070,(R (R Z2642 u119 119) u123 123),Z4059,Z1070⟩,⟨(R u82 Z1316 82),(R Z3016 u121 121),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R (R Z3226 u125 125) u128 128),(R u65 Z126 65)⟩,⟨Z604,(R (R Z1657 u95 95) u128 128),Z3786,Z604⟩,⟨Z922,(R (R Z2196 u47 47) u59 59),(R (R Z3970 u79 79) u107 107),Z922⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),Z4101,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z287,Z1437,Z3337,Z287⟩,⟨Z720,(R u34 Z1803 34),Z3837,Z720⟩,⟨(R u18 Z981 18),(R u109 Z2361 109),(R Z4000 u112 112),(R u18 Z981 18)⟩,⟨Z1214,Z2793,(R Z4136 u112 112),Z1214⟩⟩,⟨⟨Z378,(R (R Z1497 u95 95) u125 125),Z3539,Z378⟩,⟨Z786,(R u34 Z1911 34),(R Z3909 u112 112),Z786⟩,⟨Z1038,(R u34 (R u18 Z2560 18) 34),Z4035,Z1038⟩,⟨Z1247,(R (R Z2909 u119 119) u128 128),Z4160,Z1247⟩⟩,⟨⟨Z497,Z1540,Z3620,Z497⟩,⟨(R u18 (R u1 Z840 1) 18),Z2021,Z3938,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1077 18),Z2647,Z4065,(R u18 Z1077 18)⟩,⟨(R u82 Z1325 82),Z3111,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1341,(R (R Z3119 u123 123) u128 128),(R u65 Z26 65)⟩,⟨Z515,Z1547,Z3684,Z515⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,(R Z3950 u107 107),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1113 82),Z2681,Z4072,(R u82 Z1113 82)⟩⟩,⟨⟨Z185,Z1421,(R u64 (R u63 Z3268 63) 64),Z185⟩,⟨Z618,(R u98 Z1736 98),Z3794,Z618⟩,⟨Z951,Z2242,(R Z3979 u79 79),Z951⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R Z4110 u103 103),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z303,Z1444,Z3460,Z303⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1837 98),Z3866,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z999 82),(R u64 Z2452 64),Z4010,(R u82 Z999 82)⟩,⟨Z1222,Z2805,Z4144,Z1222⟩⟩,⟨⟨Z401,Z1508,Z3575,Z401⟩,⟨Z795,(R u98 Z1943 98),Z3916,Z795⟩,⟨Z1053,(R u98 (R u82 Z2587 82) 98),Z4048,Z1053⟩,⟨Z1273,Z2991,Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1367 u31 31) u59 59),Z3177,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z531,Z1644,Z3721,Z531⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3957,(R u82 Z907 82)⟩,⟨Z1126,Z2693,Z4077,Z1126⟩⟩,⟨⟨(R u65 Z231 65),Z1427,(R u64 (R u63 Z3272 63) 64),(R u65 Z231 65)⟩,⟨(R u109 Z654 109),(R u98 Z1742 98),Z3806,(R u109 Z654 109)⟩,⟨Z963,(R (R Z2271 u107 107) u112 112),Z3986,Z963⟩,⟨Z1185,Z2753,(R Z4117 u107 107),Z1185⟩⟩,⟨⟨Z320,(R (R Z1471 u31 31) u61 61),Z3465,Z320⟩,⟨Z779,Z1852,Z3895,Z779⟩,⟨(R u82 Z1011 82),Z2488,Z4016,(R u82 Z1011 82)⟩,⟨Z1226,(R Z2882 u55 55),Z4150,Z1226⟩⟩,⟨⟨(R u65 Z437 65),Z1529,Z3591,(R u65 Z437 65)⟩,⟨Z815,(R (R Z1983 u47 47) u55 55),Z3923,Z815⟩,⟨Z1064,(R (R Z2620 u55 55) u59 59),(R Z4054 u107 107),Z1064⟩,⟨Z1288,Z3010,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1388 u95 95),Z3223,(R u65 Z116 65)⟩,⟨Z565,(R (R Z1654 u95 95) u128 128),Z3756,Z565⟩,⟨(R u82 Z914 82),(R u98 Z2160 98),(R Z3964 u79 79),(R u82 Z914 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2706,Z4093,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1432,Z3328,(R u65 Z239 65)⟩,⟨Z701,Z1764,Z3829,Z701⟩,⟨Z970,(R u111 (R u109 Z2317 109) 111),(R Z3994 u103 103),Z970⟩,⟨Z1210,Z2783,(R Z4133 u112 112),Z1210⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1490,Z3495,(R (R Z351 u79 79) u103 103)⟩,⟨Z783,(R u109 Z1898 109),Z3902,Z783⟩,⟨Z1027,Z2541,Z4030,Z1027⟩,⟨Z1235,Z2904,Z4156,Z1235⟩⟩,⟨⟨(R u65 Z449 65),Z1536,Z3596,(R u65 Z449 65)⟩,⟨(R (R Z826 u79 79) u112 112),Z2018,(R Z3931 u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨Z1072,(R Z2643 u119 119),Z4061,Z1072⟩,⟨(R u82 Z1319 82),Z3071,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1394,(R (R Z3227 u125 125) u128 128),(R u65 Z128 65)⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),Z3787,Z612⟩,⟨Z934,Z2223,(R (R Z3972 u79 79) u112 112),Z934⟩,⟨Z1156,(R (R Z2724 u55 55) u61 61),(R (R Z4103 u103 103) u107 107),Z1156⟩⟩,⟨⟨(R Z295 u66 66),Z1438,Z3339,(R Z295 u66 66)⟩,⟨Z722,(R u98 Z1826 98),Z3839,Z722⟩,⟨(R u18 Z983 18),(R u109 Z2363 109),Z4003,(R u18 Z983 18)⟩,⟨Z1215,Z2794,(R Z4137 u112 112),Z1215⟩⟩,⟨⟨Z381,(R (R Z1499 u95 95) u125 125),Z3540,Z381⟩,⟨Z787,(R u98 Z1932 98),Z3911,Z787⟩,⟨Z1039,(R u34 (R u18 Z2561 18) 34),(R Z4039 u107 107),Z1039⟩,⟨(R u57 Z1248 57),(R (R Z2910 u119 119) u128 128),Z4161,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z507 u66 66),Z1541,Z3633,(R Z507 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,Z3939,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1082 18),Z2673,(R Z4067 u103 103),(R u18 Z1082 18)⟩,⟨(R u82 Z1329 82),Z3112,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
