import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 6510338127) (lf 128653464518686)) (node (lf 113810124955787) (lf 1548469) (lf 129758144315562) (lf 13826023502)) (node (lf 7896026205551422750854) (lf 129206509478091) (lf 1761463) (lf 136355146301546)) (node (lf 53328528777241) (lf 7852433429) (lf 3309941) (lf 53328528777241))) (node (node (lf 4764917767) (lf 16443220149) (lf 123709823844560) (lf 15436374118)) (node (lf 936828446616682632) (lf 581699) (lf 7449927759) (lf 16643981379)) (node (lf 32437673615379) (lf 44535523139599) (lf 8255332411) (lf 32437673615379)) (node (lf 1368103) (lf 14430036119) (lf 128652524994576) (lf 1368103))) (node (node (lf 110511187435657) (lf 12416639129) (lf 1941733) (lf 1876014)) (node (lf 7748434236364146507923) (lf 1876173) (lf 1085497268139327664) (lf 128657222615126)) (node (lf 103914386186389) (lf 62127843434513) (lf 1007727) (lf 103914386186389)) (node (lf 15637881001) (lf 119311441666201) (lf 126454038577176) (lf 15637881001))) (node (node (lf 86321394720907) (lf 4501284809600976371738) (lf 136905372803273) (lf 128655075131446)) (node (lf 47832447049751) (lf 1646665) (lf 16712114419) (lf 133055940280416)) (node (lf 3468267126628559273998) (lf 132505178579089) (lf 3277077) (lf 3468267126628559273998)) (node (lf 4058562945234340462606) (lf 4501428942933745811482) (lf 126454307012636) (lf 4058562945234340462606)))) (node (node (node (lf 1597575) (lf 8929061901273753084066) (lf 6376087583) (lf 376867)) (node (lf 1187857) (lf 4228341807) (lf 16175177963) (lf 1597530)) (node (lf 119307280507029) (lf 1053954476615417994) (lf 576527280542253112) (lf 119307280507029)) (node (lf 417827) (lf 14832836821) (lf 86871082516496) (lf 417827))) (node (node (lf 10134610055) (lf 279253966913847318) (lf 1859683) (lf 16241279011)) (node (lf 936845489248239752) (lf 1630403) (lf 70926084153393) (lf 123159127523406)) (node (lf 50031738707987) (lf 114912858300615) (lf 16443613405) (lf 50031738707987)) (node (lf 56628540203047) (lf 53332287348809) (lf 85772107743256) (lf 56628540203047))) (node (node (lf 900812294652502150) (lf 136901614280857) (lf 495453140528414758) (lf 16241279022)) (node (lf 10182981059645553156114) (lf 56630687948871) (lf 67627683438675) (lf 15033172058)) (node (lf 103914386137229) (lf 62128917192721) (lf 909375) (lf 103914386137229)) (node (lf 32438747488267) (lf 136903762026649) (lf 136349643374616) (lf 32438747488267))) (node (node (lf 25839664226311) (lf 846779546229620890) (lf 9150634525732254580904) (lf 12482797626)) (node (lf 100615985504407) (lf 15638012103) (lf 16712114357) (lf 15705350250)) (node (lf 87421510402190) (lf 132506252353681) (lf 3326245) (lf 87421510402190)) (node (lf 16174686377) (lf 53332555817037) (lf 136349911810076) (lf 16174686377)))) (node (node (node (lf 1335443) (lf 7852204085) (lf 1843297) (lf 12483584058)) (node (lf 97316511015049) (lf 4228243487) (lf 1080994218402152652) (lf 15435874371)) (node (lf 972861642219094152) (lf 14832771277) (lf 16712016089) (lf 972861642219094152)) (node (lf 1466531) (lf 14832803989) (lf 102264245534736) (lf 1466531))) (node (node (lf 13355901063) (lf 828762948696850582) (lf 133606435250403) (lf 12482723886)) (node (lf 10403094675) (lf 11953940565911115726914) (lf 132507057856721) (lf 131955220676686)) (node (lf 102814874558611) (lf 936862535504150670) (lf 16376496348) (lf 102814874558611)) (node (lf 1384489) (lf 66526963769369) (lf 100065759117336) (lf 1384489))) (node (node (lf 10403029131) (lf 9150418326558640242840) (lf 128108608643271) (lf 13087719478)) (node (lf 99516339658901) (lf 113812943986823) (lf 16443662563) (lf 15704342618)) (node (lf 990895282651873428) (lf 123709085573321) (lf 8658034785) (lf 990895282651873428)) (node (lf 128654337392778) (lf 136903761928345) (lf 100066027552796) (lf 128654337392778))) (node (node (lf 25840603750411) (lf 102816283967642) (lf 4501501009324950503466) (lf 12482986042)) (node (lf 118208171532435) (lf 14027399305) (lf 2040039) (lf 16643981413)) (node (lf 87421510402190) (lf 8855446076609772716176) (lf 3178821) (lf 87421510402190)) (node (lf 1466419) (lf 15101305037) (lf 102265185058846) (lf 1466419)))) (node (node (node (lf 2617319431) (lf 12685090997) (lf 4722803383716721393696) (lf 14362632278)) (node (lf 114908697043081) (lf 1540280) (lf 7584210991) (lf 16107044931)) (node (lf 1269787) (lf 14832738445) (lf 136904835801273) (lf 1269787)) (node (lf 1482921) (lf 423386749323591702) (lf 9664413712) (lf 1482921))) (node (node (lf 40133852274697) (lf 66524279136281) (lf 827491) (lf 14362001454)) (node (lf 14161207443) (lf 1679561) (lf 132506990739664) (lf 123159664394326)) (node (lf 711654513434574986) (lf 1712209) (lf 1056891) (lf 711654513434574986)) (node (lf 12416589993) (lf 123709622509769) (lf 117657945423896) (lf 12416589993))) (node (node (lf 13624270987) (lf 67623924883483) (lf 66527500754985) (lf 123157516910646)) (node (lf 1237015) (lf 127007486173319) (lf 2007157) (lf 15369764960)) (node (lf 17044242358287) (lf 123709085573265) (lf 3293443) (lf 17044242358287)) (node (lf 61026049777679) (lf 67626206978131) (lf 117658213859356) (lf 61026049777679))) (node (node (lf 113809185431691) (lf 1548475) (lf 130307900137643) (lf 128655343566906)) (node (lf 6715326495144419672198) (lf 1663051) (lf 1990871) (lf 133056342933606)) (node (lf 18144022437905) (lf 50033618214931) (lf 3318163) (lf 18144022437905)) (node (lf 92487031319405306755432466) (lf 14832738461) (lf 10603937822) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 6510338079) (lf 131951999451166)) (node (lf 113810124955783) (lf 1548445) (lf 129207784521898) (lf 14362001475)) (node (lf 1253401) (lf 113813212455051) (lf 1117025763931635894) (lf 133057014022256)) (node (lf 53328528777233) (lf 14564368595) (lf 3187075) (lf 53328528777233))) (node (node (lf 9597689991) (lf 1499191) (lf 15101296856) (lf 15704342563)) (node (lf 7674638247921714299016) (lf 614467) (lf 7449927727) (lf 16644595832)) (node (lf 32437673615371) (lf 4058707078566841499718) (lf 8255266907) (lf 32437673615371)) (node (lf 30239724216359) (lf 972895731106496662) (lf 131951059927056) (lf 30239724216359))) (node (node (lf 110512261177481) (lf 16711622839) (lf 2007269) (lf 15435874350)) (node (lf 15944596496403) (lf 1876181) (lf 1990771) (lf 131955757547606)) (node (lf 121506572230805) (lf 62128917192781) (lf 1007711) (lf 121506572230805)) (node (lf 15637749897) (lf 136903762043033) (lf 128653061865496) (lf 15637749897))) (node (node (lf 112159850864778) (lf 103916399648939) (lf 136905372803241) (lf 131953610063926)) (node (lf 87421443301523) (lf 7047028745) (lf 16443662549) (lf 136354475212896)) (node (lf 3468267126078467915790) (lf 132506252353737) (lf 3293461) (lf 3468267126078467915790)) (node (lf 1450033) (lf 4501428942383386017818) (lf 128653330300956) (lf 1450033)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 6376054863) (lf 1335342)) (node (lf 79724190736521) (lf 4228341791) (lf 132507057873101) (lf 15033172035)) (node (lf 101715094462601) (lf 14027432139) (lf 576527279736946744) (lf 101715094462601)) (node (lf 811043) (lf 16443449557) (lf 10939924496) (lf 811043))) (node (node (lf 11208351879) (lf 279253416822489110) (lf 63229100089443) (lf 16241680498)) (node (lf 1204243) (lf 1663171) (lf 4722875450107926216784) (lf 15369617486)) (node (lf 87421711769747) (lf 114912858300559) (lf 16443613373) (lf 87421711769747)) (node (lf 88859811084653856798556166) (lf 66526963769431) (lf 86871619387416) (lf 88859811084653856798556166))) (node (node (lf 900812294652559497) (lf 12416524441) (lf 495453140528185382) (lf 16643981358)) (node (lf 86321931657363) (lf 98531217785703672605851654) (lf 549502933931933778) (lf 827482)) (node (lf 121508719730837) (lf 123709085573325) (lf 778303) (lf 121508719730837)) (node (lf 58827831894059) (lf 136904298930377) (lf 86871887822876) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 103366643826858) (lf 9150666052578913616040) (lf 13087752250)) (node (lf 118208171548823) (lf 13490512009) (lf 16443416757) (lf 16108003440)) (node (lf 10671571094) (lf 8855446076609906966728) (lf 3309863) (lf 10671571094)) (node (lf 132503030800529) (lf 53332555816989) (lf 10940039198) (lf 132503030800529)))) (node (node (node (lf 1597587) (lf 12416622771) (lf 53332555800609) (lf 1597603)) (node (lf 114908697059465) (lf 12685090993) (lf 7584211051) (lf 15436636262)) (node (lf 972878684850667668) (lf 15906513101) (lf 16712016057) (lf 972878684850667668)) (node (lf 1859747) (lf 9003002018649834406036) (lf 13087408144) (lf 1859747))) (node (node (lf 7305658333200028598407) (lf 1515577) (lf 8634112179769926238370) (lf 548910)) (node (lf 12013707411) (lf 1646787) (lf 132507057856689) (lf 133054732320846)) (node (lf 102814874558603) (lf 114363102478478) (lf 16376496316) (lf 102814874558603)) (node (lf 3825541159) (lf 123709622509781) (lf 102264782405656) (lf 3825541159))) (node (node (lf 13624254603) (lf 1531963) (lf 1044962122311188646) (lf 113261912113206)) (node (lf 117108525703317) (lf 127007083520135) (lf 16443662547) (lf 16107044954)) (node (lf 990895282651873420) (lf 132505178595529) (lf 8657969249) (lf 990895282651873420)) (node (lf 1053944578863022218) (lf 9150593986187843240136) (lf 102265050841116) (lf 1053944578863022218))) (node (node (lf 25840603750407) (lf 1548349) (lf 4501501008774590709802) (lf 123157785346106)) (node (lf 100615985488007) (lf 15638143177) (lf 2040023) (lf 16644874360)) (node (lf 18144022470681) (lf 1728595) (lf 3260741) (lf 18144022470681)) (node (lf 32439284441139) (lf 123709890863261) (lf 13087522846) (lf 32439284441139)))) (node (node (node (lf 1543626759) (lf 12416622741) (lf 4722803383716721328160) (lf 737315)) (node (lf 114910844559501) (lf 1540272) (lf 7449960551) (lf 16107724912)) (node (lf 32437673631771) (lf 15906480269) (lf 1121530463204868280) (lf 32437673631771)) (node (lf 1876137) (lf 423386749323493398) (lf 123154966773776) (lf 1876137))) (node (node (lf 84122371432583) (lf 66524279021593) (lf 958565) (lf 737326)) (node (lf 12013756563) (lf 1745097) (lf 132506990739632) (lf 14362124374)) (node (lf 837755303000948874) (lf 44535523123217) (lf 1056879) (lf 837755303000948874)) (node (lf 11879653513) (lf 136904298930391) (lf 10201284632) (lf 11879653513))) (node (node (lf 11476885643) (lf 4501284810151336230954) (lf 136905372803303) (lf 12214640694)) (node (lf 30238650343447) (lf 7896134315035445444742) (lf 66528306159669) (lf 126458870415456)) (node (lf 52228882915343) (lf 132505178595473) (lf 3326211) (lf 52228882915343)) (node (lf 4058562945784431853606) (lf 67626206978075) (lf 10469720092) (lf 4058562945784431853606))) (node (node (lf 87420906365063) (lf 12685107381) (lf 129758144512202) (lf 131953878499386)) (node (lf 7896026205551489900690) (lf 50033081294923) (lf 1990839) (lf 136354877866086)) (node (lf 53328528793625) (lf 963886882651390098) (lf 3309923) (lf 53328528793625)) (node (lf 102816619602099) (lf 1008927826794610844) (lf 123155906297886) (lf 102816619602099))))) (node (node (node (node (lf 1204359) (lf 133603213598867) (lf 6376087639) (lf 133051511095326)) (node (lf 711647915559436422) (lf 12685058205) (lf 1941613) (lf 14362894422)) (node (lf 3246879176145877778452) (lf 129206509461643) (lf 2039929) (lf 136355548954736)) (node (lf 53328528744465) (lf 14832804051) (lf 83572547584016) (lf 53328528744465))) (node (node (lf 10134560903) (lf 279253966913945638) (lf 15101296848) (lf 15704809578)) (node (lf 936845489248256140) (lf 680003) (lf 7449731119) (lf 117661569302606)) (node (lf 50029859659787) (lf 4058707078566841499662) (lf 8255266875) (lf 50029859659787)) (node (lf 56628540153895) (lf 1777753) (lf 133050571571216) (lf 56628540153895))) (node (node (lf 110512261243017) (lf 12416622745) (lf 1892455) (lf 15704342574)) (node (lf 29139004497941) (lf 1026937276964864194) (lf 67627817787443) (lf 133055269191766)) (node (lf 103914386186381) (lf 62127843418129) (lf 1007679) (lf 103914386186381)) (node (lf 1400875) (lf 136904298930389) (lf 131951596797976) (lf 1400875))) (node (node (lf 112160656171146) (lf 103916399648923) (lf 132506789159081) (lf 133053121708086)) (node (lf 118207768879251) (lf 14027399367) (lf 16443662517) (lf 15436914790)) (node (lf 87421577519247) (lf 123709085524113) (lf 3178789) (lf 87421577519247)) (node (lf 62125695688721) (lf 1810525) (lf 131951865233436) (lf 62125695688721)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 6376054815) (lf 12214255651)) (node (lf 97316511015053) (lf 4228309039) (lf 15906726093) (lf 15033983072)) (node (lf 119309428007061) (lf 14832738507) (lf 16712114393) (lf 119309428007061)) (node (lf 1368227) (lf 14564368533) (lf 9664053264) (lf 1368227))) (node (node (lf 13355835527) (lf 12416639155) (lf 106993846205060452603936802) (lf 16644333688)) (node (lf 3422724115) (lf 1728707) (lf 4722875450107926020144) (lf 126457662455886)) (node (lf 87421711769739) (lf 113813078204559) (lf 16443482301) (lf 87421711769739)) (node (lf 819747502366670982) (lf 53332287348761) (lf 10939990040) (lf 819747502366670982))) (node (node (lf 1138699) (lf 16711622825) (lf 495452590436827174) (lf 102266795671606)) (node (lf 117108257235091) (lf 118211393167559) (lf 549502933931933746) (lf 1876058)) (node (lf 846763051944411276) (lf 132505178595533) (lf 576527829895462974) (lf 846763051944411276)) (node (lf 129205167022219) (lf 123709622395033) (lf 10940022812) (lf 129205167022219))) (node (node (lf 43432789811215) (lf 103366643826842) (lf 1925227) (lf 113262180548666)) (node (lf 118207768879239) (lf 14564335817) (lf 9150688575524852891828) (lf 16241279077)) (node (lf 10671571086) (lf 8265082710607389065360) (lf 3162419) (lf 10671571086)) (node (lf 16174686353) (lf 15101305045) (lf 10603577374) (lf 16174686353)))) (node (node (node (lf 873787397950750854) (lf 12685058227) (lf 4722803383716721393744) (lf 13825761358)) (node (lf 114910844559503) (lf 12617973936) (lf 7584211047) (lf 15704342595)) (node (lf 972878684850667656) (lf 14027432077) (lf 136905641238745) (lf 972878684850667656)) (node (lf 10773348927599370633250) (lf 1761367) (lf 113259361976336) (lf 10773348927599370633250))) (node (node (lf 13745036271623) (lf 66524279136309) (lf 8929260084949279064226) (lf 1597486)) (node (lf 10403111059) (lf 1679555) (lf 132507057660081) (lf 136353267253326)) (node (lf 102815008776339) (lf 114363102445710) (lf 16376365244) (lf 102815008776339)) (node (lf 11879653543) (lf 136903762043093) (lf 13087473688) (lf 11879653543))) (node (node (lf 10403045515) (lf 33539064487979) (lf 1908841) (lf 117659958689846)) (node (lf 954862087250813074) (lf 127008023109831) (lf 16309313715) (lf 16241279066)) (node (lf 990895282651824268) (lf 114912858284177) (lf 3162371) (lf 990895282651824268)) (node (lf 61026049810471) (lf 8265118743802991411352) (lf 13087506460) (lf 61026049810471))) (node (node (lf 43433863667727) (lf 12685107381) (lf 130307900334283) (lf 15369453626)) (node (lf 118208171532423) (lf 14564270217) (lf 2039991) (lf 128658296356966)) (node (lf 18144022470673) (lf 50033618231379) (lf 3293509) (lf 18144022470673)) (node (lf 32439284424723) (lf 15101304989) (lf 113260301500446) (lf 32439284424723)))) (node (node (node (lf 2617368583) (lf 16443187381) (lf 4722803383716452892704) (lf 1335386)) (node (lf 114910844559497) (lf 1507504) (lf 7449960527) (lf 16241279043)) (node (lf 50029859676187) (lf 1695823) (lf 8255332459) (lf 50029859676187)) (node (lf 1876149) (lf 423386199232135190) (lf 15369109520) (lf 1876149))) (node (node (lf 92919001325703) (lf 12416639157) (lf 1876195) (lf 15033172014)) (node (lf 14161240211) (lf 1876169) (lf 132506990543024) (lf 15369683030)) (node (lf 837756402512576650) (lf 62128917192783) (lf 1056863) (lf 837756402512576650)) (node (lf 15637815465) (lf 123709622509721) (lf 123155503644696) (lf 15637815465))) (node (node (lf 13624369291) (lf 4501284810151336230938) (lf 132506789404873) (lf 15369420854)) (node (lf 47830836387863) (lf 8486430125394151096454) (lf 13724904574675183108148) (lf 128657893703776)) (node (lf 3468267126628559306774) (lf 132506252353741) (lf 3350935) (lf 3468267126628559306774)) (node (lf 4058562945784431853582) (lf 4501428942933745877066) (lf 123155772080156) (lf 4058562945784431853582))) (node (node (lf 113809185431687) (lf 12685107357) (lf 129758144512170) (lf 133053390143546)) (node (lf 7896026202252887867526) (lf 58829979639883) (lf 1892567) (lf 131957099724906)) (node (lf 53328528793617) (lf 1089987672217763986) (lf 3342691) (lf 53328528793617)) (node (lf 102816485367955) (lf 6510338139) (lf 15369224222) (lf 102816485367955))))) (node (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 6376087631) (lf 136350046027806)) (node (lf 927820697673220230) (lf 4228341815) (lf 62129722466349) (lf 737347)) (node (lf 3246879176145877778440) (lf 927853687049044106) (lf 576527280542384216) (lf 136355683172466)) (node (lf 319523) (lf 14295916693) (lf 85771570872336) (lf 319523))) (node (node (lf 13355786375) (lf 279253966913945622) (lf 15101264080) (lf 16107462768)) (node (lf 936845489248256136) (lf 811075) (lf 1974385) (lf 13825163342)) (node (lf 50031738740763) (lf 4058707078566841466894) (lf 8255135803) (lf 50031738740763)) (node (lf 30239724199943) (lf 53332287348821) (lf 136349106503696) (lf 30239724199943))) (node (node (lf 900812294115631238) (lf 16711622837) (lf 495453140528414790) (lf 16107044910)) (node (lf 46731190542357) (lf 1630279) (lf 64329148424243) (lf 136353804124246)) (node (lf 121506572230797) (lf 62128917192777) (lf 909407) (lf 121506572230797)) (node (lf 32438747504683) (lf 123709622493337) (lf 133051108442136) (lf 32438747504683))) (node (node (lf 1171471) (lf 103916399583387) (lf 8855486620552901755048) (lf 136351656640566)) (node (lf 87421443301511) (lf 14564270279) (lf 16712114389) (lf 15704342629)) (node (lf 87421510402190) (lf 132505178546321) (lf 3309861) (lf 87421510402190)) (node (lf 11879653521) (lf 53332555817045) (lf 133051376877596) (lf 11879653521)))) (node (node (node (lf 1597579) (lf 7852171315) (lf 6375989279) (lf 12215148598)) (node (lf 114908697059469) (lf 4228309023) (lf 16175177933) (lf 1876163)) (node (lf 828746454143238280) (lf 15906480331) (lf 16712114361) (lf 828746454143238280)) (node (lf 1400995) (lf 16443482325) (lf 100065222246416) (lf 1400995))) (node (node (lf 11208417415) (lf 12416639127) (lf 106994141370980030466244642) (lf 12214255662)) (node (lf 10134659219) (lf 1859779) (lf 4722875450107657584688) (lf 128656685744206)) (node (lf 102815008792731) (lf 114363102478534) (lf 15906611389) (lf 102815008792731)) (node (lf 1035927981128999074) (lf 66526426882073) (lf 10200924184) (lf 1035927981128999074))) (node (node (lf 9597722763) (lf 16711622809) (lf 15638257891) (lf 12214362166)) (node (lf 99516339626131) (lf 127007486189767) (lf 549502383035138098) (lf 15435874394)) (node (lf 990878240020267148) (lf 114912858316945) (lf 8658034801) (lf 990878240020267148)) (node (lf 102266058326154) (lf 136904298930329) (lf 10469359644) (lf 102266058326154))) (node (node (lf 43433863553039) (lf 103366643761306) (lf 4501501009324950700074) (lf 117660227125306)) (node (lf 100615985488019) (lf 15638077641) (lf 2040051) (lf 16242221170)) (node (lf 10671538318) (lf 8855378520966094717072) (lf 3350935) (lf 10671538318)) (node (lf 131953274978448) (lf 123709890928797) (lf 100066161770526) (lf 131953274978448)))) (node (node (node (lf 1105927) (lf 16443154611) (lf 3579091739248066953248) (lf 14362001443)) (node (lf 97316510998665) (lf 12617973936) (lf 7584211023) (lf 15705071722)) (node (lf 972878684850651272) (lf 15906611405) (lf 136905641107641) (lf 972878684850651272)) (node (lf 1384611) (lf 423386749323591750) (lf 117657408552976) (lf 1384611))) (node (node (lf 22541666230281) (lf 66524279136297) (lf 8929278099347788546210) (lf 13825065006)) (node (lf 12013723795) (lf 1745091) (lf 132506789224625) (lf 14362034262)) (node (lf 102815008776331) (lf 113813011087502) (lf 15839494332) (lf 102815008776331)) (node (lf 12416524455) (lf 119311441764505) (lf 113259898847256) (lf 12416524455))) (node (node (lf 11476787339) (lf 67623924949019) (lf 66528037642343) (lf 12214550582)) (node (lf 954862087519248530) (lf 118211393151111) (lf 1099011914909499570) (lf 16643981402)) (node (lf 1302559) (lf 132506252353743) (lf 3187075) (lf 1302559)) (node (lf 34637770711055) (lf 9150562459341049888920) (lf 113260167282716) (lf 34637770711055))) (node (node (lf 87420906365067) (lf 12685107357) (lf 130307900334251) (lf 126456320278586)) (node (lf 118209782210711) (lf 15638012041) (lf 1990887) (lf 131956831289446)) (node (lf 53328528793629) (lf 63228026216531) (lf 3162439) (lf 53328528793629)) (node (lf 63225878470707) (lf 14832803997) (lf 117658348077086) (lf 63225878470707)))) (node (node (node (lf 4764852231) (lf 12685058197) (lf 123709890961617) (lf 15033720928)) (node (lf 792713258540826760) (lf 1597507) (lf 7449960495) (lf 16241942642)) (node (lf 50031738724379) (lf 61028331806795) (lf 8255332443) (lf 50031738724379)) (node (lf 125356406538402) (lf 14564384967) (lf 126453501706256) (lf 125356406538402))) (node (node (lf 92919001391241) (lf 12416639145) (lf 1908965) (lf 827438)) (node (lf 14161436819) (lf 1745101) (lf 132506722107568) (lf 126458199326806)) (node (lf 1286173) (lf 53331750412305) (lf 1056831) (lf 1286173)) (node (lf 12416524425) (lf 136903762043081) (lf 15369175064) (lf 12416524425))) (node (node (lf 13624500363) (lf 4501284810151336165402) (lf 132506789404841) (lf 126456051843126)) (node (lf 47832447000599) (lf 8486466154191170060422) (lf 13724918087123332661300) (lf 131956428636256)) (node (lf 3468267126628559306766) (lf 123709085556881) (lf 3178773) (lf 3468267126628559306766)) (node (lf 4058562945784431820814) (lf 4501428942933745877018) (lf 15369207836) (lf 4058562945784431820814))) (node (node (lf 113810124972175) (lf 12685058205) (lf 1062978719843958954) (lf 136351925076026)) (node (lf 7896026205551489900678) (lf 50033081278475) (lf 1892535) (lf 133056611369066)) (node (lf 18143888220177) (lf 1744981) (lf 3285391) (lf 18143888220177)) (node (lf 133603213615283) (lf 6510338135) (lf 126454441230366) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2624a84970d59 0x190a385c2ed0589 0x191a386c6f70932 0x1c3638684950946) (w 0xcca387c06b03b9 0x49c3394711869e 0x1c561e082c48e27 0x19da38bc4570a0d)) (q (w 0x153238cc6cf024e 0xabc23d471b892a 0xc2c385471d8556 0xb12390c3350e3f) (w 0xb121a7c34f06aa 0xb1c1cb43558606 0x1c960d481da8e47 0x1792393c3390839))) (q (q (w 0x5b2394c6d307d6 0x5ba395c16f016a 0x1494338472d81ce 0x126c37b472f8a46) (w 0xffc35b47318926 0x1014364473387fa 0x57a399c7330d72 0x1c8419b4735824e)) (q (w 0xff420185f88e43 0x1b2420485fa8807 0x72c0ee44038806 0x165c16a859e8e6f) (w 0x64410280148e73 0x15b62c1856c8e77 0xb1239ec4570a15 0x1cfe17282dd069a)))) (q (q (q (w 0x12e23a0c213040d 0xd5c25c47438912 0x1d1e244847a8e8b 0x109a3a4c245033d) (w 0xd5c213474b879a 0x1d3e075816e8e9b 0x18e43a8c0eb02d5 0x186400a47538bda)) (q (w 0x7a414e47558d0a 0x1d661b184268eaf 0x17c23adc4050bf1 0x187400a475d850e) (w 0x1a3400a475f8d12 0x184400a47618c3e 0xd4416247638cd6 0x109c3b2c3f107da))) (q (q (w 0xb5419747678846 0x1dae1a584248ed3 0xf341e382c507e2 0xfb4162476d8ece) (w 0x1d223b8c3f10edf 0xedc38a47498496 0x101c20586b6876f 0x1a143b686a48e2b)) (q (w 0x1dce20284070d7a 0x1dd63af80810d4d 0x1dde3b080810d51 0x186435280810029) (w 0x1de63bb83ff0d0a 0x1de4200840b0d71 0x5b40b580e301d6 0x1dee11982288ef3))))) (q (q (q (q (w 0x1a923bec34b0589 0x17da3bfc5f5081a 0x1dfe3bf840f0816 0x1e0632a84050cad) (w 0x1e0e35e84050d99 0x1e1636c83fd0d99 0x1e1e22084430a61 0xb1427683130a61)) (q (w 0x194430780148f13 0x904074810e8f17 0x19541d586668f1b 0x2040b6478f8cb2) (w 0x194a3c9c1370f23 0x1e56328865d0eda 0x183e32e860f0e91 0x186635e8619033d))) (q (q (w 0x9aa3cbc5710561 0x14ca3ccc18f0322 0x1d243cdc4410886 0x19d40cf47998f32) (w 0x4dc2f646118c22 0x18bc31a828f0e76 0x194409b873a8f3b 0x1e74148828d0bde)) (q (w 0x180c24b85f48f3b 0x6542ae85688f3f 0x15a6071816a8abb 0x9e413647a1826a) (w 0x1e9613c82988f47 0x1e9e09b81350ebd 0x1ea609b81350029 0x1dc23d5c3630ee1)))) (q (q (q (w 0xd5c1b186810d56 0x19743d586628f5b 0x154c37147ab8ca2 0x154433347af8a9e) (w 0x1b640cf47b18cb2 0x52c06b47b38c3e 0xb7a0a5c21f0722 0xc3416247b58552)) (q (w 0x1ede212832f0556 0x1cbc33c85270da1 0x1a4c24a869a8e5f 0x1eee1a587b68f73) (w 0x108c3dec0af0295 0x18c23dfc117022a 0x17c23e0c5ed0516 0x1f063e082910512))) (q (q (w 0x1f0e058814101ad 0x1efc0b5838d043e 0x90414c80e90f1a 0x1d6e3ad85f68f7f) (w 0x1d6c20684090d6d 0x182c31a80148eb7 0xe440a180d68f8b 0x185400a41438162)) (q (w 0x10ac30046158d02 0x154437d47c78c0a 0xa440ef47c98db6 0x1cfe39f84be8f97) (w 0x12f425d82ef08d1 0x126c24a86fc8f9b 0x1b7c2a887048f9f 0xbcc25f47af8f5e)))))) (q (q (q (q (q (w 0x127c32347d185da 0x124c32247d38dfa 0x192a3e9c7d30932 0x1b723eac6390756) (w 0xdc23ebc63d093e 0xa6a3ecc2bb057e 0x143c12887db8372 0xb6419a47dd843a)) (q (w 0x1f7e0fb825c85b3 0x12aa3f0c5430999 0x1409d47e388ae 0x1f9e16b80328fcb) (w 0x1fa632b81a90d9d 0x14223f5c3b70745 0xb5c19b47ed8762 0x1fc61fe87748fdf))) (q (q (w 0x7723f9c13502d5 0x523fac29b03c6 0x1be23fbc0f501e2 0x1b123fcc4fd09f2) (w 0x1fee3fc86bf09ee 0x9b23fec50104a1 0x7823ffc2130432 0x152c2a388018396)) (q (w 0x1aa420386c89007 0x201e2c18554900b 0x20260ca80010aca 0x18ea405c1e30539) (w 0x195a406c63d07fa 0x8e42de480f8a02 0x35a3bcc6e30ef2 0x45413a8811871a)))) (q (q (q (w 0x1b1a409c299021e 0x1afa40ac6fb09fa 0x205640a84f109e6 0x205e27784f30d89) (w 0x205c38384f90d8d 0x1ccc27c86d4902f 0x195427d86c49033 0x140427c86649037)) (q (w 0x203c399481b9036 0x155c2aa8000901f 0x155e17287b48aab 0xcd23f6c2390fd9) (w 0x8e4114481d8062 0xcdc2ab8332903f 0x6be0c681ae8aaf 0x6bc3f382f10095))) (q (q (w 0x19fc0e5864a8097 0xff420086a6835f 0x6a411447e7900a 0x142611c8508900b) (w 0x782410c3530589 0x10f421a48238352 0x20c0b748258326 0x7dc1388672904f)) (q (w 0xc1419b482983e2 0x3d407887f70eee 0xc7430f868d0742 0x16c02e84829057) (w 0x14044148658905b 0x120a414c4f90dc2 0x11f2417c05700b2 0x6a411248318912))))) (q (q (q (q (w 0x20d62a5863d1067 0x5aa41bc4d90999 0x20e63f387331056 0x7c40fb87a30ce1) (w 0x18743fb816a9077 0x1f9c182883907fa 0x19ca41cc7330556 0x20c41a87a903ee)) (q (w 0x1b6c280865902de 0x1fdc27c86e109fa 0x1ccc41c805d0c3e 0x20d63f384030556) (w 0x67c1db81bb0229 0xa7414c82810b7a 0xc0441a82330472 0x196437187f70fce))) (q (q (w 0x1404155861f0db2 0x20e402e873309e6 0x1fac2dd43b78806 0x1b5c3af8239017a) (w 0x20c1968785101e 0x1ccc27982ab0602 0xff4201883900ba 0x1fdc0b787e7076e)) (q (w 0x20e402e87330556 0x7dc112432d8806 0x1e9c0d486710c3f 0x203c40c86cf0c76) (w 0xcb427e854b0106 0xff430e87f702de 0x1ccc41c805d076e 0xcb63f384030556)))) (q (q (q (w 0x14c21dbc2730a69 0x13cc32a461d8912 0x15c0b647eb89ea 0x13bc21a481980b6) (w 0x13fc21a483589e2 0xabc21a483989f6 0x1e9c0e7483d8326 0x16c3fb816f0106)) (q (w 0x2043fb483f831e 0x63c41f816d02d6 0x1f9c20183fd0d12 0x13f427c883d0906) (w 0x20fe19687850e66 0x16c04187a9039d 0x20ac420c16b02de 0x1f9c201883f0d1a))) (q (q (w 0x13e441e8483031e 0xcb43c2873309fa 0x20ae0c78840865b 0x20f634684010d01) (w 0x77a41fc38b09d9 0x36c11348418352 0x89a422c2391087 0x6a4401484783ee)) (q (w 0x212610b85349007 0x212e29b82210a61 0x213620183a102dd 0x14dc298822109d9) (w 0xc2415f830d061e 0x13e4279832d0f0a 0xff4407478580ba 0x1e140b6480f8cb2))))))) (q (q (q (q (q (q (w 0xdcc26747858806 0x1e1419b87e6909f 0xcdc41e4785909a 0x1e1642687850556) (w 0x14d426b8215040d 0x79c04f483d89f6 0x214625a8490909b 0x12e23c2c7850e65)) (q (w 0xff4367485388ba 0x215e27e88558db6 0x1ccc42cc0f102d5 0x1e9c338485b8806) (w 0x1420183fd10b6 0x20a43bc822490b7 0x6a442d86730f52 0x4400284f30a96))) (q (q (w 0x1ccc42b84030026 0x1de63998501101e 0xc7404187f10eed 0x100e3c284030fce) (w 0xff436847778ef2 0x19c40147798dba 0x215440787790f0a 0x1ccc27e8501065a)) (q (w 0xe3c29b47338eee 0x440e887328eef 0x2034201832d0016 0x100e1ab8420865b) (w 0x1cb2399c0830f89 0x9e429a472d8106 0x1cf629e873c8ef3 0x11a23c2c3890589)))) (q (q (q (w 0x1ea625c84bd037a 0xb123f3c38b0589 0x207a3f8c3b30772 0xd5c25e48038a96) (w 0x203e1e582c4901b 0x109a414c2e70589 0x6a422448558fe2 0x216e119822690af)) (q (w 0x12ba401c1a91005 0x12ba42ec5470a7a 0xd443be485f83c6 0x152c2a387368efb) (w 0xd6403f833090c3 0x21961ab832e90c7 0x13f432881a90d25 0xcdc03381df0a02))) (q (q (w 0x1f14432869b03ca 0x101434288630b26 0x3c00982a90d12 0x219e2a585470012) (w 0x21a63af84050ea9 0x16b62da85ad0029 0x1b32433c2ab10cd 0xa6a435c6ab080e)) (q (w 0x7bc436c29d0432 0x201c2b8486f8332 0xd42b8c2b10002 0x41c06380c30072) (w 0xa6201cc17f020a 0x31e3a08207042a 0x7ce0f981f51011 0x1b5a3a0c45710ad))))) (q (q (q (q (w 0x1d02403c6b5080e 0x65c00a47418a8e 0x1d7c2038614832f 0xa640dc82509013) (w 0xd8c16248718536 0x21d603b816c90e7 0x21de32b84070ca5 0x21e62db84070b75)) (q (w 0x21ee21383110845 0x21f615c82bf07ae 0x1c5435384050d49 0x1094176842290ff) (w 0x220e1c585309103 0x221631b840b0c71 0x221e33784050ce1 0x222635b811f0bb1))) (q (q (w 0x222e35f84050d9d 0x223631c84050c75 0x223e2dc84050b75 0x224636184050da5) (w 0xb12219c43d0865 0xb6a021c19b0086 0xd2420e42db85ce 0x2256277864a9127)) (q (w 0x57244bc5270da5 0x3740ae45438a86 0xd7c2124899881a 0xdc11d81069137) (w 0x13e427e8434806f 0x10d61bb83de8477 0x46c44c489d8a4e 0x22860f484ba913f)))) (q (q (q (w 0x9e01382eb0091 0x228e093828b02b9 0x15c2452c12707c1 0xb121bac37906ea) (w 0x203a1bcc3cd078e 0xd744394571878a 0xa2c08d815c901f 0x16140ba85a890e7)) (q (w 0x2940118048914f 0x15419940498152 0x12942a648a980ba 0x22b6386854c9157) (w 0x12aa457c07f0669 0x3641cd48b1867a 0x22d603681609167 0x153c45bc4890c8d))) (q (q (w 0x22ee070839a9173 0x22f614780e102b9 0x6042f6812d0b9d 0x115c45b48bf82f6) (w 0x79c14e48b7888e 0x230e14182989183 0x73a462c17b0b5d 0x12842a648c78e76)) (q (w 0x9f42e748c98c86 0xf9429a88cb87d6 0x233e13b8298919b 0x111a468c28f0c5d) (w 0x191c38688d388ae 0x235e085809e91ab 0x210a46ac8d50c85 0x1c343f14843851e)))))) (q (q (q (q (q (w 0x122419c86430c8e 0x231a46cc64b090a 0x231e26a848300ae 0x18d416f88d9065d) (w 0x22c246cc4f909de 0x191c458c4a108ae 0x73439d48db890a 0x192c24488da91bb)) (q (w 0x237e25088d291b7 0x23861c5838f0845 0x98c103800b039d 0x120c3b88535042a) (w 0x10a446a426389ae 0x1904305826311c7 0x20b40b648e58c6a 0x120c46388dd039e))) (q (q (w 0xb2445b48c789ae 0x17b446384290942 0xb2420388e11176 0x13bc46d863d0c96) (w 0x18dc31a84f90c72 0x18bc321863b11b2 0x237a45bc60b09f6 0x182c32382630852)) (q (w 0xa72131c6350c82 0x98c21384b50e92 0xebc2d78423071e 0x18f427d88b7074a) (w 0xb24277864b11b6 0x236431b84f90c72 0x98e32186410c16 0x1284191c2c90645)))) (q (q (q (w 0x18f23a4c3570c6e 0x17b245bc7d50846 0x18dc16488bb02da 0x231e416830500b2) (w 0xa1c46cc2790c61 0x2376317854d11b7 0x1cec18288b10c6d 0x1c3446e85270c62)) (q (w 0xe2424485350c8e 0x13ec32184850c6a 0x22c631e84ef0c96 0x173c0bb816b0bd9) (w 0xe4c1f283f70832 0x5405d80b3016e 0x18bc46386350c16 0x135c27c863909f6))) (q (q (w 0x18ec321863d1162 0x138c26b84f9111a 0x2362131c26308ea 0x1c34458c8dd0a4e) (w 0x98c3b884890a6a 0x18ec31a84fb0c82 0x98e27184f9111a 0x18f4463c7710845)) (q (w 0x190413183a50faa 0x98e277863509f2 0xcba45bc3a5116d 0x105246cc333005a) (w 0x236431b48dd8672 0x14261d7850891bf 0x12ac19c833d11bd 0x1214323870d08ae))))) (q (q (q (q (w 0xcda46fc63d0c86 0x7a414d48e78062 0x23ae03280a491d3 0x13bc325848911bd) (w 0x10bc46a48df84c6 0xcd42bc82c70af6 0x1634158807d0aea 0xce41a383490686)) (q (w 0x11b431f86090c66 0x233441e46098c8e 0x1f8a41ec60b07ca 0x1214323870d0c12) (w 0x70414e46098c86 0x23b60f484bf119b 0x7fc0cf84150672 0x1f5444686410c16))) (q (q (w 0x182406384f909de 0x11d418384d7107a 0x18d4305863d11be 0xc1bf82bf0986) (w 0x13bc32584fb000a 0x31e31d826309c6 0x18dc46c83390955 0x1c3447284570592)) (q (w 0x13ec32184850c8e 0x138c277864b0c72 0x122406384f904c6 0x19043b8877886ff) (w 0x1dc429a46098c6a 0x182c3048207042a 0x182600286350c82 0x182241ec2390a15)))) (q (q (q (w 0xdfc23a84d709f6 0x31e13184e3018e 0xa5a131c3a50845 0x13dc063437f83d2) (w 0x31c45c8894818f 0xcbc46c82de818f 0xa3c101862e85bf 0x123416246098f82)) (q (w 0x31e3208635018e 0xe5a44ac12707bd 0x5f42f648df8592 0x136438b48e58b1a) (w 0x23c617c83dc91df 0x1062479c2790f81 0xcf420a48f58faa 0x221445b88de91ef))) (q (q (w 0xc5c18982df0c6e 0x18e43218635061e 0x22e44588534910b 0x18ec446864b0e1a) (w 0x190444282c5070a 0x31c26983730c6a 0x13bc27c84fb09ee 0x138429840c78912)) (q (w 0x221646285ec89a7 0x182c00a87f701ca 0x36c0ae460b8c6a 0x18f43b884d28fef) (w 0x134e31a86410aa6 0x22de19e83ff0829 0xb143be830105bd 0x231608c83e09173)))))))) (q (q (q (q (q (q (q (w 0xb7a2bac5750561 0x23e631b830111ba 0x229247dc5510829 0x47c1f048a58a4e) (w 0x238c23d48fd8a4e 0x182630485ec91c7 0xdc247fc2870c61 0x17c183437180fe)) (q (w 0x17b2480c47d08f6 0xfb429848d191a2 0x18f4482c4e31207 0xf9429849078aa2) (w 0x18ba485c8fb1213 0xce4485490d81c2 0x240a487c7a91217 0xe242134903818e))) (q (q (w 0x236c3174911884a 0x1c34458853291b7 0x9b2458c4fb018e 0x1f54485491384ee) (w 0x13e432589030c7a 0x190406384ef0f52 0x238a458c63b1162 0x18dc1648263061a)) (q (w 0xc2c21242638c86 0x2354214847b061a 0x238e3b8853091ab 0x190c31b82c911a9) (w 0x240e40787a891ab 0x18e406388b911aa 0xb14277864b09f2 0x235632086351162)))) (q (q (q (w 0x18d448488b711f1 0x1f5448786470c72 0x22c416288d50c7a 0x13e406386350c82) (w 0x1c5a458c4ef0c96 0x238416288b904c6 0x190c31a86410c8e 0x1364277864b0c72)) (q (w 0x31c27c888d1162 0x1ea419c874884c7 0x18e4321864104c6 0x134423d82f909de) (w 0x31c27c888d1162 0xc2c27182c484c7 0x1f5447786470f52 0x134423d82630c7a))) (q (q (w 0x31c31a86411162 0x2234277864b0c86 0x240c31e426389f2 0x153c2a889070c8e) (w 0x1904277864b04c6 0x31e27b80c70c6a 0x98e269854f0c95 0x10ca269c2af1049)) (q (w 0x64410644338326 0x6360c681ac841b 0x13b20d6c2ad06f5 0x64c21b437b8886) (w 0x82e0c8820a886f 0x73a1bec2ad06f9 0x63c0e841cf831e 0xc1e155830683a3))))) (q (q (q (q (w 0x82216ec2a905b9 0x64410342098322 0x74e0c781d2840f 0x1242184c2ab0611) (w 0xaac38f44918882 0x119e21f846689db 0x11a2235c43f08d5 0x2043994469887e)) (q (w 0x1c7e221883e8e2f 0x20e2399c1931069 0xaa416d47498326 0x8ee0c9823a85b7) (w 0x137a26ec43b09b9 0x6240fc443b8876 0x6ae0c381aa83f3 0x10b2165c2a10595))) (q (q (w 0x62c217442d8316 0x10be120860e8317 0x214226fc5510fd9 0x102445147ed8882) (w 0x1e6613c8798904b 0x224a101c2030f39 0xa1c115479d8aa6 0x20e61478844906b)) (q (w 0xdd241fc28b113d 0x12542554375854a 0x21461fe83de908b 0x1cfa3ddc2b90f75) (w 0x1e1c3c4473f8552 0x224e1d588fa8f13 0x22acc5590001 0x15940ca40018ab6)))) (q (q (q (w 0x6562b381948ab7 0x15da158c5730561 0x15fc15845658b06 0x158e2bc85628563) (w 0x15d22acc5790ab1 0x15bc00045678af2 0x64e0c980148003 0x520c7c18f0029)) (q (w 0x17ac00a41918322 0x15ce31080148adf 0x522bac62b0029 0x173400a45778c4e) (w 0x15fe31680148af3 0x522c1c6250029 0x1c0cf40158b16 0x36006819e800f))) (q (q (w 0x67a008c011033d 0xa9c216419f8c26 0x62e153818a885b 0x62a216c4390859) (w 0xabc219418b8872 0x10de21e84368873 0x1d222c5c2af0e65 0xabc11d45cd855e)) (q (w 0x64e15781928477 0x1fb20cfc68f033d 0x17cc2b745eb8626 0x15ce34985728adf) (w 0x15da2bac69f0ae9 0x17542bc45778d36 0x15fe351857e8af3 0x522c1c6970b05)))))) (q (q (q (q (q (w 0x103445e40158b26 0x188620488a48c27 0x22ea312c173107d 0xb043dd4627881a) (w 0x18b6202889c8c57 0xcba399c40b1125 0xbf41914749858e 0x12ac24288e28647)) (q (w 0x126c320863508ae 0xc8a255c0c70c8a 0x126c2a643238936 0x1fb619186368f77) (w 0x12ac323883f86ae 0x109c06386450672 0xce441f44ab8712 0x340038190907f))) (q (q (w 0x22761f284249127 0x1fb244fc5230a99 0x742451c3390696 0x16c09c48a580b6) (w 0x49c12e48b184da 0x22ee06f8398916f 0x98c32348bd8c5e 0x18e2131c31306ba)) (q (w 0x18ec27c888d0fda 0x1fb619c80c70c8a 0x4dc101830911cd 0x1fb438b816f02da) (w 0xb1406386091222 0x80e10286350c82 0x18e4321838f0955 0x190416284ef0c96)))) (q (q (q (w 0x18ec27c888d0c6a 0x9dc09781508957 0xa1c10186308c13 0xe2c26b84fb0c5e) (w 0x10cc32184230706 0x18d432082c5018e 0x190c24d854d0956 0x18ec29184f9111a)) (q (w 0x18e2101c0c70c8a 0x191c48884f9107e 0x18ec44682030a9e 0x13e406386430c8a) (w 0x190416284ef0c96 0x22cc0b542038c6a 0x21ec2f683a5118a 0x223427d862f051e))) (q (q (w 0x18ec17e83e50a46 0x18dc16480c70c8a 0x80c188830d05be 0x190c27c86390c6a) (w 0x2234321849b0a9a 0x191431d852309f2 0x228c21244ab818e 0x20fe08e86128fdb)) (q (w 0x18e432184ab0fd9 0x18ec27c888d0406 0x1ea2255c0c70c8a 0x153c32387ed891e) (w 0x13bc325864104c6 0x227a101c4ab0406 0x1f4c2a64263893a 0x227e24e854c8957))))) (q (q (q (q (w 0xcbc02cc0590611 0x101c31d4309866a 0x13dc10148a38c6e 0x2bc10f80d48407) (w 0x22ce0b5814f02a6 0x742462c3f31135 0x1c3e248d580ae 0x914470c00d0022)) (q (w 0x238e32082990496 0x582473c2790a6d 0xd5c21248ef81c2 0x78c139829a91f3) (w 0x18d4320876e91f7 0x91c12688e08edf 0x241e28d89038c82 0x1532484c11f07bd))) (q (q (w 0x26c14d490b8a3e 0xa62487c27702a6 0x125c2a649158f32 0x246627e88ac922f) (w 0x190a48dc76f0845 0x236c24284ff0fc6 0xce432385350a62 0x13fc45e47e38a92)) (q (w 0x1f8c45ec90b0e1a 0xe94325876f1222 0xddc1e385af0716 0xb1448d83b30c72) (w 0x80c32486350c82 0x10a426c84ca8fc7 0xbf408f83e291b7 0x9e432285cf0c62)))) (q (q (q (w 0x14d4244891d8506 0x24441ab86370a62 0xddc1c5851f0ede 0x190416283b30c72) (w 0x246c10186490c6a 0x13f432147e38fc6 0x237e1bb88de923f 0x191a490c07b02dd)) (q (w 0x14842a64923922e 0x1f8e3f1863a924b 0x2232493c1bd1199 0xb143f184230766) (w 0x1dbe3b786350c82 0xa723f1c0d902dd 0x98c322492983de 0x1dbc1e2891a9257))) (q (q (w 0x1dbe31a8641058a 0x232248dc0dd02c1 0x1244298492d89e2 0x7ba498c4e7125f) (w 0x147c48b4933847e 0x24de1108536926b 0xdea3c4c84b0f11 0x147c1ee49398442)) (q (w 0x24f612082989277 0x4260b58109029d 0x5540a980b101a9 0x10941898788927f) (w 0xafc101863507e2 0x24e429b47898ede 0xa0c49e49398a62 0x11ea4a0c17b0b5e))))))) (q (q (q (q (q (q (w 0x19044704943861a 0xf94465853691c3 0x23de47b86469197 0x153429180c70c89) (w 0x192427b86430942 0xdb24a2c63b0c6e 0x117c25d84b903d6 0xf7418f8414928f)) (q (w 0x251c470431f8a9a 0x24e44a3c4eb057e 0x190c32284890c3a 0x191c48584a1093a) (w 0x130c31b83e5126a 0x18e41bb831e9293 0x242c250864309fa 0x18f44a2851f1292))) (q (q (w 0xb1218fc63b0c6e 0x247a4a2c3f707f2 0x18ec31b890b0942 0xdcc1ee491f8faa) (w 0x192427c87d49293 0xc7e31e831f123e 0x24e4441c3891105 0x252e141829a923f)) (q (w 0x122415c823b1201 0x10443208635063e 0x13f43d4494d8faa 0x254610b826c929f) (w 0x1274322831d1299 0x12e422e831e929b 0x2534323431f8672 0xa6a4a6c90b126a)))) (q (q (q (w 0x2556141895383da 0x6140c0858d0b9e 0x104418f841492af 0x24d4323831d0912) (w 0x127432284a10c86 0x251a18fc94d1216 0x122449c85310576 0x128424e86430c8a)) (q (w 0x191c18f83e51216 0x104418e84c3126a 0x5dc4a085ce863f 0xba417284b8926b) (w 0x12f417784ba9283 0x25360f684be928f 0xc7c32484f71191 0x10c6218847a863f))) (q (q (w 0x141c285821109b9 0xa040f388e08423 0x232613f800c8a0f 0x182c07a80ed1109) (w 0xc7e18f863a8c17 0x2382442c27904dd 0x18743a184e508ca 0x1ccc19c833d0c8e)) (q (w 0x1cce31d84891196 0xb241cb83d90829 0x191c19e84f70c86 0x149c31880c70e66) (w 0x148c322851f0c92 0x18e418f864b0c76 0x134429947338faa 0xc7431a84891202))))) (q (q (q (q (w 0xaec1fd827d11ee 0x1f5420880c70572 0x147c32485270c62 0xc7c31d85230c8a) (w 0x82a399c73307ca 0x256613788f7842a 0xbcc3a1495b84e2 0x13e4324495d85da)) (q (w 0x1ccc18f863b0a3e 0x3b407287c4863f 0x257e40784248e67 0xa6408a87bd022d) (w 0x257c1d984228f7b 0x1e26440878892c3 0x248c4b1c95d0eb1 0xc7c31e889f0c8a))) (q (q (w 0x1e243b8863b0a3e 0xc7c31e86410c6a 0x123c49c47898c92 0x240422e84d2913f) (w 0x24aa4b2c4890e86 0x1e24101863b12c6 0x248c495c31f0c7a 0x9e442f829a9247)) (q (w 0xce427b864308ae 0x142a42fc647092e 0x115c13c82990466 0x109c1d284f70c86) (w 0x248c293863110be 0x18f43c4863b0c96 0xc7e4958647063e 0x45408b80af01ad)))) (q (q (q (w 0x217e0f6829c8f13 0x6042c685af049e 0x6142c649238306 0x5b430585af00ee) (w 0x18e42f6816b0ea6 0x24ae245847a8ea7 0xed61df83b50589 0xefe1e883c90589)) (q (w 0x1c2a1e4c24f0539 0x12e21e8c3890622 0x46c12f470b8916 0x13a413d853492cf) (w 0x9bc05d820a92d3 0x24b418f496b84d6 0x24b6324863b0a3e 0x1dba4b6c4e911c1))) (q (q (w 0x1d0a4b7c2bb057e 0xa144704971901e 0x1c2e407870a92e7 0xc7e18f84ef1259) (w 0x5b23a4c2f90e91 0x1d241ee492d80fe 0x25d61d28749872e 0x126c3e9845b0c85)) (q (w 0x182c0b749778c8a 0x1d4c2c688bf00fe 0x182e0bd81850bda 0xb7a3a9c377072d) (w 0x182a45fc32f05ce 0x16bc20c860b872a 0x18f418f86370786 0x23744ba43c3874a)))))) (q (q (q (q (q (w 0x147c1e1863906ee 0x192431e831f0c6e 0x1f121e1c63b074a 0x10ea4bac07d00f2) (w 0x10ee26584cf041e 0x22ea265c4e70589 0x24c416244cf875a 0x191428e87ba9177)) (q (w 0x25e628f88ac9263 0x4d410b822104d9 0x7a4042851b11c2 0x73c3e2894d1206) (w 0xaec23080570e7e 0x120c197833311b2 0x23c4320863505be 0x13cc320858b09e2))) (q (q (w 0x13c418f863712f2 0x13cc31c83770a3e 0xa740dd8046810b 0x34c396824f022e) (w 0x6142e785ed0b5e 0x163420d892302fa 0xd6c1a68353058a 0x18d4042833912f2)) (q (w 0x1904278831f0c6e 0x8863dd8644810b 0x13c4321851f010a 0x18f432483c30c76) (w 0xe5c01082ca810b 0xddc3a442cb8732 0xb1424689388787 0x257444183d28e7f)))) (q (q (q (w 0xc0449547498912 0x248e28f83c291e3 0x23823ddc7bb0c85 0x141c14c492b8502) (w 0x147c31d4507853a 0xfea4bdc8ad129b 0x23b4495497d8576 0x182c2d7897f91c6)) (q (w 0x25ec46e863d0832 0x18dc31e864909fa 0x9e448a460b863e 0x24664a6891891bb) (w 0xca61668329129d 0x1ccc19489490745 0x11ec31d82f9060a 0xec42d783a50912))) (q (q (w 0x214325860b1232 0x190411d863d0c92 0x19244a6831f0c6e 0x11640d284488653) (w 0x190c1948930834b 0x18ea194c64909fa 0x18dc20a83390786 0x1f5431c8649063e)) (q (w 0x21631e80850652 0x14d2194c2330a0d 0x8741bd43c39256 0x19244a6808488b3) (w 0x141e015818c810b 0x2432305c30d0f09 0x3640b785ed126a 0x243618283328e67))))) (q (q (q (q (w 0x12e2388c3010e21 0xc041974919861e 0x20861a688209263 0x12244ae88830589) (w 0x1da402c8334926b 0xafc1e9405985aa 0x1740b643d38572 0x20924a6c3371293)) (q (w 0x854103497b81c2 0x260622f88a0840f 0x23d627c84ef11e9 0x1634194c3290a15) (w 0x115c27c87d50692 0x192c27b86430c8e 0x13e43ea841509de 0xa0c471498389de))) (q (q (w 0x255c2d781830b9e 0x16341ad897e930b 0x23d44ab85af130a 0xc7c31b80851306) (w 0x25dc2a640858c7a 0x25de048804691eb 0x73a4bfc4fd0c71 0x232c23d847d060a)) (q (w 0x25e411088cb8912 0x147c4bf864309a6 0x21431e863b0c92 0x22b2110c31f0c6e) (w 0x25fe26989799196 0x18fc3cb85650595 0xb2e1bb831f0c66 0xfa416583470839)))) (q (q (q (w 0x884323844507ce 0x18f404286490c76 0x232c46d861c8597 0x21428f83e50596) (w 0x192411083770c7a 0x25fc18f86370c76 0x21428f831f0c6e 0xb2e31d86490c7a)) (q (w 0xc221a3c2bf113d 0x13c41f283470e46 0xb2c042851f0956 0x884324863b06ee) (w 0x18f4393831f0c6e 0x147c16586450f76 0x18da165c63b0c92 0x18f428f831f12f2))) (q (q (w 0x10ac21d4565810a 0x190c26985650c8a 0xea42b3858109e2 0xddc16583ab0faa) (w 0xf9c28f8221072a 0x18cc31f863b07d2 0x88632480850c7a 0x1d0a165c1b50319)) (q (w 0x25cc063846506a6 0x173c1f284890a6e 0x160410843a987d6 0x192c17084570ace) (w 0x13dc27780c70c86 0x18cc31f83a90c8e 0x884261831f0c6e 0x21431d83e707d2))))))))) (q (q (q (q (q (q (q (q (w 0x13dc3dd40c78c7a 0x88406386450a46 0x13bc3ea40c78c76 0x88431e80c709f2) (w 0x8461688334818f 0x238c13f88ed11c1 0x25d438b88e48443 0xf9e1bb83988753)) (q (w 0x1c8a21dc6390e66 0xea431c833506ee 0x18ec042841309fa 0x18dc31e80c70c92) (w 0x1d4c31c43a9863e 0x159619a82c705aa 0x43c1df82450e3d 0x55405a808b0222))) (q (q (w 0x16bc24680cb02a2 0xa0c0bd85370a6a 0x1f4c2b2807f0bda 0x190431a83a91216) (w 0x104c1f2831f0c6e 0x18ec1f585cf018e 0x22e324863d010a 0xa6414d824b03dd)) (q (w 0x6142d782830753 0x31c04583bf8b1a 0x21431d83eb0b9e 0x2544a5408b8c7a) (w 0x104c27e843a812b 0x25431e80c7010a 0x18f404283eb0b9e 0x10ee0958168812b)))) (q (q (q (w 0x18ec04580950c91 0xa642788458812b 0x2543ec82830a6a 0xfac2e783e50116) (w 0x22b431e80850c76 0x22e31d86490a3e 0x13bc32584570651 0x18f404280c70826)) (q (w 0xefc32384f70c86 0xfac2e780c70116 0x22e31e80850c76 0xd6c4ab82210b5d) (w 0x18ec1f585cf0116 0x31c18f8637010a 0x22c4c2858d0c7a 0x5aa042c63d018e))) (q (q (w 0x13c445c408b81de 0x19044b7851f0956 0x21418f86370c6a 0x25604283cb0776) (w 0x22f2063c7710e7d 0xddc1e685af074a 0x31c04283b90c72 0x21431a864112de)) (q (w 0xc2204ac649012a 0x1f4c485422185ce 0x256324863b012a 0x12e422d88b911e9) (w 0xf2c2b883bb091e 0x18d4320896f0efa 0xca618f8637010a 0x19043b78771068d))))) (q (q (q (q (w 0x147c19480850c6a 0x257418443298c92 0xca41dfc2b905ce 0x2144b7877d012a) (w 0x18d4320831f0c6e 0x25bc3be84270c76 0x18dc04286350c82 0x13ec3174095863e)) (q (w 0x16bc1e5864b0472 0x115c2858203079a 0xe9432384f70c86 0x25410183cb0c96) (w 0x25bc3be8427010a 0xc7c31b86350c82 0x24d41104329810a 0x1df421384138572))) (q (q (w 0x80c31a864112de 0xc7c31b80950652 0x24ac14c4085810a 0x118c28a83c2812b) (w 0x24ac2748534863f 0xc7c25f81e911c2 0x24ac18b8532863f 0xbcc2318515058a)) (q (w 0xca61c486410c6a 0x18e427888df0c85 0xca425c848f076a 0x190431a83a5063e) (w 0x154c32385510c96 0x14d424784ca8787 0x1184231892b0a6e 0x146a22cc6410c6a)))) (q (q (q (w 0x7a448188e109d2 0x25b429944ab897e 0x240c14b44cb9256 0x118c49584cb0966) (w 0x13bc32444ab8956 0x154432584ab0786 0x24aa1e1c5530c8e 0x19222b2c5371142)) (q (w 0x13c432184ef11be 0x159424783b50c72 0x18d41d283d108b2 0x191c2a8864b0c82) (w 0xb121dac3c30aa6 0x24ac1888533071e 0xbbc258846308b2 0x132a22cc6410c6a))) (q (q (w 0x14ac14b44cb9142 0x132c25a89030a36 0x18dc1e183b508b2 0x154c32385510c96) (w 0x18b21dac63b0c7a 0xf2c3b843c3823e 0x18d4265c427084a 0x153c32583b50c82)) (q (w 0x14342984565810a 0x18d42b883d10626 0x18d446345678c82 0x153c32585670c82) (w 0x241a31fc0850c8e 0xc8c32289010a52 0x13cc2c586430c72 0xae4177842309e2)))))) (q (q (q (q (q (w 0x159419c85670c7e 0x18d4323854f0c96 0xed431b863b0c82 0x1dc42124323810a) (w 0x190431a82f30acb 0x18fe27285348acf 0x135a1eec53907b9 0xddc32484f70866)) (q (w 0xa6410983dd06e6 0x18e421283e50a52 0xbf43f8892b11c2 0x12fc322848f03d2) (w 0x18d42b387430972 0x14ca1eec0850c82 0xf74213456789ca 0x2141da86370c76))) (q (q (w 0x24d448e43dd8646 0xecc31c83770a6a 0x18dc04285390716 0x18d440783ed06ba) (w 0xd8c10186490c82 0x191625885308407 0x203c1f682030845 0x190431a832307ba)) (q (w 0x80e04283b50c76 0x12e2191c3771275 0xca41dac2c5062e 0xe2432086350826) (w 0x191c2a8864b063e 0xfac20b431f8aa6 0x14d414185cf0653 0x1634162898509ce)))) (q (q (q (w 0xd6c1a6835307a2 0x18d41d2831f0672 0x1544325863b0c82 0x89a18fc5530c8e) (w 0x116448343dd81b2 0xd341a982c509ce 0x192c323831f0956 0x190431a85510aa6)) (q (w 0x1daa18fc203010a 0x105e1e585710ee2 0x18f410186410c6a 0x23e43234459863e) (w 0x116432582030a9e 0x1dc418f863d010a 0x153c3238357077e 0x190431a84590c96))) (q (q (w 0xc7c31e8203010a 0x80c31a86410ece 0x15c2042c31f0c7a 0x87414c42038696) (w 0x116610e8532863f 0x552255c23d11c1 0x1fc0b744e7821a 0x6ec04889288e2f)) (q (w 0x772048c11502de 0x12643174723838a 0x1cce0e682708e4f 0x1cfe1f983ef0589) (w 0x1974008800d0f15 0x1eee1f685368ed7 0x18ba3eac4a50c5d 0x198a44fc661093e))))) (q (q (q (q (w 0xac16547278e4e 0x114c33184bf0597 0x194433084370926 0x197c251862e915b) (w 0xb2c23a84531173 0x194c19784bf0972 0x194c39083090e4e 0xbcc17382ed0faa)) (q (w 0x197432882b90576 0x197c27b88ac88eb 0x194c19a86610936 0xc22390c661093a) (w 0x1c8422d84fd07a6 0x124c331849b0cbe 0xf4e330849d0ca6 0x11d432e89110f6d))) (q (q (w 0xf4c330849d0ca6 0x1c86003876a87a7 0x145426989430c39 0x1d0c244893508b6) (w 0x1dae28884b888b7 0xf4c32e865108b5 0x22b624483d288b7 0xd1c3b8894f0e91)) (q (w 0x194422d88ad126a 0xf4e1e984750cba 0xf4c22dc4f71171 0xf4430e43d38e4e) (w 0xf4c1a682c50716 0x194c328865d08ea 0xf4e44f87270faa 0xf4c16383a50ea5)))) (q (q (q (w 0x199432b86550a8e 0xf4e22d83d3073e 0x15c222dc2850a69 0x5b223ac3c50e16) (w 0x135c2814727825e 0xf9429a44338866 0x4dc09a878a8e93 0x11f418783068ea7)) (q (w 0x197439047d58906 0x227e1ac84248e43 0x79c456c24b0539 0x22f612282989173) (w 0xa242a648cb84fe 0x816102826c91b7 0xccc19a830d1051 0x238e13f82989053))) (q (q (w 0x28405281bb004d 0x70c17b8048804f 0xe8407e40498152 0x2ec13542f78062) (w 0x18c0a748e584de 0x240617e83e091eb 0x241e08e840902bd 0x1376107858109b9)) (q (w 0x11ba2c0c1830b95 0x6840ef491d8396 0x2dc01481908343 0x11ce0e584729277) (w 0x1d824a7c54b044d 0x2dc0c8495781ea 0x2536040894c92bb 0x5ba4b6c1cb0db9))))))) (q (q (q (q (q (q (w 0xb1c225497381ea 0x25b64b6867292eb 0x25e60f781b90531 0x16b24bfc1cf0905) (w 0x16424c1c5b901e2 0x10ac224498583ca 0x26260e5825a930f 0x262e07980ef0ea9)) (q (w 0x2636001800b01f9 0x1df24c7c1a90db5 0x108c4c8c42707de 0x38c073875e9327) (w 0x2d4434499582de 0x5bc0b683350062 0x207a018c75b10fe 0x20c16c481f81be))) (q (q (w 0x109c4888828932f 0x266603f8359113e 0x1db4196499b865a 0x26763c1887f0d12) (w 0x1e0c003801110d1 0x105e20b8766933f 0x1cf444549a1865a 0x89c0fb86d509ee)) (q (w 0x22444d086d70472 0xa041d2899f03d2 0xcb42a588870ece 0x1e0c43f8689111e) (w 0x267444780df04f2 0x10143c08299053a 0x2ec0d08230844f 0x20c3ba808b01de)))) (q (q (q (w 0x1d6c2a3854b00ce 0x21a20d0c87f0e2a 0x3be3ad80f301de 0x3bc0b7880b0341) (w 0x686202875b044e 0x68411f823d133d 0xf441108770844f 0x220a4d1c32d133f)) (q (w 0x10941ab877d0922 0x1d9c4d0887d1346 0x21fc3c1832d0eda 0x211c44349a38d12) (w 0x107c1c5853504f2 0x1e0c196854b0efa 0x253a4d2c68910fe 0x4d4443494f81be))) (q (q (w 0x1dd44a781f71076 0x1b544d28031132e 0x224439e888b09ee 0xe9436b80df126a) (w 0x1d9c4d0888f10fa 0x89c3c089a30eda 0x1e0c38a875b065a 0x8cc202868910fe)) (q (w 0x121c2ad40318342 0x31406184ad0aaa 0x41c0828345006a 0xd62a3853d0072) (w 0xccc19b83510f69 0x1ed41984039865a 0xcb42b883cb0606 0x1d6c04080030f06))))) (q (q (q (q (w 0x85410640c390fe 0xcb41d28766818b 0x21fc20286890f06 0x1a1c30d86cb006a) (w 0xc404087e3009a 0x5fc3ad840510fe 0x30c213403583ca 0x1ed44a6404d865a)) (q (w 0xcb4278804d06a2 0x13643f875b0006 0x5b402e84ff0071 0x13436b82390cae) (w 0xc2028689006a 0x21fc3ad80310102 0xe241738354806b 0xcd421384250666))) (q (q (w 0xda01cc32d06ae 0x101412186d7075e 0x6c40b7898d1252 0x2244044817f006a) (w 0x40c3c186890072 0x21fc01880810fc6 0x218a01ac75b080a 0xd42cc8359004e)) (q (w 0x40c0b6805d00a2 0xc40408405065a 0x1ed2013c87f0eb6 0x26742dd403585ce) (w 0x5b2013c405004e 0x9c2ed8037825a 0x21fc3ad80310102 0x12e2013c88d080a)))) (q (q (q (w 0xc3c241403188c2 0x1d42c4403988fa 0x1ac2ca404d80de 0x17ba026c04d0bea) (w 0x58202ec291051a 0x263c32c408980ea 0x68607083988187 0x1532113c12f02d5)) (q (w 0x111c22581d70992 0x75e1648327072e 0x1bbc00680070ae9 0x34003875e8607) (w 0xd563ae85ee868b 0xf82223c28d11fd 0x2142243c54b0a8a 0xa2c32644ad86ee))) (q (q (w 0x17446844c9851e 0x2384146860e80bb 0x156e12582450482 0xdf2307c13704dd) (w 0x342b7461b870a 0x17f400885fd000e 0x14cc1c7837a8d0f 0x8b413546cb8a6e)) (q (w 0x1c5610c826a845b 0xdea3aec3850359 0x84c38a47758eee 0xcfc1a486b08e2b) (w 0x4dc09a87608eef 0x6042d747818ce6 0x15141ef45cf8b9e 0xec42dd47e38a96)))))) (q (q (q (q (q (w 0x122425d483b8dae 0x221e144862e90c7 0x2162445c2870a02 0xc540aa488d8256) (w 0x1932448c3f3084a 0x222e280888b088e 0x1a42cc13510b1 0x9b2468c247049a)) (q (w 0x195a47fc7ff0416 0x1e2a494c63b051a 0x253e28087c5051a 0x4dc0b6805704dd) (w 0x13e410e8774931f 0x7440f784890a66 0x1c543fe47758372 0x3d40b7807b0eea))) (q (q (w 0xa6c0dc898f129e 0x2164279855b04f2 0xa3433247759116 0xddc26b87fd8c92) (w 0xa3431c488b86e6 0x11dc299494f8caa 0x222e494894f1116 0x24a444587490fc5)) (q (w 0x9ac08c898d03a2 0x156c109821d0ffe 0x24ec13647e38eea 0x6e4470488b82da) (w 0x24ee3f189298536 0xa3414d81b90e41 0xc9a3f1c7e31276 0xcee2a585490676)))) (q (q (q (w 0xbfc17d8375072d 0x1d241d7833b090e 0x1c468821d0cce 0x156c2d8854b0592) (w 0x5c32d860d0cba 0x1d241ef40178372 0xddc4688251043a 0x5c32f84f70cca)) (q (w 0x1dd44a7854b0a8a 0x1d4c08c865d0ab6 0x163c0dc805d0cae 0x209c033807b0ca6) (w 0x1d4c3f1829b02de 0xc54032401780ba 0x5a17dc09f014e 0x9e43f1401784f2))) (q (q (w 0x17400b82ff82d6 0x14cc24481d0802f 0x24a410e871503de 0xa6c0b781b900f6) (w 0x4dc3e282790fc6 0x17400b828d026a 0x5c17f805c802f 0xbfe4c7888a802f)) (q (w 0xcee2a4853f095d 0x43a1bac06f0b1d 0x39c01e81151022 0x5e00b87a487bf) (w 0x1242243c2750531 0x6ec087460d862e 0x54418c80628cb7 0xbc0b74749829a))))) (q (q (q (q (w 0x1f1627b84328ea7 0x14c4441850d07ad 0xa72286c4231102 0x183429a47e3849a) (w 0x9e414d460d8a66 0x135c27c875c9023 0xd7c1b282c48ebb 0xc443b883fa9117)) (q (w 0x12ba494c38f128a 0x9e414b44af8932 0x181428f85f89277 0x122449b861c932f) (w 0x14cc4948536926f 0x242629389089253 0x2676274827b0a65 0x9ec25f8513052d))) (q (q (w 0xf44123851a9343 0x268e2fe85f30962 0x17e420988df0be9 0x146c1d28389058a) (w 0x17dc30285ff048e 0x17cc27984ef09e2 0x104419684e90bfa 0x1dc41e587588827)) (q (w 0x268425984130bf6 0x25a44ce83171346 0x12ce2fe85f309d2 0x17cc1e881e9097d) (w 0x146a4b4c4630bfa 0x12ec294899d849a 0x25a6231896903d2 0x26860f4824d1275)))) (q (q (q (w 0x24ea4d1c7c70999 0x268434349a583d2 0x268c30244b38966 0x11ec02f81ce9343) (w 0x269e24489a388fa 0x17bc2ff81f71342 0x17f427a858b09e2 0x1384302852109b2)) (q (w 0x118c4ce84b30be2 0x16ac06f88468b17 0x17bc1aa85f70c0a 0x13cc27782330492) (w 0x13a42f8851b09ea 0xd5642783928493 0x2422427c4890a65 0x25142fc85cb06ee))) (q (q (w 0x18142fe85f307ca 0x123c1aa82c4933b 0x14d429887c7043e 0x17cc1ff899d0c3a) (w 0xd5630285210bfa 0x17ec3b886450841 0x17dc30281f706aa 0x13d427984ef0bde)) (q (w 0x13c42ff824908c2 0x17cc2c5868709d2 0x92625985f10bfa 0x14541aac2810a69) (w 0x123c14085328967 0x1a1c2598389058a 0x17cc23184610a2a 0x12e2230c2490bfa)))))))) (q (q (q (q (q (q (q (w 0x15c42fd44638a5e 0x13a4299848f0826 0x17cc2fe83d108c6 0x104c4b486868827) (w 0x772124c4610492 0x7a43f14413809a 0xd52231c68708c3 0x926124846309d2)) (q (w 0xb121aac2fd0bf1 0xbcc235436786ce 0x12ce28c81c108c7 0x16ca274c55b0225) (w 0x18e228ac67f075e 0x13d4280864b075e 0x16c228cc62f0b5e 0x14622c5c667075e))) (q (q (w 0x11aa28cc2870512 0xebc2de464585de 0xeb437147c78756 0x16e2371c7c70b92) (w 0xa723e3c6b90762 0xafc1b74969847e 0x1f1c363499d8576 0xfac48446e38dc6)) (q (w 0x171c1d686e08f8f 0x87c0dd88e09343 0x13a408a8299053a 0x156c1d2862f01d2) (w 0x45628c82870512 0x1f02274c2f1008d 0x1d6208ac253022a 0x1a1a28cc2b906f2)))) (q (q (q (w 0xda4026455b83d2 0x91c34349a986ae 0x13dc30249ab849a 0x1fde0b987f6935b) (w 0x160a4d7c24f0531 0x1ba4468800d0022 0x1c824d8c24d048e 0x79c39049b383d2)) (q (w 0x10941d9877c936b 0x203c44581ee936f 0x26ee24f854c9373 0x10da4dec49f0e6d) (w 0x10f42e64437855e 0x8ee21e823a8b9b 0x1322013c395004d 0x2f430d44c9802e))) (q (q (w 0x219e433832c8c37 0x182a07bc0f71315 0x1dcc196460b8556 0x224e00888928ee7) (w 0xc2262c4c509b9 0x10340d0403186a6 0x137620283e68343 0x1cd24c5c0e71241)) (q (w 0x101c46f47358812 0xefe17683be91bf 0x2472477c40d11dd 0xafc315491d8a4a) (w 0x150e2a285428c57 0xf7a414c3891051 0x154c48b43df8332 0x25961598964922f))))) (q (q (q (q (w 0x246a1f1c40507c5 0x154420e440d881a 0x236e29388da9237 0x10620ebc4a503ad) (w 0x1407f49bf87fa 0x17c18340fb81f6 0x224a07fc47b08fa 0xffc2674893833e)) (q (w 0xa2e145873487ff 0x2472267c28f11dd 0xf444144735893e 0xf7e00283de9053) (w 0x98a200c401122d 0xae44b24263880e 0xc8e202832291df 0x248a0ebc40b03ad))) (q (q (w 0x87414b4405880a 0x234e24a88d2922f 0x9fc067812b0e91 0x116414c40cf8016) (w 0xfac08f84ac88b3 0x1d2600187e4895b 0xa5a143c287110d 0x15f40c547e5847a)) (q (w 0x247622a8448910f 0x10f4160844101fd 0x12ae11f84aa9247 0x110425d4965853a) (w 0x13ec06249c1887e 0x31600280290462 0xf8a4e1c12b0115 0x271619983e385f2)))) (q (q (q (w 0x5aa4e3c4ff050d 0x259414349c981d2 0xa4c29949658512 0x273625582989397) (w 0x252495c1e71256 0xa1c4b284ab03d2 0x227420249cf8512 0x25bc46f86370efa)) (q (w 0x18d432081150a7e 0x18e427d86490c76 0x271c32182870a02 0x78c19d41158512) (w 0x24ac2c6433b92ca 0x45431e833b0692 0xa1c27a864b08ae 0x191c4e3864312ca))) (q (q (w 0x1aa208ac289139e 0xcd2143c59b0682 0xfd429a428992ea 0x101614082988677) (w 0x163637c84570e0d 0x1c00680110afd 0xc142ab457f8de6 0xe7c19745578006)) (q (w 0x18ee17e84708c6f 0x238218dc31b00c9 0x9b2320c55b0522 0x8f414c4643816a) (w 0x1743e082750c97 0x227624488e68f83 0x19063e081e90c81 0x8fc25582910d0d)))))) (q (q (q (q (q (w 0x19043e0805d053a 0x12ae1f987f080bb 0x64a320c0050271 0x10f4003800d0022) (w 0x7ee0fd88928f83 0x22fe45f82a9065d 0x237e11f823d0d0d 0x237c08a80170be1)) (q (w 0x24ae0f2858891cf 0x239e47988e70531 0x17e02b805f0665 0x17b2406c1e91019) (w 0x17d2479c5ff0946 0x6ec3de49658592 0x9b24b7c29d0846 0x5c2d9427b84f6))) (q (q (w 0x1c8c2404975822a 0x7942d988610b86 0x17142d6858510b2 0x1ea4033808100fe) (w 0x152c2df88d90666 0x16ac2d787690a8e 0x1fc430583170812 0x16ec43c888f0772)) (q (w 0x141420f85b50b7e 0x1da627e888e8e47 0xcb2430c4f3111d 0x172439189c7884e) (w 0x16ba391c861065a 0x172422b885d03ca 0x17142c2888f09e6 0x1c8c19c835706b2)))) (q (q (q (w 0x21e419687690b82 0xe5407a89828e47 0x217624c85ae8ed3 0x16fc00680110b59) (w 0x160a430c5bf000e 0x1ba4008800d000e 0x44003818e911f 0x3400386149307)) (q (w 0x97a4e7c6ab0022 0x10ac42b49d1822a 0x127c37a4857893e 0x45431849d38946) (w 0x46c2ed4631810a 0x275e0af828b13ab 0x1cd24ecc1151379 0x262447049db8856))) (q (q (w 0x9cc0c78831111e 0x148408a819f0f82 0xa0413c861103ee 0x92403587ca9313) (w 0xf5425181a90e5a 0x107c1b6859d012a 0x146c25c81e303da 0x11044e087870dca)) (q (w 0x110c16082c3087e 0x13cc2788007057a 0xa6414084f50e42 0x2534080810e812b) (w 0x107c1b6804707aa 0x35c28d84b903da 0x11044e087870f6a 0x110c16082c3087e))))) (q (q (q (q (w 0xc0c4c4800d057a 0x13cc27884ef0506 0xa6414084f50e42 0x107c1fd4095812a) (w 0x11043c3851b0972 0x110c16082c3087e 0xa0414180950022 0x127c23840958532)) (q (w 0x19c206bc5250396 0xcb42e986730652 0x454146864c8653 0xf5629087de86db) (w 0x2523efc12713a9 0x1cd4308409588c2 0x2624215826b1206 0x67c1818573031e))) (q (q (w 0x44003888f0e42 0x1214244800d1126 0x93412182470882 0x90e27884ef012a) (w 0x143c12189cb0975 0x9aa04ac0950a26 0x6a430f424384f2 0x9e4299450f851a)) (q (w 0x1cd61d684dc8a27 0x19e2481c06f0d65 0x16e24a6c5210a3a 0x15324c4c0e101b6) (w 0x60c00a49cb8aa2 0x6042c249d58af2 0x14403149dd8306 0x187a4efc15502a2)))) (q (q (q (w 0x49c2e5461f822a 0x10242fa49e1823e 0x4742e949e3880e 0x17c406e866e93cb) (w 0x37432a49e78b66 0x166a4f4c9890b62 0x524f5c17902f6 0xcb420a49ed801a)) (q (w 0x27be20883b10aa2 0x3400880070ae5 0x4418149f18dca 0x19b419f83288607) (w 0x174c2c881830822 0x27ce1ad84be8653 0x13ec33780e10c99 0x45412e49f589f2))) (q (q (w 0xce163803293ef 0x1f2a4fcc02902d5 0x15324fdc4a500ea 0xa4447349fd8946) (w 0x2806410874293ff 0x24e1788093008d 0x26f433081a90de9 0x127c35749bd83be)) (q (w 0x1a141bc4a03894a 0xef435e85d907e6 0x281e24c8840940b 0xc9a504c38b07ad) (w 0x842193c2c90942 0x2742108c77d0106 0x4b43aa4a0b8a4e 0xbfc0b54a0d82da))))))) (q (q (q (q (q (q (w 0x1572507c12f05ff 0x1d5211ac237046a 0x4ac2b442378262 0xb6603e82d88abb) (w 0x21d2508c1270d6d 0x9dc5074a13825a 0x28561b484bc941f 0x120250bc1150a99)) (q (w 0x1ada50cc48b0602 0x109a45bc115116e 0xfbc4454a1b86b2 0x287e2138a1d8846) (w 0x17da510c8c506f2 0x38c21d48b7916e 0x288e12586188877 0x9fc30c4a25853a))) (q (q (w 0x28a627b86be944f 0xde2515c88913ed 0x117c4314a2d8696 0x28c629386b6945f) (w 0x1b1a519c821097d 0x149c50b4a359396 0x28e62908a16946f 0x1b140fb8521116d)) (q (w 0xf1421148b78caa 0xe340aa4a3b92be 0x108c212888b0136 0xf5608a83d48137) (w 0x108c21283c71115 0x14840fb8a2a947b 0x28fe11982989457 0x1fda520c21d0a69)))) (q (q (q (w 0x1fde2dc8655022a 0x27f2521c4f10d7d 0xbf406b49fd822a 0x1f4418b82c4948b) (w 0x6a440a4a47897a 0x259e08a89669493 0x28a2112c1150449 0x96a525c6390946)) (q (w 0x29360fb825b822a 0xa62527c1ed13e5 0x4544dd4a51848e 0x444381a49377) (w 0x1dea000c1f503e6 0x78c0b7829d01b2 0x6960f081db00ce 0x6920fac1a90ff5))) (q (q (w 0x15c20d2c1cb022a 0x221e212842707e6 0x1f82094c1290d6d 0x4a42ac857b085a) (w 0x185c341825b0392 0x218c361442d83ee 0x148427786c48af7 0x251422e8a008fc3)) (q (w 0x1a94244853707ee 0x127c25286c30d82 0x294e34286bd0932 0x3640ac81670bed) (w 0x28920b3c0670232 0x8e42dc82970502 0x78c0b382290466 0x45412f81db03c2))))) (q (q (q (q (w 0x15ea0b3c1a90946 0x112c0f1845508ae 0x128c00d802103be 0x77c0f188628037) (w 0x115422b801f0d86 0x15f40c58449089a 0x400d8229046a 0x1b040b381c9038e)) (q (w 0x45430b86bb0d06 0x294a000c1a90946 0xa0430c401b8506 0x1b1400d8a2a803f) (w 0x18e432a866f09ee 0x4544fe86bf0a9a 0x154419686390cde 0x19bc51886b90d8e))) (q (q (w 0xcb450b866e8043 0x1b0c2a986390932 0x1f8435c8021012a 0x28d2010c66f0042) (w 0x128c35c832d022a 0x1b0c2a9854c82cf 0x19bc08a8167012a 0x18e425186b9065a)) (q (w 0x15c228833082cf 0x28644788301039e 0xe3c500882107f6 0x1a9424485370a66) (w 0x129452986c30d82 0x1a1435e8499093e 0x8601082730c72 0x15320c5c4e30a69)))) (q (q (q (w 0x45436385510042 0x1afc35c832d0cde 0x59c521402182ce 0x863378a310042) (w 0x10920b3c4890979 0x27a42fb423586d2 0x59c482880e8663 0x6a451444498912)) (q (w 0x18622bdc6c50897 0x11240f4801f0ace 0x112634286bd0912 0x7dc3fd81f70001) (w 0x56c12f40018caa 0x7840d28a170bee 0x40fa81cb022a 0x291a000c65503ee))) (q (q (w 0x165c50d889f1222 0x26a403a806b0d4a 0x76c0d281e30bee 0x45434286bd03c2) (w 0xe24523415b8396 0x1b04225815a834b 0x42a786c30892 0x632a81f70d8a)) (q (w 0x76c0adc1e30535 0x9cc32a81150af6 0x135c05e875c83eb 0x412a81f484bf) (w 0x292c363865503ee 0x195433781f70d8a 0x1afa000c0210c72 0x195408a84f71066)))))) (q (q (q (q (q (w 0x1bc50387fa83eb 0x7a40f386c30b2e 0x28fc14e801f03c6 0x1a9411984c3022a) (w 0x1af411c85b90eda 0x19bc32a81f50d0a 0x436380210c72 0x28443fb85d883eb)) (q (w 0x1afc352801b0eda 0x1af42a384a3094a 0x20e42dc401b8d0a 0x1a1435e877f0eda) (w 0x10a441b42558bee 0x1b0424488310a66 0x45413081c50396 0x1b0c45b82730893))) (q (q (w 0x284412a8a170a9e 0x1b1c32a85f70036 0x1dc4286401b8d8a 0x1a9424489630eda) (w 0x127c25286c30d82 0x95634286bd0932 0x652112c2250ca9 0x4a4216855909b6)) (q (w 0x72c0e481c707aa 0x1aec3418a1704b6 0x1b1436386550c2e 0xefc0f7412984aa) (w 0x109c50b887f1336 0x14d43b883ed1372 0xa6c0dc8619043a 0x68c09482730532)))) (q (q (q (w 0x1af411281a9034e 0x6c12a86550d0a 0xf740b541298c72 0x45412e81150232) (w 0x6e31c801b0caa 0x14d41fa88890891 0xa6c0dc8619043a 0x1b0c00d82730532)) (q (w 0x1b1c31c81290a9e 0x9cc4fb401b8d8a 0x8cc4618a3f1112 0x19bc00081f50036) (w 0x6e27780018042 0x19542828a490c3d 0x9cc1ea40218d8a 0x230c14c88890253))) (q (q (w 0x6c36280210466 0x18e432a866f0002 0xd9a000c66f1462 0x864299401b86c2) (w 0x115c2574021843a 0x68e23282c4832b 0xd7c0d3c5710845 0xd943b841f5884a)) (q (w 0x221a112c4cb03ea 0x1d2a12ac3ef101e 0x8fc30c425d86ca 0x41b3c23d06c3) (w 0xa740f3801e87bb 0x1bd21eec3dd0532 0x1372216c7310f9e 0x117c4f9444981b2))))) (q (q (w 0x6861d281a08897 0x12be24e84930d61 0x1ddc2ca833d0b45 0x143625186ac89b7) (w 0xeac36b4547894a 0x1534455850c8af7 0x27a406f85aa8a1b 0x344c1457d872a)) (q (w 0x3409c4617833e 0x148c37f461f8022 0x274c2a646558a3e 0x1aee25188408d4b) (w 0x127c30184890c01 0x122436f47318932 0x3bbc7d70932 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660227911766),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,12550848575),(13,8892357580805304238225),(15,117660429123670),(16,15839207605),(19,778327),(24,1121528814205788361),(25,6124994650490130194503),(26,1035947225669755014),(27,87421711663243),(28,129207784546474),(33,7822338328240803946633),(36,8597119583838369095820),(37,313095504809186275352175777794765800718471),(38,927828394320977935),(44,8634116676221453066444),(46,16174530623),(47,114363102224523),(66,6308741166),(68,28412671625756449282711574),(69,100615985512595),(72,72543518999077241895461014),(73,941344690694856838),(74,2040049),(77,564568668108927922370963021969),(97,8486511180284925698087),(98,57128607994349596349423751),(99,614091408168631960482851913922),(103,815238954265763984),(107,486447588594638895),(119,963870935705796703),(123,824246153117778006),(125,963870386419859607),(127,1062978719843991756),(132,66498926681891257304948876),(138,516155),(148,851243555451494426),(161,121508115734677),(165,121508719665298),(173,1540145),(179,132506923434160),(197,133605428469948),(198,100066833784966),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,38690090848697359412887599),(203,873791246241448070),(207,13087703208),(208,977328953398583327),(209,72846377841457033391915177),(210,72846193342493847952310448),(211,9187505493132220924098),(213,10847144907794660253702),(214,117661972979858),(215,1116994970223206443),(231,12483649674),(232,15704875146),(233,128655344099466),(235,2596433186912321187352619006943279),(249,16616688732438838669006218255830958086),(250,9187505493132220842129),(252,11289920815357093109778),(253,1026923531660058792),(257,75264044999737504878420162),(258,1094478076094660755),(259,851282596369686674),(260,1089973376620331187),(261,1089971177462849682),(262,1089973376486105234),(264,564568667813838571134732460167),(272,8634053621978312048841),(274,1121521666641903761),(275,102815008792726),(278,846779546699489450),(282,132506252443793),(283,64684431138816591129526358),(285,1859799),(289,12550815914),(292,136905372188702),(298,75264524628598619060584605),(301,549472143847866410),(302,123708548259985),(303,9003105606939358675099),(305,576519582283063358),(317,102816485359770),(323,8265069165717538734161),(324,62871780211578860045393958),(325,409860003831472142),(344,14794739153262386675778),(357,100067437764751),(364,1040445877024596103),(365,977398780709625990),(366,1035941177416278150),(367,69521130771167260737863874),(379,896316391606640786),(381,6493956555211755569288),(383,873801694353547418),(385,1089996466230198386),(387,113263389532298),(388,1053956675907190982),(397,130302598029450),(399,16443211957),(401,517964540790104138),(403,3800452665383265624078),(404,62266542601589535667847226),(406,1835103),(408,7896026205551489368087),(413,134155519623325),(418,1026919682362458202),(419,1117025764669882573),(423,8412670175645416308881),(426,711627570298839070),(432,963872037365252182),(435,117660160811094),(438,102266795712559),(440,594278926414552331282430550159),(442,6715263404610951700495),(444,8412728726838417309849),(445,1117027414004367540),(446,133055135768722),(447,132503769120937),(468,131954013053072),(474,596757225045801650684908077250),(475,16376365117),(479,132505715466441),(481,4243165518152532975645),(484,16711549081),(488,1026942225639678146),(489,119309226336310),(490,517946946456313882),(494,117660227608662),(495,6789163014883785252999),(497,7489927583114235363354),(499,4243174525351855054870),(511,436896998114123801),(512,549501283456376894),(513,1085491220020134095),(514,1507509),(518,3210012709596625575950),(521,510079054068609174386283765802),(523,1121521666642010306),(534,131957100691567),(535,12416393270),(536,1094504467595583690),(537,5030641767175432444328564204421298),(538,36876480672772091640733722),(539,16242262243),(540,15705358563),(541,716158662683549838),(547,12482764855),(548,680106771759169623),(549,8892371088853192482961),(556,15839232181),(557,134155184021661),(560,16712081577),(561,1117024664621359272),(563,1080992019110232232),(564,1117020816129196200),(565,1117024664621220008),(569,36876296263881447094837295),(570,616566986015765833424005963970),(579,12550865077),(584,131957302051020),(597,68917073748281861346967709),(598,36876480686282340498366493),(599,131955220668523),(601,131957033476281),(610,1819521877275213875),(612,12214329375),(613,1121521666642018498),(615,391843406298734606),(617,16242229475),(621,1080977169931051089),(622,517963990832963606),(623,544999333096251417),(627,66498926812511039862808716),(628,941344690761965702),(630,1026940026280878283),(643,100066833784975),(644,4722911482202070376473),(646,69520835262927374702329903),(647,4243215040154167599151),(649,16376496315),(650,9150422813659485626426),(652,8892357587951592947865),(673,553960348433203222),(675,126457662529583),(682,14351864145614343323654),(683,8671005660219421343883),(684,14942159955973048975366),(685,1085466478122352670),(686,87421711753363),(689,3318037),(690,1026944424058880194),(691,133606502006965),(692,87421510426771),(694,3186995),(695,711649014735487006),(696,9187505493132019597506),(697,1035908187906162790),(698,1089951383434608754),(699,1080944184179867760),(700,702641815480746012),(701,1116946039942357079),(702,6715326495140123959319),(703,136351522816120),(704,5829873742162616893457),(705,1053922586415644778),(709,9150404799260976144438),(710,9150675058121249792105),(726,684627416971264024),(742,1859767),(743,702645111263445025),(757,130307833077937),(772,990894733030301844),(773,1026942225639629000),(774,134156526633148),(775,846779545692659851),(776,102266662355002),(777,391843406298734618),(778,927821796849270862),(779,125356406562984),(780,117659825143894),(781,133055739748507),(782,134156593750236),(783,8412526037914063437979),(784,414381198463688735),(786,391845605254864921),(787,396364600662482975),(789,123708951339206),(790,4243165518152532975642),(792,12483018798),(795,977399330599723210),(797,36876296268389995665547306),(799,133605428265141),(800,711654513434509447),(801,846779546229465235),(802,1117024664621293736),(805,12617965749),(810,133056611442779),(813,6789199049178161004692),(835,98967322083358),(850,70730646526257541935513647),(861,3800308532600855977998),(869,1117025764334076084),(881,1117015867252736089),(900,126457662546031),(901,596758131887771846590951170242),(902,16108011631),(903,33247747651866065744683025),(904,1058459725644046478),(905,8264979067335235330075),(906,102816753819818),(907,113810125013137),(908,1035930175721955355),(909,4722915984153504366654),(910,15839617219),(911,1117027414004408500),(912,100067639099446),(913,121506236194840),(914,33249260347934903160397866),(915,102815008792718),(916,1080949679992873053),(917,10671513742),(918,113810125037703),(919,15704998011),(920,1067439980554870814),(921,1058448728715903115),(922,4243188036150669549590),(923,33249407921889691860066318),(924,7637848342013284106256),(925,8965991420966902775942),(926,4464621029226829250616),(927,8412728729037172129949),(928,36574175471427834958241839),(929,132506923630800),(930,1085497268139466959),(931,132506923581642),(932,102265051635847),(933,123709018415257),(934,132506252411087),(935,118208171548814),(936,118208171557017),(937,91819892392071),(938,963850593868234838),(939,16174743721),(940,132506252411081),(941,14362591327),(942,9003105606939358675090),(943,80273610948698),(944,1008886590141939808),(945,837749804301860922),(946,8412728729037776216258),(947,1026944424595808450),(948,7932816107608877383704),(949,1121528814205870288),(950,1026944423991722137),(951,1013422079767216174),(952,1026944424931295426),(953,117658012606555),(954,118209916428351),(955,1067476264438988847),(956,16376365243),(957,833200019615301654),(958,8412728724089973891266),(960,8264857502583775559738),(961,15369683039),(962,8412710712439907877058),(963,1876188),(964,65289816507438526236926088),(965,819735405792378934),(966,824246153252077704),(967,9150593984536427307062),(968,113810125045899),(969,113812004135051),(970,1013409981984784438),(971,14315123807345938333762),(972,12550873241),(973,1876156),(974,4169401061505165950993),(975,1080977170870689822),(976,102815008759955),(977,12550815898),(978,1532088),(979,842260551895662682),(980,74962293209726508034818248),(981,8302030243598126940214),(982,1085491220087185486),(983,136355549806721),(984,1117015865105063990),(985,123157383282784),(986,1035945575462789254),(987,68917073707744516361486534),(988,131956831969391),(989,129757473317052),(990,995414277253963912),(991,1013410532143865992),(992,15235186856),(993,954867036932235413),(994,5030641769895663112414069523923122),(995,3579091738697908314141),(996,1117019166458519654),(997,4058499894839288782862),(998,74962293209726508034556072),(1000,132505715417264),(1001,16108044399),(1002,1058470171071824010),(1003,128657893744736),(1004,1080987070167130256),(1005,12617982121),(1006,1103485275215413400),(1007,85765866643483),(1009,16711549097),(1010,103366375415984),(1011,9039931536143424225474),(1012,1035927975893524519),(1013,16710811702),(1014,74962293182703809416765640),(1015,968387732895285383),(1016,8412728726839155589314),(1017,102815008735379),(1018,6936471201761817083918),(1020,14429339750),(1021,7651246166),(1022,133053121708095),(1023,102816753819802),(1024,33249407921889691792883726),(1025,36573806500493921026777110),(1026,3800308533151081553942),(1027,136353267253343),(1028,927821796849270879),(1029,1507377),(1030,1085497267669557417),(1031,8892357587952331268290),(1032,1532080),(1033,56524071171448703609356424),(1034,8053899350),(1035,8053997654),(1036,11476918411),(1037,7651115062),(1038,936862532081139847),(1039,4464503913093844484121),(1040,8892357580805304344770),(1041,33249260347934903093248014),(1042,409860003831472150),(1043,113810125013127),(1044,8412710712440109154446),(1045,932351786970505366),(1046,129207784136843),(1047,129207784038539),(1048,132506923581610),(1050,265742617940377622),(1053,1116976276981891161),(1054,4722911475605067718681),(1055,3357699264821437128733),(1057,252231819058208793),(1058,4722875449008146145360),(1059,4243030392569445408790),(1060,120958897004723),(1061,15839494325),(1062,761188061149233288),(1063,134156593750204),(1064,4501442453732627988506),(1065,1085497268072218825),(1066,8412728725739174199490),(1067,4243233079294842822703),(1068,118210050646163),(1069,833200019615399958),(1070,83570467921944),(1071,16174743697),(1072,98967322034200),(1073,132506923630768),(1074,1085491219147604166),(1075,113812541005919),(1076,963850593868234847),(1077,15369617503),(1078,1482928),(1079,16107610256),(1080,1116996073896181912),(1081,3468253615829677219862),(1082,87421510361227),(1083,113261912252470),(1084,113259898986520),(1085,15101264077),(1086,1117016417008984216),(1087,14362984543),(1088,15101296841),(1089,15839469781),(1090,12550750362),(1091,9187505493131415535773),(1093,8412728724089973784721),(1094,118208171581587),(1095,128654941421674),(1096,1013422628717961364),(1097,125356406628520),(1098,36875705900513246224801823),(1099,131949650640955),(1100,3210012709596625584153),(1101,123709823754385),(1102,132506923532475),(1103,123709823770769),(1104,132506990739625),(1105,13825204270),(1106,15704875163),(1107,5756068777307792465944),(1108,114363102093451),(1110,11812544665),(1111,936862535235395729),(1112,56826413405905891104096402),(1113,66498742214450520209424524),(1114,28412671625748202878320657),(1116,11342651537),(1117,616566683747399422821327765698),(1118,12617949337),(1119,8486479672687237652682),(1120,12349415569),(1121,1507485),(1122,123708816728209),(1123,1026944424595751106),(1124,1026924630164873355),(1125,12147990681),(1126,15637807273),(1127,12550865053),(1128,136904499994759),(1129,544997684231815238),(1130,15704875151),(1131,55919313100224310939861132),(1132,114363102478471),(1133,4722861930511809863727),(1134,1532057),(1135,101717107785758),(1136,12080971822),(1137,12349513885),(1138,103366643761299),(1139,10603716638),(1140,16174776489),(1141,62871669684262096637902986),(1142,16174940329),(1143,8929309628392195866825),(1144,1085496717980852429),(1145,126454441304094),(1146,66498447057536491931697290),(1147,1089975025887764626),(1148,132506252443855),(1149,499761),(1150,3468402267055859392541),(1151,73146948904731627220058258),(1152,36876185524866912287842330),(1153,8929151935873978343439),(1154,133606502310101),(1155,3357586662186302021646),(1156,3468402267056396263453),(1157,4722884457306241327166),(1158,1058460275534053515),(1159,8117508747569197695121),(1160,15101239504),(1161,102816283861146),(1162,12617998489),(1163,134702792351920),(1164,1085495067505434827),(1165,4464548966684519170080),(1166,1049399193229869094),(1167,1117025764334338265),(1168,87421241925767),(1169,15772459214),(1170,4722884457306241089595),(1171,1908905),(1172,8707890138418337300668),(1173,5829819707764255350814),(1174,113810125045905),(1175,1099010266179010764),(1176,1058460275534569670),(1177,1080965627676860560),(1178,8892389114799325806786),(1179,132506923532469),(1180,1117025764334338260),(1181,12550865072),(1182,12617965721),(1183,66498742345067553988214924),(1184,132506990485703),(1185,1062978719844114637),(1186,1026942224498704541),(1187,132506990485680),(1188,111611101692043),(1189,1441949),(1190,128655343706227),(1191,117659958689855),(1192,1103485275349622938),(1193,16174776465),(1194,16174522513),(1195,67707778714526292569571424),(1196,73146911988722182323912850),(1197,8929066404872709161106),(1198,873796744135131270),(1199,8892357587952868163778),(1200,8892357587952868188354),(1201,132506923573449),(1202,7600770183740147687454),(1203,4501275802401184669725),(1204,12282364073),(1205,8929070911221921120426),(1206,8634085135073625366571),(1207,1013428675763576985),(1208,72846451646456524242059458),(1209,118208171458695),(1210,100065759191064),(1211,7379494858986439647366),(1212,131954013249680),(1213,3357699267022003896351),(1214,1008927826257715356),(1215,1058470170803519626),(1216,132506990731433),(1218,6862837375892594237487),(1219,4243246591743059877926),(1220,963853886832238615),(1221,87421443252359),(1222,963870386017198219),(1223,103366643671179),(1224,68917073748281311054282909),(1225,8412728726288862822557),(1226,716156462922023002),(1227,133051511169054),(1228,8412728721340187795601),(1230,1080981022584717456),(1231,579424855459306250513600315586),(1232,8929233021562488823895),(1233,129758144512186),(1234,132503702012073),(1235,132506923581626),(1236,8892344068353730928655),(1237,136901614092318),(1238,127004197142558),(1239,16711647385),(1240,136904902647914),(1241,1085467577835462710),(1242,819754100107386934),(1243,68917073743778261719703746),(1244,68917073707745065244696744),(1245,4722915980854365216815),(1246,4746653354682745509547569660157966),(1247,4722803382617142657056),(1248,16175112368),(1249,100615985537171),(1250,515045623493308057539496787994),(1251,14497218655),(1252,100615985512601),(1253,4501550550019692281918),(1254,12617965614),(1255,113261778632782),(1256,549472143847800858),(1257,128658296397871),(1258,47153494062834282639663137),(1259,47151575232112009846972430),(1260,481917598943272974),(1261,4243237584543737667631),(1262,684626314707345437),(1263,8117486230120816607376),(1264,711654509138894875),(1265,113260301639771),(1266,6862891406993494630427),(1267,7896044219949998620695),(1268,963870386016215063),(1269,1008885483583037465),(1270,68915413302585409808678928),(1271,544988887400448025),(1272,126455918166118),(1273,1085495067438088337),(1274,1094476967924981783),(1275,549472143847866394),(1276,87421510344839),(1277,355810761995763743),(1279,10603716655),(1280,72846451646456523369603266),(1281,128656685785135),(1282,8302030247994227081244),(1284,9150688561780017922200),(1285,409860555399315482),(1286,64683398121143515860746326),(1287,106665178554525),(1289,87421711687819),(1290,1085497267669303441),(1291,576527829895462971),(1292,1085496716705767594),(1293,123709555335313),(1294,68917073725759463754014865),(1295,8412728726287990104209),(1296,8412728714190879137937),(1297,963872037163704406),(1299,963874235381686358),(1302,68917073730263064254103705),(1303,1085496718316142761),(1305,72846340947968886174138544),(1307,576521231751929915),(1308,576523981604765755),(1309,9187564041576979857602),(1310,8412728728487013326993),(1312,120958897037493),(1314,3984978655114472939567),(1318,4501523500931586908202),(1319,132506722099345),(1320,16711647413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac2181c6ef0605 0x28ba3bfc4a50932 0x1dfc4e786ad03d6 0x1f3e2528a030946) (w 0x1f862f2811d0da5 0x9c6449861704e1 0x195a3fbc11f13ed 0x150a419c6b701c2)) (q (w 0x1b521edc41907b6 0x147632a86d10a3a 0x1b12099c133046d 0x190211bc6b71216) (w 0x444f645438006 0x49c3264641800e 0x6be0d787008cab 0x112a41bc3a509b9))) (q (q (w 0x149c36441eb83d6 0x20e601f810e8897 0x21061c483910221 0x222600780130ae5) (w 0x3400380110af1 0x22de49286049157 0x3400380110aed 0x260e29385f8924b)) (q (w 0x20fa477c4e511dd 0x6f430b483f82ee 0x266e0bb85d2837b 0x253433e85250dfd) (w 0x1bf404a8700929b 0xede1db89d093db 0x7a44fec2810f81 0x180429285f0940f)))) (q (q (q (w 0x5dc0be85869423 0x28a6140860c944b 0x1842495c92b0c05 0x1982515c88f1376) (w 0x1bf2518c64d0a4a 0x22f251ac67b0396 0x6640f74a3f8502 0x28942c085889487)) (q (w 0x26164c2867a8b03 0xdb600b836d0c61 0x19c2523c5210c09 0x241e2e985f1120e) (w 0x17724c1c9830be1 0x1e742cc4a4982ea 0x149c33e4a4b8da6 0x148436a4a538a3e))) (q (q (w 0x16ca52aca530ce2 0x171a52bc5bb0a4e 0x193252cc5bb0a3e 0xf6a52dc6570a4e) (w 0xf6e06e854d075a 0x16a21a2c0110689 0x172a52ec17b02ee 0x297652e85ab0302)) (q (w 0x249252fc4891301 0x148c48049258dd6 0xd1636683449203 0x7ec530c6170485) (w 0x6142cb4a638f36 0x16743204a658b72 0x16a40c2858694cf 0x60445549dd93ba))))) (q (q (q (q (w 0x7b44924a6990c2 0x1f8e0f387e294d7 0x29b60be81850b55 0x29b42c4817b0b09) (w 0x29be11f875694db 0x29c62db81810bad 0x29ce2e281810bc9 0x177a53ac12f04dd)) (q (w 0x29a653488610302 0x5340a9839101a9 0x29de13f830282a7 0x10324ddc9bb111d) (w 0x27fc2a64a7980d6 0x29f613f834494f7 0x22433688250d4d 0x209433c4a7f93fe))) (q (q (w 0x134c4d34a818da2 0x1a92542c4ff1507 0x20bc2ab46a5929a 0x127c5428a80950f) (w 0x295406e817b0a9a 0x13fc3864a8193fe 0x2954540854d1513 0x185a540c9ff09f6)) (q (w 0x1e6c0fd826b0c96 0x192e54081fb84f2 0x13fc38683db1495 0x2a0449d81e703d2) (w 0x27fc1d6864b047e 0x13d436343db82f6 0xfea325c3b10a02 0x269249dc5330506)))) (q (q (q (w 0x24e20fdc1fb047e 0x11bc24287a90576 0x72c21583e50672 0x19bc3608419083a) (w 0x7ec4d384a3129a 0x206c2e686bd0d7e 0x88c28084fb09fe 0x192c04a83db02f6)) (q (w 0x149c35341fb87b6 0x225c33d446f8cda 0x1afe14088488c97 0x140411b420d841a) (w 0x27fc27d84ff0e1a 0x22da0fdc1fb07b6 0x27fc25185f109f6 0x1e940fd84ff0bfe))) (q (q (w 0x19020fdc1fb11be 0x5f4512859d1196 0x8fc11e8860846f 0x20942ed42418482) (w 0x1c3453d43db90e6 0x13ec27f8a8514aa 0x13ec4ff84ff0d4a 0x1a962ef88aa8c83)) (q (w 0x7ec12087a50c81 0x90650b861083f7 0x19062e283ad0d85 0x17623c8c12d0f21) (w 0x73a1d6c5a9075a 0x1dc4a448199032 0x212648185a49037 0x1da2049c0230125)))))) (q (q (q (q (q (w 0x88c2be476981d6 0x225e0f38a6a8afb 0xc9a130c11504c1 0xff43e343278816) (w 0x1dde3bb863c8817 0x312385c2c10e15 0x2dc321402b8056 0x14661598518818b)) (q (w 0x1f32321c24b12dd 0x4544eb47c79382 0x1aee14686ba8f9b 0x2802455c4a503b9) (w 0x4544de48b78886 0x6260c481f291bf 0xf9a044c40f0111 0xa3411541f387fa))) (q (q (w 0xff624f880087cf 0xdb2108c2bb0421 0xad4385436d8a96 0x146615e85188a97) (w 0x2402385c115108d 0x274c46f4801880e 0x6964e081a4908f 0x1302044c2910111)) (q (w 0xa6a46fc3170622 0xfac2c3490183de 0x1064394879d0b32 0x25264498a609207) (w 0x1e6c14c823f047a 0x12b4308496f84f2 0xd1430c83030d4a 0x26965428902895b)))) (q (q (q (w 0x253448181e70959 0xa0414e88c312de 0x2c409d49038532 0x5ac0b7811300aa) (w 0x240c1d286e301d2 0x7ec461896f0822 0x1b8c07480909207 0x832048c29d074a)) (q (w 0x5ac11880b10286 0x6ec4ee878d01d2 0xa7446181e7036a 0x9040dac2990502) (w 0x7ec14c82811206 0x8363e9896f129a 0x8c63e9894d0481 0x9062c881850b65))) (q (q (w 0x83411f823d0461 0x79c4d2420d92de 0x148425642319186 0x83411886110606) (w 0x24414e88c312de 0xa64140841103f6 0x83624c8a388123 0x8c649286110606)) (q (w 0xa641408091036a 0x8c2048c96f03f6 0x25bc048823f047a 0xa040f48a2a8123) (w 0x28aa0dac299053a 0x25340da823f047a 0x2464b78091150a 0x6d61408a430fc9))))) (q (q (q (q (w 0x25a2048c4f50121 0x8f420241fb83ce 0x12b60f1894a880b 0x24628084fb0121) (w 0x16623f2c9650bfd 0x29ea481c5910a4e 0x7943e5496594aa 0x24441eb47cb80d6)) (q (w 0x14543374969884e 0x26f602a8086934b 0x5ba4ebc1151215 0x16ea500c0f30056) (w 0x28962fc859902f2 0x16aa515c1790b0d 0x5cc2f248a7914e 0x9d41814a4b8c06))) (q (q (w 0x29ae1bc842694c3 0x268a53dc27f0529 0x5cc5154a818b9a 0xf1c4af4a2b914e) (w 0x19ca546c4231517 0x24437086df041a 0x12444cf891e841b 0x1094195872a8923)) (q (w 0x120c543852f032e 0x66c3b384911502 0x206450085cd09fe 0x75a248c29904f2) (w 0x19b20ebc4570682 0x19dc28a81d70922 0x19fc2c8866b0cf6 0x21f427f81fb0cde)))) (q (q (q (w 0x5aa0ebc29904f2 0x75a28ac16f137a 0x83427f870d1472 0x15320ebc29904f2) (w 0x454386899f94aa 0xa6413c84ff0cfa 0x13fc386896503ae 0x25920ebc29904f2)) (q (w 0x6ec38681d70f7e 0x9e4106829d09fe 0xa6413c82310532 0x275c1a241d7880a) (w 0x14d2106c3030c22 0x832118c4230e3e 0x10140eb823f14c6 0x259413c820c92cb))) (q (q (w 0x10140eb823f1512 0x298c484861083af 0xfd41a286a506ee 0x2443d9823107ca) (w 0x8362028a6f0606 0x2a14308894d1375 0x29bc30c820d04f2 0x75e27a840503ae)) (q (w 0x836213822112d1 0x832110c341064d 0x13ec0eb420d90fa 0x19bc1d5867283af) (w 0x1bdc25086b08cdf 0xeac26e47098e12 0x18c413a88e0929b 0x1b6c25086a891c3))))))) (q (q (q (q (q (q (w 0x166c52485fa92cb 0x13a408b45818b02 0x23844e644e9884e 0x292c2e248e194de) (w 0x26f60b985dc9377 0x27362e381730bcd 0x1ab24ebc23d11c5 0x1dc429b4a01893a)) (q (w 0x19dc29386ce9493 0x172c0bf858894c7 0x75a2c4ca2b114e 0x75e4b786310a02) (w 0x229e33d84950ced 0x1b7a4b7ca470be1 0x28ae38286c30756 0x1b72337c66f0cfd))) (q (q (w 0x17e2523c6730a4a 0x2002540c9e10fbe 0xa0c1184a85823e 0x17ac29b423187ea) (w 0xfd414184250536 0x2a460f38294951f 0x63a2abc0790aad 0x806137826d0402)) (q (w 0x2a4e359851f0d4d 0x1d7a03cc0791219 0x3254ac7630a4e 0x149c36b4a97807e) (w 0x126c2c14a998cfe 0x1fb41624a9b8ae6 0xb0418787a88fdb 0xc3e184832f0572)))) (q (q (q (w 0x2a7615f834d0fd9 0x1aba500ca010de9 0x2806500849b0942 0x1a9a03cc35b00f1) (w 0x103e4f185f9081e 0x1d6c43f80ef104d 0x102436640ef8006 0x101c35649e38bfa)) (q (w 0x140407744078d9e 0x15bc204875e81df 0xcb43b884208813 0x1d7e280875a8843) (w 0xcbe15482ab065d 0x102600780130811 0x21f430c823f0921 0x1a1435b8773080a))) (q (q (w 0x13ec27a832d004e 0x21fa248c5010ebe 0x1fb2248c4910a02 0xeec3afc3b30772) (w 0x24d4187477386ae 0x1d341df8035153a 0xcb41ab80ef09ea 0x9c34287830922)) (q (w 0x3be212832c806b 0xc3e21f84410971 0xd5c18787730841 0x140401a4421865a) (w 0x243201ac50110fe 0xc4c48f44918102 0x243621183bb0fe2 0x1fc201ac4ff0069))))) (q (q (q (q (w 0x102254ec2ab0602 0x1fc43b344098012 0x1024550c34b153f 0xcb4077875b13c6) (w 0xee40634aa3881e 0xcc62be8330954b 0x278c55187710659 0x9cc12d457d8812)) (q (w 0x2aa61dc8426954f 0x1d943ad832d0afa 0x278c2078aa3065a 0x20f439144098812) (w 0x2762207c3a5077a 0x4c404457d80de 0x2482391c009001e 0x1c8c3b8475b81ea))) (q (q (w 0xcb4077876590d6 0x202630d816a81df 0xcb241ec8670811 0x219e077883d0aca) (w 0x115c213840f0849 0x16421086e50dd6 0x219c16086f30cba 0x20f401a832d0a7a)) (q (w 0x2a7431b405981de 0x1b92207c32d01de 0x249427e82390e7a 0x1bcc32e830f0b7e) (w 0xef4207819d0336 0xd419689c7074a 0x2043aa405980b2 0x182c204833311b2)))) (q (q (q (w 0xcb44b484250f42 0x1e0c4e380ef0812 0x16401380350002 0x164554887e80b3) (w 0x2aa419640ef865a 0x9e417f440f80b2 0x8342488869026a 0x1d2c20780010422)) (q (w 0xacc2048035065a 0x3bc0138059057a 0x3be03280a080b3 0x1a1430584f105bd) (w 0xeec013887f0f06 0xcb421384250796 0x1d94196405980b2 0x102440483a28423))) (q (q (w 0x103e02c832d083e 0x3ac451880310f1 0x844172840f01b2 0x201c27c84fd080e) (w 0xd443b887f0812 0x84643f84f300b2 0x16419684f91219 0x844391886b10fe)) (q (w 0x101e211832c8423 0x15da207c2730fed 0x1d02210c135026e 0x1a7c444878b0856) (w 0x4c35186350d2e 0x2a7a248c009001e 0xd5c1a586eb0d36 0x124231ac32d00b2)))))) (q (q (q (q (q (w 0x1d043b74491806a 0x1b94377842b0de6 0x124454f865d0dd2 0x14f427c84fd0c6a) (w 0x8441a8834b006a 0x1d9a215c059065a 0x1df43b8892f0716 0x9c21587830d0a)) (q (w 0x8441a883570696 0x13cc215c059065a 0x1cac07e816e8923 0x91c12686188a7b) (w 0x1a143b888ba8c6b 0xd4421584910f06 0x9c108834b06ae 0xb12215c059065a))) (q (q (w 0x114a248c6eb0d36 0x20c0b8402f805e 0x3d4413417181ea 0x1bce24480fe8c6f) (w 0x5b407882670275 0x11f419583051056 0x110c220853308f6 0xfd441e8767087a)) (q (w 0xcb402c8409083e 0x162204c42b0422 0x102410887871542 0x1026108883d065a) (w 0x1a1435e8771080d 0xcb4108805906a2 0x1de2203c0270812 0x1df43b884070716)))) (q (q (q (w 0x102434286bd0002 0x8441a88035004e 0x1534013c059065a 0x12bc24b86fc806b) (w 0x8460e588aa80b3 0x2252196c02707b5 0x27ac2fd43db804e 0x2942203ca6d0b7a)) (q (w 0x9c47e440984fe 0x106601384188857 0x1b722a6c027142d 0x12ea391c6a91002) (w 0x164357473d919a 0xd942134059895e 0x1d065098582895f 0x12618883190091))) (q (q (w 0x4420aec02702b9 0x28da18cc0cb01ca 0x12244a3474b804e 0x1dbe15c897c8ecb) (w 0x1ac21edc52707b5 0x1bf23c1c6b50a9e 0x1b4a400c7010a9e 0x1ad2401c6d70a9e)) (q (w 0x15fa403c6a90aa2 0x7a4404c7b30aa2 0x181c2a786029057 0x6bc2a886dc907b) (w 0x9c12986310396 0x1b5c2a886c890cf 0x1bec2a786f690d3 0x153c1a085a690d7))))) (q (q (q (q (w 0x21de1dc87708683 0x57a43cc953080d 0x714455415f804e 0x106e013841a90ff) (w 0x272a286c0270a19 0x21bc4384889804e 0x9e44588242912b 0xd561aa86009147)) (q (w 0x582455c1e90c2d 0x9c1cb4161804e 0x1076013841c872f 0xf820b1c02702c5) (w 0x9c20a43e1804e 0xe6e013839a882b 0xe621cec0270739 0x9c1924399804e))) (q (q (w 0x1e76013879c864b 0x242a439c02710e5 0x9c51c48b1804e 0x21601380849177) (w 0x2422466c02711b5 0x9c48d48d9804e 0x1f3601387cc91b7 0x22d2318c0270c61)) (q (w 0x9c04848b5804e 0x1c6e013871a8123 0x267a21ac0270869 0x9c47048fd804e) (w 0x24260138a7e91c3 0x1c0a013c02703ad 0x1d320ebc553012a 0x182c3a643cb8796)))) (q (q (q (w 0x144448c490b8dde 0x100a486c3570ae2 0xf2c16f890d1216 0x1a7c37784f309e2) (w 0x6e418143cb86ae 0x15c418b876a9217 0x1a7c3778427084a 0x1dae2048302862f)) (q (w 0xc9c40b490d88c2 0x57a40bc4f10df2 0x141440b411b8236 0xc5c19c83cb0d66) (w 0x24660378084902f 0xc5c1b485a5102e 0xc5e1e586b30a7e 0xcc64f483310bdd))) (q (q (w 0x20d21e5c0df0731 0x37c1cd48178352 0xb1e163839a9237 0xe621cdc1a907cd) (w 0xcc40b043e786e6 0xc5e27783169243 0xe724a3c11f13a1 0x189433b439d8fca)) (q (w 0x18962e085e10bfe 0x109c29684b70a35 0x25f6164891a8fcb 0x20960ae882513c9) (w 0x267e042806b02c1 0x772138c61f04e1 0x1ac230fc53f0a76 0x47436a49c7916a)))))))) (q (q (q (q (q (q (q (w 0x3d407885749397 0xc924f1c03702de 0x1dc2ba49e585fa 0x126401a49e980f6) (w 0x285e252803493d7 0x13c437c4a378d66 0x1c1c1e481e30d76 0x283c52a4a399112)) (q (w 0x3a41b686651472 0x192435985c7094a 0x16940338081030a 0x28e634f8a13006e) (w 0x29b607380e30ae9 0xa0c4688a4110e1 0x29fe37783e51186 0x1be416c833913dd))) (q (q (w 0x100435985530e36 0x1c1c3f1876a85b3 0x171c4a9870305b2 0x4bc33e811514aa) (w 0x213418142d982da 0xb643b5c27f028a 0x5b4079802514fe 0x6142d289e90aea)) (q (w 0xb6651c8a6d0b8e 0xa0c0a6808d0535 0xb6405780b502da 0x29b42e381850b4a) (w 0x235c42f42d99472 0x154c4f547e383da 0x4543f187030c92 0x4dc0288a530cfa)))) (q (q (q (w 0x29b403b816d0daa 0x6040c185c70b4a 0xc0a16cc2d90bce 0x914181484d83ce) (w 0x230c2f348d78496 0x5ec0bb85c711ae 0xa5216cc2d90c0a 0xc0c0f389ef8506)) (q (w 0x29da51cc8d701a2 0x28e4087814d007e 0x2a441814a3991ae 0x235c068814914a7) (w 0x25c53d83028293 0x28e40a4810f007e 0x5dc2d285e711ae 0xb640b5860502fa))) (q (q (w 0xfc4658302812f 0x294a01fc8d7021e 0x235c01f814101a2 0x52641c8302807f) (w 0x5dc2d2803f0bcd 0xfe04b82d902fa 0x230c12788890e0d 0x45432486b3094a)) (q (w 0x15d433e8a550106 0x5bc02a812b025e 0x217c20087029073 0x19f452a811511ae) (w 0x1fc4f486b3026a 0x20e42f381830b4a 0x25c01f860502de 0x27a40b7403f85b2))))) (q (q (q (q (w 0x179c04bc16b0256 0x6140c086050b4a 0xb6401f85c702f6 0xb66426829c807f) (w 0xa4c0a6483991c6 0x2bc4a5808d811a 0xa4e41c816513d2 0x192424c854f0069)) (q (w 0x1dac38389530e06 0x295401288d1022a 0x1cac39385750cfa 0x25c41c829302da) (w 0x25e37786051426 0xbd420f81470141 0x1d40b141478e7e 0x1acc32482938522))) (q (q (w 0x51c01f86e1113e 0xfc3708a1f0232 0x15d20a3c6ef0d3e 0x6dc06086270066) (w 0x26413f83030412 0xe0c0a7815100c2 0x1094445890f071a 0x19943f886c5074a)) (q (w 0x15c4383854f004e 0x1bbc34f88c5143e 0x51c1fa803f0dc2 0x55c2a7802701f6) (w 0x25c3f886c501ba 0x287c2b887070b8e 0x1a7c01f86e1118a 0xbd44b440338dde)))) (q (q (q (w 0x1c0c0f68369014e 0x287c2b887f10066 0x1a7c01f86e1118a 0x69421240338dde) (w 0x2660f6836900c3 0x1092060c11902c5 0xfc37080fb87ea 0xe34060814e828f)) (q (w 0x51c445808f07a2 0x1b1406e803300ce 0x153c01384c90b8e 0x1c1c3f880990e06) (w 0x1a7c4628a1f0ae2 0x25c01f86e10dde 0x126404240339186 0x1fe204bc549011f))) (q (q (w 0x153c01386650d76 0x278c1dd80670e0e 0x5e4302803f0dc2 0x169432481e50b8e) (w 0x182447e40998066 0x1c1c1eb854f071a 0xf442e381790c0a 0x51c17686ef0d3e)) (q (w 0x26401985a5012e 0x206424086fe8183 0x22cc097867d13b2 0xc2c18983151092) (w 0x1b842b883c50406 0x171c0bc8605007e 0x1bbc34f814707a2 0xcc2d2864903ca)))))) (q (q (q (q (q (w 0x454304867c829f 0x53c1eb80c1071a 0x51c1e882ed0132 0x5e4302869f0dde) (w 0x2662e380330b4a 0x21f41c6828313bd 0x1a7c377896112be 0x1b8404c8703121a)) (q (w 0x692019c033007e 0xfd4019409983d2 0x108a019c03f0dc2 0x1b8401980c187ea) (w 0x1ff401a4033807e 0x53e24b8147804e 0x14d40dbc27914a9 0x222c1f684230716))) (q (q (w 0xfc370869f0dde 0x171c2f3817f0b4a 0x27a405042038066 0xbfc4c7813500ca) (w 0xfc417a8a5504f2 0x80c21384250ee2 0x1b8434f86ef029e 0x16944e68605007e)) (q (w 0x171c01985e702fe 0x894383414f8d66 0x1b8434f86ef0a9e 0x26640a74203807e) (w 0x1b8434f86ef0406 0x16944e68605007e 0x171c01985e702fe 0x80e29784c0829f)))) (q (q (q (w 0x21b421380990605 0x1c0c0f68369046a 0x179c0bf85a5029e 0x1b8434f85c70066) (w 0x1bbc2b24033807e 0xfc37085190d3e 0x39c27440998066 0x28dc324414f8226)) (q (w 0x190c46b814e85db 0xe442f381750c0a 0x16941e384230e7e 0x146404c8369101e) (w 0xfc370869f0dde 0x125c01a40998066 0xf1609b8732871b 0x1db413c8a5505d9))) (q (q (w 0x1a7c37787070a9e 0x235c14c80990e06 0x3a43fe803f0dc2 0x2740a740998066) (w 0x109c32187bd0296 0x38c04c83cf0846 0xcc46b8299053a 0x1ef204cc03f0dc2)) (q (w 0x108c21386430126 0x43c01189768127 0x43a074c303043e 0x3a40cc81bb0f86) (w 0x5ac04983cd078e 0xa7414c809902de 0xcc01f86e111ae 0xce46b8032807f))))) (q (q (q (q (w 0x16940f382810605 0xfc30285e702ea 0xa0c019829d0532 0x26a019c0330532) (w 0xb7201fc3f5050a 0x2a92049c3a309fa 0xecc34f86ef0776 0x26e28e80348133)) (q (w 0x1b12074c3a70d89 0x154c381414f89fa 0x1bbc1d289350832 0x1f42d2421f8d3e) (w 0x106c19c8349066a 0xb4401986e10aa6 0x1b2c01088e280fb 0x1f438184890062))) (q (q (w 0xfd41f281310aea 0x9f434f86ef128a 0x25443654285839a 0xc624480310a66) (w 0x58406d81110b8d 0x7f405983030086 0x27fc34f826d018a 0x192413e803302ae)) (q (w 0xb3407487968087 0x1c403983350aaa 0x19942d2804300ce 0xce41a483430156) (w 0x106420d818f0402 0x1c0c2a9807d043e 0x1a7437682850062 0xfdc1fc83e50c52)))) (q (q (q (w 0x251417083f50dc2 0x73413e869f0dde 0x1c1a018c0330c92 0x2922021c55103ae) (w 0x1fb2038c4890eca 0xafc1ae854b08be 0x68c4b840738572 0x2ae10c853480fb)) (q (w 0xc1a074c2490c0d 0x14c18d41a3861a 0x4e2029c3330146 0x25aa051c8e51152) (w 0x7dc33d41398e2a 0x8061bb83ca83af 0x87e3b883bf0eb1 0x1f12124c1f70fed))) (q (q (w 0xd1a142c4d70b9a 0x222c21242d187e2 0xb8625788c685bb 0xbb617e806f0649) (w 0x231a183c2fd0645 0x1c7434b43238eb2 0x8cc2878084864b 0xd1e035815e8687)) (q (w 0xcb619688250ce1 0xe9e244871d1251 0xc2e23d830b01fd 0x16e2274c35b0979) (w 0x2822a5c17f117a 0xc6c17a875500f6 0x263c1e88771026a 0x14cc170853504f6))))))) (q (q (q (q (q (q (w 0xa6410e82130d7a 0x159634283dd04ea 0x1594393812f0119 0x9d414c821b10da) (w 0x1a1401f408d87ba 0x17dc0b985d90d7a 0x9142dc886d011a 0xfe1ee82750532)) (q (w 0x17642fb812f0ffd 0xfc35c818102f6 0x9d414c82450b72 0x79c408403f87ba) (w 0xfe1ee803f0c32 0x5f42fb843b1419 0x29942cb81830bb2 0x9ba046c03f0d72))) (q (q (w 0x272400083dd84ee 0x2343aa805500ae 0x17640be85f70aba 0x1ae453285970306) (w 0x50449e4057807e 0x4bc01180010f1a 0x15c073816b02de 0x29940be85d90bee)) (q (w 0xfc2cb86b90306 0x9dc27388ce80af 0x1b0c2a780270002 0x1b1c212895f062a) (w 0xf3c1e38379140a 0x4fc02b86bd0d0a 0x2343218618811b 0x288a09fc0571196)))) (q (q (q (w 0xf7a0a0c299117a 0x50413a86190496 0x5bc01187bf0002 0x17640ba85f701ce) (w 0x15c01f8597027e 0x4bc4fc872681cf 0x275c1b08298827f 0x5e42fb813f0002)) (q (w 0x39c2dc817f0bb2 0xaa0a0c03f0b2e 0x5bc0a08a27047e 0x17dc09f800101ee) (w 0x16e40bf81790bb2 0xfc2cb800301ce 0x5fc14185d88057 0xfc2cb87bf0b72))) (q (q (w 0x8fc14e81bb00ae 0x16e4046864281cf 0x17dc0ba81790bb2 0x15c01f859701ce) (w 0xd9c14c401f803e 0x29d42fb401f803e 0x185c0bf81790bb2 0x1af412782470b72)) (q (w 0x7c000803f0b2e 0x15e14d82990372 0xac3d0860f0ea9 0x4cc137408d8002) (w 0x2342fb81750bb2 0x165c35e88710c2e 0x7c000802b007e 0x15c14d82990372))))) (q (q (q (q (w 0x5ac06780fc80af 0x17640bc81330bee 0x15c122854b0b72 0xac01f85970532) (w 0x413c801f0002 0x1cfc546401f803e 0x117c25f402b8a32 0x15e1a4841a807f)) (q (w 0x1ada046c0bd0359 0x1e9400040bd9162 0x28f412e877081cf 0x1ffc3ed861681ef) (w 0x1af408c88850267 0x253c00f815d04f2 0x407387990662 0x1e64073413f82ae))) (q (q (w 0x11dc3ae41418002 0x1ffc3bc8a29026a 0x84c0108715043a 0x413c84a710e2) (w 0x6b405e86c4835b 0x12644a786c70a9e 0x4fc2fb814101ce 0x2f607386350c72)) (q (w 0x39e22982cb0669 0x229209fc49f0069 0x1c543ff81418912 0xb2e14c81ad8042) (w 0x2f4361800104f2 0x2c02d88fe86c3 0x12240f481d1052e 0xd84365861912d6)))) (q (q (q (w 0x1b0c000809504f2 0x9e44744361817a 0x2f436180010c32 0x9ec0a0851286cf) (w 0xd9c0ff84e50486 0x41b080bd0d86 0x9b4452826a8003 0x2361c2808c817b)) (q (w 0x26ca0a0c4a30e49 0x1c43b887ab11de 0x122419285330a6e 0x1c6331865d08da) (w 0x1eac25e84591365 0x199c2a786630a6e 0xb2c326427b8f62 0x18bc2c7806f13b2))) (q (q (w 0xa6c0f189b303da 0x1dc4166820c86c3 0x194c19783090eda 0x1ec432e87ab06c2) (w 0x153c331848f0cc2 0x23e43d8420d8cce 0x199c106854f0cc6 0x1bc39b864c859b)) (q (w 0x1afc31780bd0b1e 0x19840f189b303da 0x83416686530536 0x153c331853f0a76) (w 0x14da106c27b0cce 0x12240388325043e 0x198c32e820d08da 0x1c63d886670a9e)))))) (q (q (q (q (q (w 0x187427184d30de5 0x20341ae87ab058a 0x59c3b28a2f064a 0x198c32e846d0912) (w 0x26cc39e8720841b 0x153c33180710502 0x35c318421f8cce 0x1214330864d05fa)) (q (w 0x83413c86530cae 0x1ec414089b30e42 0x199c10f854f0cc6 0x35c317427b80e2) (w 0x1fc401f82df05f2 0x100c1ab832f0fa2 0x1214247852f04f6 0x1c841068661043e))) (q (q (w 0x9e4140864d1366 0x1ec42a7866300e2 0x1932038c6670cba 0xa72106c115002e) (w 0x6e430b421f885e 0xb3614d829904f7 0x182a16fc4a10069 0xccc19a836185ce)) (q (w 0x14e41f086d286cf 0xd9c358832107ca 0x5b421284270232 0xc8603383390dd6) (w 0x109a1f0c0750c8d 0xccc19a842506c2 0x19c37583e10d62 0xc8619c83210c06)))) (q (q (q (w 0xd86375869b10ed 0x55c29f8a4b0819 0xf8619c80fb0642 0x3842d18897043d) (w 0x28fc0af816302ea 0x17941f085c50fc2 0xce4190853f01f6 0x10941b0842682bf)) (q (w 0x22fc4be86b0843f 0x13d433184f10dee 0x171410f83a50d86 0x1a6c2b8830d079e) (w 0xd8621284270dd6 0x1bf21f0c4dd0e05 0x20642e6847d13b2 0x9e429781e30cf6))) (q (q (w 0x249411f8299053a 0x10362128647080a 0x25f437b84f707c1 0x21b40f788af0d62) (w 0x1bda1f0c0df0332 0x18b438184f7100a 0x21c413c867b023e 0x8e406f864707c2)) (q (w 0xb9c2e2840d0cc6 0x1c141f8877106f2 0xe942f286d306c2 0x109421380fb07ca) (w 0x87c361815f0c06 0x14fc19c86eb0d36 0x27420afc6df0642 0x114423f421f84e6))))) (q (q (q (q (w 0x1b4c093867a8643 0xf140e6895886c3 0xebe1d7891a87c3 0xa64437827b0271) (w 0x90a13dc2790536 0x135421c851308ee 0x1062206c4f709a2 0x3840a744398756)) (q (w 0x10ee4b18770829f 0x239a228c6ef0d3e 0x13c032447f851e 0x139e0f4830289ab) (w 0xa640dc821d0605 0x4cc461454b8536 0x4ce097827d04de 0x5b4050813700c9))) (q (q (w 0x1814257872705ea 0xae403380751092 0x181409a89e88acb 0x37c0b080650142) (w 0x19940e681ef0ffe 0x9c09c81b91216 0xbd4362829b0532 0xcc2a285390132)) (q (w 0x159428e845107e2 0x1bbc34f87711526 0x2662138a5504f2 0x144a228c4511139) (w 0x144e52a82790a96 0x4e42c6847701cd 0x1c1c013850b0132 0xfd43b883a505ce)))) (q (q (q (w 0x109c26582330966 0x296414d8299084a 0x1a7c377853901ee 0x1474228870304f2) (w 0x24cc13d409994aa 0x9e4377829b0532 0x71405188848967 0x9e42a0854503ba)) (q (w 0x26425940a394aa 0x144c52a851d08a2 0x12ce4bc829a8133 0x1de22b2c3ed1116) (w 0x2642b2858d8a96 0x147452a827908a2 0x266324869f0dde 0x1be2228c27d14e9))) (q (q (w 0x9e42c6414f829e 0x29522cbca550b1b 0x17de0f185b99022 0x26437085390835) (w 0xe9a20dc59707ca 0xa62304c1670eca 0x186652a82790272 0x14e430c80910c91)) (q (w 0x169230cc0990dc2 0x185c38181e700ae 0x165c1f286ef09ce 0x1b8429c86190b72) (w 0xc44cb40578132 0xccc033807f0146 0x106c19c833d1526 0x129c0f7851308f2))))))))) (q (q (q (q (q (q (q (q (w 0x17dc2cb80990dc2 0x147430c80850b72 0x15c0cc854514aa 0xc416587028063) (w 0xcc52a827900ae 0xa6410982cc8063 0x9e4116813880af 0x1e9452a409994aa)) (q (w 0x84c16680988147 0xc428f86cd0146 0x1fd2116ca5504f2 0x19c2a280850a82) (w 0x29541218279038a 0xbd43c2422d845a 0x31a165c10f0226 0x183a20dc3c7079a))) (q (q (w 0x147c4ca4513839a 0x6dc289822d0062 0x9a2cbca550a3a 0x20a429a45b98a72) (w 0x5bc11787dd0ece 0x14cc23c8336845f 0x5bc3ee80c505ee 0x8bc36480910272)) (q (w 0x1a2428e85391526 0x6dc1168545010a 0x295436680a30b2e 0xdaa048c0310a3e) (w 0x14d405085650ede 0x290c012848d0636 0x1e9c0d68021043a 0x5bc0b6829b059a)))) (q (q (q (w 0x6dc289822d0d12 0x1b3409980a30a3a 0xc7452a80310a3e 0x26405140918122) (w 0x20ec20c40918122 0xd12051c53902f6 0xb320dbc23f047a 0x147c52a82790d9a)) (q (w 0xc6c050422f8062 0xfd413d842705ea 0x28c36485650ee2 0x874123853507ca) (w 0x6dc11781ad0042 0x1a24366879914b2 0x265c11680310a3e 0x29540e682790122))) (q (q (w 0x295413c82990a3a 0x295413c82990132 0x2461e881a48063 0xc9204cc29102c1) (w 0x2a6c24d80a38912 0xd20d2c5730f72 0x1c3401a41b78062 0x1b6c0bd85c0845b)) (q (w 0x1374364422f8bfe 0xc6e32086de847b 0xa1e26d82870dbd 0x19ca1b5c5cf0c79) (w 0x136e0d788670aa2 0xb12289c095100d 0xd941ac86ab0d02 0x151619786808a3f))))) (q (q (q (q (w 0x1944329877d110d 0x55c23f81628b2f 0x14fc013836c8b9f 0x195c0f986648bef) (w 0xf8e1bb83e28c1f 0xcda30cc5f70069 0x183230ec2a90556 0x29e42ec44e189c2)) (q (w 0x161e2e585870b52 0x15fe492854f0afd 0x18a60fd8627880a 0xc2231ac02709ea) (w 0x14bc17385cd1346 0x1df421283f10ee2 0xf8a173c2990ece 0x2a1c401897f023e))) (q (q (w 0x13fc2e6892f0e0e 0x1b1c33f853909f6 0xafc1d9838b0712 0xa6414185e905ce) (w 0x1ebc351823f0ece 0x267a184c54f0336 0x1404361817901ba 0x1ebc34d876d0b8a)) (q (w 0x3cc2bb438b8336 0x120c195816f0e56 0x24441c4892f150e 0x21f438f881905ce) (w 0x17341c5883d0ece 0x66428084fb09fe 0x1a6c3b685a3047e 0x1e0c0cd87af0612)))) (q (q (q (w 0x18d401385f709ea 0x3cc313802681e7 0x46c2c340f389ea 0x169a08dc16113ce) (w 0x2022173c59b0aa2 0xc2604a8a6f080a 0xe2e079832b804e 0x1d9c21283bf0ee1)) (q (w 0x15141dfc357061e 0x3cc1c583e386ae 0x29bc20289ce8717 0x9a079c38b01e6) (w 0x8fc2bf438b8f5e 0xa640138629036a 0x3ce27a80f304f2 0xefa0dac357061d))) (q (q (w 0xc2411fc9cf033e 0x3cc0138a6f080a 0xc261d5870081e7 0xa522a2c4410c2d) (w 0x2f22c3c1e70496 0xd7c28f45cd84f2 0x506146814086bf 0xff20d2c0090349)) (q (w 0x154401343fd822a 0x185e13b89148a3f 0x1ea2048c9c10121 0x1e6c4944627861e) (w 0x77614881dc8c6b 0x572148c1571211 0x66c03e428f851e 0x84608a821080fb)))))) (q (q (q (q (q (w 0x106a039c2c100e5 0x153c0ca441b879e 0x24e0758092832b 0x165a1f0c00b07c1) (w 0x4541a145978cba 0xd6403f83328687 0x69600781a48667 0x1ca1acc54f0e35)) (q (w 0x9140034073856a 0x13bc28e46398496 0x191e46a816c8c7b 0x1a1634a85250cd1) (w 0xa1614282af09ad 0x9b43bc840d04bd 0x148c34b425f84f2 0x1ac0ee426d8d12))) (q (q (w 0x103646582cc83bb 0x1302195c32b0715 0xd040af438b88ca 0x169c2a785a282bf) (w 0x1196140863e8683 0x18a2260c8e10681 0x1d403684c111c2 0x14409d44c181e6)) (q (w 0x1a1c141816d0e56 0x254c052886d04f2 0x18a40fd836903da 0x101453341fb8656) (w 0x7ec07988e100de 0x135e53780670982 0x7ec26b89190681 0x19c079853f0982)))) (q (q (q (w 0x47c50541fb804e 0xa6c0f182108983 0x223c0e584c104e6 0x2522260c611134e) (w 0x130426bc2790f36 0x10141a287c10d4a 0x3cc4708a6f03f6 0x3cc2568210880b)) (q (w 0x84620288e103f6 0x10144eb87c1134d 0x13c0a944ad94de 0x12b4108888e82a7) (w 0x29bc20289d70c22 0x29bc20289d709ae 0x17a42a785e48423 0x19ec2a7867e880b))) (q (q (w 0x140419386c6895b 0x18a40af84ff10d6 0x3cc0fd832b0822 0x9c2a780270422) (w 0x140419386c28983 0x7ec27f886b0982 0xcac208862902be 0x13d4108802701e6)) (q (w 0x3ce0378220804f 0x7ee2b983270c29 0x84652e89bd0b79 0xc2c25e81bd0971) (w 0x19b201cc0390916 0x6f62fa86a7024e 0x1bca044c0db0111 0x1d435840398072))))) (q (q (q (q (w 0x139422d42218c06 0x116e27c80308657 0x130636685230dd1 0x120a280c8cb0b01) (w 0x107223dc47b0a8a 0x127c2a64523830a 0x18fe0d480848c53 0xed2022c0450f11)) (q (w 0x21dac38907a2 0x13bc018469d804e 0x2a5235cca990d6f 0x1af600680070022) (w 0x1f9a35fc02710e1 0x1b161fa80c11102 0x231442a87f11439 0xddc46c85f08d8f))) (q (q (w 0x17f42f987708ddb 0x1c7e24a86e48e37 0x122449183250875 0xf8a192ca0108da) (w 0x1c3419283e3863a 0x1c961228294864b 0x92c1bc80450ee1 0xfb41fa81990336)) (q (w 0x12dc233404587e2 0x27842e9446785de 0x17543b8411d823a 0x1dc225bc3f50bbe) (w 0x19c2393c6750cd6 0x178a08ec7df023a 0x29a395c5a102ea 0x162408d44d589aa)))) (q (q (q (w 0x1cce0f4803e8237 0x1cde013828310e1 0x1f6244890500f9 0x109a32ac6550cad) (w 0x5a231c4630c8a 0x8740554645804e 0xabc15584828157 0x121e12384868907)) (q (w 0xe7e3f8839f1261 0x10920c5c3f70315 0x128c22643f78e7e 0x250c379444d8352) (w 0xddc1ed46f38912 0x1d561d3874287b7 0x236a291c33f0a45 0xe0c08847598756))) (q (q (w 0x37606e88368707 0xe0a3aec0291039 0x112c3394383870e 0xc1402f8480870f) (w 0x112e2a889ec80bf 0x1d962128a2d0845 0x3d43b481850029 0x73c50c476981e2)) (q (w 0x1dae01387fc839f 0x9c10580b70fe5 0x1e2610982988f0b 0x51a3c2c78504ea) (w 0x1e24105478d8062 0x1aec0a7479791ee 0x9c332876b02c2 0x171a0a7c1e500d6))))))) (q (q (q (q (q (q (w 0xa7411988d71086 0x19940a7870309ce 0x19242d28033004e 0x7f43c2860503e2) (w 0x52646b8148829f 0x36c3b5885b05b1 0x52401386650b8e 0x2dc0fe80b3029e)) (q (w 0x1e5c3c2860503e2 0x128c3fd4149804e 0xa644608a60829f 0xcc1a342d991ae) (w 0x19243b582d90b4a 0x9dc206826885b3 0x9a44e585e684d3 0x52416c81190dde))) (q (q (w 0x4bc46b881284d3 0x15d4536816f0046 0x1e840a487a3026e 0x1e32134c2690c0a) (w 0xb6632487030932 0x9e41a3ca510599 0xb642a787070486 0xb6638181490dde)) (q (w 0x532273c3e50b19 0x268420c45758436 0xc40a386e1029e 0x51e273864904d2) (w 0xb640a7c69f077d 0x9a4019814684d3 0x19243b58031146e 0x51e49a83228067)))) (q (q (q (w 0xc5c13c82d1017a 0xb6401980430dc2 0xce34f86ef0292 0x526021814f0dc1) (w 0x10ac24283e5123d 0x1bbc2f3832301ae 0x35e36a82fd0d3e 0xa0c1fa854b0a69)) (q (w 0x1acc18b80d6829f 0x10c370814f0292 0x27f43dd40d78cfa 0x134c227898112e2) (w 0x35c37f8489134e 0x1b84324869f0dde 0xc0a06bc0330086 0x52614c824d048e))) (q (q (w 0x1bbc246852f034d 0x13c426989a30d3e 0x179a0a7c1490066 0xc41398283128e) (w 0x1b540a786ff0396 0x153c38386490cfa 0x1b8401980d70e06 0x153c38381490086)) (q (w 0x18d2021c0d70e06 0x12e44c0835313fa 0x1be44d38489089e 0x126425186ff0e06) (w 0xcc324869f093e 0x10c018876b006a 0x10c3248a170d66 0x1d32019c76b0062))))) (q (q (q (q (w 0xb440a3404380c2 0x54c0b6406189e2 0x16fc2da839e81af 0x126c30c41478b6e) (w 0x1dcc2e2854f0b86 0x17242da85bf0b6e 0x13f422d85c10776 0x53e27c80328293)) (q (w 0x16dc3be81470291 0x51e1d985bf0b6a 0x13e42da85bf018d 0x31e1dd83b30772) (w 0xd408a86450b65 0x17142a78147093a 0x13e428e83bb0b92 0xff2063c0c70b86))) (q (q (w 0x13f43af41478352 0xecc063880f0776 0xc8a063c5bf0b6a 0x52606385b50b7e) (w 0x31c2da85bf05c1 0x16bc0f2819482a7 0x5242e284fd0b82 0x54c2c284270672)) (q (w 0x31e27980c70b92 0x16b20a4c4f70065 0x54e509875b111a 0x17120cac4ef0065) (w 0x15442a985c9012a 0x16bc2a88628834f 0x13cc41685c90b86 0x4dc2d985bd0476)))) (q (q (q (w 0x4dc52b807702da 0x1d6c2d6807702da 0x254c42e85c484d3 0xb661ea803285a3) (w 0x1fc2d78a170b6d 0x21640788a5702de 0x9c4ba8a5d04d2 0x16ea134c5bd034e)) (q (w 0x1b4329430389ba 0x154c32c406d8b1e 0x69c2de439f8cc6 0x9c166896a834f) (w 0x1e2413c879b09de 0xd1c13542cd84f2 0x9ae13c879b059a 0xb3636985530d91))) (q (q (w 0x9e41a3c0271129 0x21c21fec26b0767 0x9c1fe8299035a 0x12e613583fd84f2) (w 0x874109825f0a05 0x9e4013829910e2 0x7fc12f44e784d6 0x37c331425f89ca)) (q (w 0x13dc307454b8b8a 0x9c27380010b16 0xefc1d9458584d6 0x194c2c286590ca2) (w 0x195a1d9c26b004e 0x286c1e9858b9162 0x13dc03880330766 0x139c13585850cb2)))))) (q (q (q (q (q (w 0xece01386530bee 0x364198871707f9 0x9c13586530766 0xcc2a7858a8767) (w 0x21c44a9825f0cc6 0x9ac3338279002e 0x9c31783b3094a 0x22c42fc43b38972)) (q (w 0xbdc01743fd8e62 0xadc0c7807b02de 0x4d43b783fb08d6 0xd1c0dc879b0266) (w 0x11dc2468779035a 0x1ffc02d829b03a2 0x21c40108715043a 0xbe13c8299004e))) (q (q (w 0xa3c168817b0eed 0xbc19883fd006a 0xecc27387af0062 0x97c0198017010a) (w 0x1ffc08c81ad068e 0x9ac01388710042 0xb6a00bc2790532 0x1dc422984af059e)) (q (w 0x228c2a18013031a 0xd1c10984e70f36 0x1ffc02d81d108ee 0x1de41fa80210e2a) (w 0xa6c0dc8463043a 0xa640138871035a 0xbe00b826b04f2 0xaa43b882d3031d)))) (q (q (q (w 0x141c3a9818c80f7 0xbc09a807b08a6 0x1de423b801708c6 0x1ffc010805b03a2) (w 0x1c540dc81ad043a 0x139c14c829b10e2 0x9e43cd802704d6 0xbe13c8915002f)) (q (w 0x25451a855312d9 0x112a03dc63109b6 0x1f9414c418d8aa6 0x1b741e7824f053a) (w 0x1b741e78423031a 0x37c00041ad831a 0x1bd40d484f3106a 0x7dc0d684f10b86))) (q (q (w 0x1b740138661062e 0x25820d6c6fd031a 0x212fc32310ee 0xc8c1d2825f0402) (w 0x63436e86e90d2e 0xa3e36880270cc2 0x37c27b88050de9 0xa3c019825f0002)) (q (w 0x9c330853f0472 0x63436e86e90d2e 0xc8c3b88a8a851f 0x6bc14785c30a32) (w 0x1ba434b8679035a 0x6b637e818d0dba 0x1ba434b825f005d 0x6b437e818d0dba))))) (q (q (q (q (w 0x1bc2788846835b 0xa0444781e70b42 0x9c405829d0532 0x200437484170d5e) (w 0x63436e8697094e 0x200413586791362 0x174a0d6c1ad094e 0x17c41fa890702e6)) (q (w 0xda41768590835f 0x19b429d84250672 0xa3e3358671077e 0x5b44c68029010d) (w 0x3f2169c02702d6 0xb4c3a48515016a 0x7b410140fd804e 0x1bc0d7420392a6))) (q (q (w 0x16cc101859101fa 0x1dc420f837905e6 0x19b414783f107ea 0x12b41df825f0646) (w 0x72c33a866b0a7e 0xc1c00041af835a 0x19c427784f30066 0x2794338420387ca)) (q (w 0x80c0fa859100de 0x105c265866d0672 0x14ec3358675035e 0x6b60d681cb004e) (w 0x7fc0d7c1b909ad 0x90c14c829b0272 0x71401381ad04f2 0x146c23384268273)))) (q (q (q (w 0x6b614c829d0a5a 0x6ba0e5c1e90e79 0x9e414c829b0e2a 0x1ee0e2813900f6) (w 0x199a09cc0db018d 0x6be01386630a9e 0x1b720fac45510ad 0x14ec0ed418d831a)) (q (w 0x187a0edc1e30a7e 0x1e6c44941ff83c6 0x80e0f482990426 0xa3e278814113e1) (w 0x9c2708a510411 0x84c0dc857e85b7 0xb6e10182db0532 0x9c14c879910e1))) (q (q (w 0xbc306821709e6 0x1f22101c20305b6 0x80c14d41f583ea 0x85e0ba87cc8407) (w 0x443580e1102d 0x5ac41e81af095a 0x2ec27784f909ee 0x9e41038209016e)) (q (w 0x80c10a81f1004e 0xbb6277820885b7 0x156c008870f0b39 0x14ec0f181e903da) (w 0x96c2f842f78a7e 0x5ac13981f10a72 0x81c05d807b016e 0xc1e013820304f2)))))))) (q (q (q (q (q (q (q (w 0xe4c1e387f10235 0x14fc407877109c6 0x46e1b4836306ba 0x4198839b0c49) (w 0x9c27c8071115a 0x2540f8811b007e 0x224c18380b30026 0x2dc0b582f71382)) (q (w 0x2fc03d82830176 0x9c13c8209040e 0xfe101821505b6 0x224c01f89a911d9) (w 0x2ec0b582f71382 0xb6c13c8207016e 0x80c10a807b004e 0x19cc2a8867e807f))) (q (q (w 0x1ebc13c82ec80e3 0x1c2059c215004e 0x14e413c809504b6 0xfc059827303e2) (w 0xca01fc07b0406 0x14e452640b3949a 0x2ee0f18140816f 0x2021c3570085)) (q (w 0x219434040bf864e 0xc8c08dc2a90556 0x3f438785f483e3 0x2440f181ed0b2a) (w 0xefc0f88877005e 0x1ec29f853b14d6 0x1eb41fa83f10236 0x19b2048c7ad061e)))) (q (q (q (w 0xde450481bd076e 0x14e412f8323005e 0xd7404a87870236 0x3f20f8c42506c6) (w 0x97c191802f06f2 0xd741b481f1151e 0x46c03d83bf084a 0x14d2048c0910f0e)) (q (w 0x2024162828109d6 0x7c63c38095091e 0x80e04a884b1011 0x119425f843701cd) (w 0x7c4404845d059e 0x25401387330406 0x208c3e440e7865e 0x1ec29f853b01ce))) (q (q (w 0x144c01380950f62 0xa044a942038122 0x80c0338288840f 0x1ccc22a87c90352) (w 0x2543d8853b097e 0x7a40488513004e 0x82629d89868407 0x85634685510d45)) (q (w 0x82401984e30a61 0x117c25887c90186 0x96e013809508aa 0x437183730795) (w 0xcc27c8289850a 0x9e4295807113b6 0x2543d8818d007e 0x121404881a7004e))))) (q (q (q (q (w 0x138c4ed80328553 0xaa405e853500e2 0x1214456803f0f92 0xb142a8825b0976) (w 0xd343c38095042a 0x144c0c6820306a6 0x8f212dc1e90122 0xcc00086e301be)) (q (w 0x154412d84f709fa 0x22b40d380270f62 0x8f6048809503d2 0x111440a84dd0dad) (w 0xaa6553829684b7 0x205437180df04b5 0x111427b803309fa 0x69c04a80270f62))) (q (q (w 0xaa212dc1e9115a 0x7a429c81f70686 0x13e427182888553 0x9c3d882a90066) (w 0x1c2144c095034e 0x96c3e482890b9a 0xd341a982c5047a 0x1ec0f488ad0406)) (q (w 0x24410a8513007e 0x1f22101c787012a 0xcc1a989db01ce 0x212c232848503e2) (w 0x25410a818d1012 0x39e10180910a26 0x25414c82451011 0x69c371820083e3)))) (q (q (q (w 0x8f601380010f62 0x7c412dc2811011 0x39c03841f1812a 0xfc101825b017a) (w 0xa5a073c0950122 0x6a4287823303b6 0x96c03d84fd0f92 0x9c04a80910f62)) (q (w 0x76c11e886883b7 0x76e04881f1012a 0x202427283e70865 0x13e400086e301be) (w 0x9c3d8803f09ee 0x7c40d38095042a 0x2f403841f18122 0xfc0f8803303b6))) (q (q (w 0x76e04a809104b6 0x28ca0f8c4f9005d 0xa5c21981c1070a 0x254013852f0a52) (w 0x10ca0e0c1e90336 0x12f4410838f070a 0x9c27c84f70382 0x7a40cd8095042a)) (q (w 0x22844c081f48383 0x7d604a80270f62 0x4371820110d1 0x276c0d387c909fa) (w 0xa5c05e824b00e2 0x6340fa84850a5e 0x7a404a80270f62 0x39c0ed81c10066)))))) (q (q (q (q (q (w 0x24601f80910a26 0x39e29d853908e1 0x1ec07382fd10d1 0x12140c6c18d0122) (w 0x6320d3c0950396 0x14e431d418d812a 0x7b417341c18a76 0x7fa0edc06f0536)) (q (w 0x69c12d81db00f6 0x20220fac0950122 0x25412d8533122e 0x69c0c6848503ea) (w 0x1c3c0b68686831b 0x1c00680870276 0x78c0f68a670022 0xfd427c802f0536))) (q (q (w 0x14fc29d85370ace 0x15f430841a78f36 0xe720fac88f14ce 0x1624198809909ee) (w 0x23453582d3009a 0x414282ad06e6 0x139423283f509f2 0x7b42f581f103ea)) (q (w 0x25401f802703c6 0x6340d3848f0f36 0xa6c03d8091063a 0x90c542866a811b) (w 0x1a5c34485d503a2 0x266048803f001e 0x1ec29f853b0825 0x97a0d3c091063a)))) (q (q (q (w 0x109407e83e50132 0xc740d380fb117a 0xfc05e81f50bd6 0xa6c0f6844103c6) (w 0xdea05ec091031a 0x2543dd853308b2 0x23604680bd031a 0x257c4b083c701f9)) (q (w 0x259c34382350846 0x67c18e85390f0e 0xd1205ec6a50c22 0x1a9405e83e5150a) (w 0xa0c140888f0c22 0x1ec046827304f2 0xe2a046c18d0122 0x14bc04c8771101e))) (q (q (w 0x66c0c683e507da 0x266141808d03d2 0x8d4456896101f9 0x19c205ec1e90336) (w 0x24403d86790382 0x180439587cc834f 0x166410b85da8383 0x70407382fd06aa)) (q (w 0x1092073c42506d2 0x2f40d380e71352 0x634048831d00f6 0x12141418279011a) (w 0x19aa05ec0990a62 0x2f434b8689148a 0x9e40488531090a 0x26a40fd40bd8132))))) (q (q (q (q (w 0x22b400082d30672 0x4ec27c84bd142a 0xadc00780131272 0x7a404a80270012) (w 0x66c4af40e79302 0xa0c05e852b01ce 0x26418e808d04f2 0xc8a0d3c091031a)) (q (w 0x14ac07381a71106 0x634048831d017a 0xa0c13c808d0336 0x23a404640918132) (w 0x154c339408d8122 0x154c2ee40918cf6 0x154c3d940998bca 0x51c4f840bd924a))) (q (q (w 0x39e3088721111e 0x27440a3c11f1005 0x63603d8539095a 0x105a0d3c31f0afd) (w 0x164c20b41c18be6 0x13602681c100d6 0x25e20e0ca4d0121 0x91c14741f5811a)) (q (w 0x78c0fa81e70532 0x12ca0fac29b00f6 0x1974328839f044a 0x7d6046802703ea) (w 0x79420b857d0ca5 0x198c32682250b1e 0x1974328839f0cc2 0x7d413c808d004e)))) (q (q (q (w 0xf3c1dd80fc83f7 0x93c28d41ff8846 0x13cc20f82ef01fa 0x9e40ff852d0ee2) (w 0x3f620b84cb0506 0x24ac2f8804d13b1 0x9e404680fd0c02 0x13c4372404d83ea)) (q (w 0x1bac2ce81e50282 0x3f60fd808d00f6 0x7ec139807b016d 0x7960fa84ef0066) (w 0x14ec2c8898503b9 0x7d413c808d00f6 0x2dc33541dd83ca 0x9cc03d81dd009a))) (q (q (w 0x13bc01981fb04f2 0xcc0e081f501fa 0x23403d853909de 0x7ec0fa827904e6) (w 0x24427780b2809b 0x9cc046807b0a72 0x2ce0fd81f504f2 0x6a40a084a90411)) (q (w 0x1a6c34b8693016f 0x1b9207ec08d00f6 0x89437486eb016e 0x7ec046807b01fa) (w 0x65427880b3009a 0x6740cd857e809b 0x10140f8818c8167 0x23402687af151e))))))) (q (q (q (w 0x9cc0ad8140816f 0x1ec27b886b016e 0xcc026808d035e 0x10140a38260816f) (w 0x12b40fb807b0a72 0x6bc05b803f0b9a 0x664118808d009a 0x130c046804d0f5e)) (q (w 0x69c306403f816e 0x2de140857e80f7 0x234026803f00f6 0x3c157897f007f) (w 0x1592026c26b0556 0x12342b884230a5e 0x134c26584170616 0xfc278804d09de))) (q (q (w 0x1844139824880f7 0x1e6c36684b709ae 0xaf40cd865d0f0e 0x13bc019807b033a) (w 0x1f5203dc0270a72 0x3fc1238545001a 0x11843a6887b035a 0xc5c26184f109a6)) (w 0x2342888474811b 0x8d9476 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,14362828952),(13,8892357580805304238225),(15,14362001441),(16,15839207605),(19,183),(21,8892357587951122882713),(23,1753275),(24,1982587),(25,1982578),(26,70376932360254),(27,87421711663243),(28,8892389114799929802932),(31,15704530991),(33,1085491219147538608),(34,1013431425213735065),(36,8597178146578054185105),(37,313095504809186275352175777794765800718471),(38,136902284943407),(41,586846450401634976841080094856),(43,125356943499435),(44,131957100494959),(46,16174530623),(47,1062978718636040331),(48,73148904475801514401341634),(54,7600878292668978028559),(56,1117015865373499450),(57,9150670557277851328681),(60,1085496716705276043),(61,1121528263711137839),(62,73451135930701871549268137),(66,507950),(68,2914833287466285522969),(69,100615985512595),(70,75264524660125465988055169),(71,7584211006),(72,1080987068354535482),(73,534855084482648927517646463110),(74,2040049),(75,925807),(76,1080987066341269532),(77,1089999761274945598),(81,132506923327594),(85,14765465781),(89,136355549847681),(91,1117024661668167809),(93,797193762584780842),(94,1080987067952201857),(95,7896026175310087708686),(96,15101264029),(97,8486511180284925698087),(98,103366643605651),(99,123709487775768),(103,815238954265763984),(107,465519862299957406928664150155),(110,8006404891980710797337),(115,579425458483194359349791547406),(116,132501755330590),(119,62871669594184056575180936),(121,4169428079254035619857),(123,1026944423118971025),(125,15101198493),(132,66498926681891257304948876),(138,516155),(141,132506252238926),(142,837756402578743323),(148,851243555451494426),(153,125356876226717),(156,8302003190655757836311),(159,576527829693874223),(160,463901001410535466),(161,121508115734677),(163,9150665995392966172699),(164,1892466),(165,121508719665298),(167,1761394),(169,7932816110357723619352),(174,279240771163602966),(175,74962255901851660701016143),(176,279240771163570190),(177,279240221072211982),(179,132506923434160),(184,968387730009702535),(196,2028404386284037923462673126735878),(197,133604958503069),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,2039922),(203,873791246241448070),(207,13087703208),(208,977328953398583327),(209,121509860958346),(210,126456924618863),(211,9150688574422656548993),(213,10847144907794660253702),(215,136355549028406),(218,132506520920271),(219,133049497796670),(222,927843788423544859),(229,16175169705),(231,8892389103253648261258),(232,15704875146),(233,128655344099466),(235,8855274888140710928435),(237,614091105531168490433368416271),(245,1085494517682217105),(249,4243188036150737166358),(252,11289920815357093109778),(256,4243161012903638130713),(258,1094478076094660755),(259,16174719121),(261,1089971177462849682),(262,12214329398),(264,8264852999535111446559),(266,136354475827329),(271,851247403742085146),(272,8855364983772758269967),(274,1121521666641903761),(275,102815008792726),(278,1080990362997047358),(279,8486511167094544711713),(282,132506252443793),(283,6198795138680744058911),(285,1859799),(287,1085491217335386190),(288,6862873421734660751393),(289,12550815914),(292,36876480659243698424832029),(298,75264524628598619060584605),(301,1117015865575145601),(302,123708548259985),(303,1085492869623111874),(304,549471593488007194),(305,576519582283063358),(308,67707778701016043375304728),(310,15705071739),(312,8412557569709195903132),(317,8929305120942868316304),(322,74962403921718345767469234),(323,1080987069696835665),(325,409860003831472142),(328,7600896253739697168406),(329,355810211166109718),(344,14794739153262386675778),(355,109407313256470),(357,564567458592812495182448738452),(358,131956428775514),(360,846760302561058840),(364,1089904099132366874),(366,8412728728488221622417),(367,576527829425578046),(368,1026944424595701905),(381,6493956555211755569288),(383,873801694353547418),(385,5608328160749201588246),(388,9150638961153368858711),(391,16175112400),(396,7969961800084342595720),(397,8855446079355061403737),(399,16443211957),(400,71335294376443485124878506),(401,1085492869623120066),(402,126458938499183),(403,463918595744325646),(404,62266542601589535667847226),(405,133605428207773),(406,6862891391048831197206),(407,13960339651),(408,963870386419859479),(409,1013423729169129617),(413,134155519623325),(416,1117024658647949328),(418,12080971866),(419,1117024661600927888),(423,8412670175645416308881),(428,549505682576826430),(431,1013426478417846350),(432,1080966172666748955),(435,8412710712440176369806),(437,1008892088638881825),(438,1491007),(440,594278926414552331282430550159),(442,6715263404610951700495),(444,8412728726838417309849),(446,133055135768722),(447,132503769120937),(449,959382729375531144),(451,123157785567328),(454,576527830096666686),(459,48384350765126),(460,48384350765078),(461,463901001544753174),(463,1080987068086100022),(467,8892389114798788903100),(468,131954013053072),(470,7895909108658951888924),(471,544983388365709337),(474,72846340947973834647601346),(479,132506252337346),(481,4243165518152532975645),(482,1058448728715944075),(484,16711549081),(488,1026942225639678146),(489,119309226336310),(490,517946946456313882),(493,4243165518152532975647),(494,102815746990234),(495,6789163014883785252999),(496,73148682898672905106964619),(497,16175079631),(507,8412728721890346549405),(511,436896998114123801),(512,549501283456376894),(513,1085491220020134095),(514,1117024659453255708),(515,1008893188151312417),(516,16711590045),(517,436899197137412125),(518,1026924080610386073),(519,6973418749048488607773),(522,576514084792107088),(524,576514084792107040),(525,73148683083344133221793945),(526,576514084523606048),(528,8855279415932480438384),(533,414381198463688733),(534,131957100691567),(535,12416393270),(536,1094504467595583690),(538,4501523518525920698394),(540,4722911471757045719072),(541,8892389114799862816962),(547,12482764855),(548,680106771759169623),(550,463924642386993199),(552,102815747006621),(557,1761403),(560,16712081577),(564,1117020816129196200),(567,113262180917326),(569,36876296263881447094837295),(573,1058470170803470504),(575,10603716663),(577,15772180650),(579,16711639221),(584,1080980472493310064),(597,68917073748281861346967709),(598,1117024661466521658),(599,123709555286161),(603,123709890822172),(608,15705350267),(610,1819521877275213875),(612,12214329375),(615,391843406298734606),(617,16242229475),(618,62871669684262096637894792),(619,12550832296),(622,517963990832963606),(623,544999333096251417),(628,1085497266461343889),(630,1026940026280878283),(640,8264956583426120613921),(644,4722911482202070376473),(646,8486430085806564032559),(649,1085490669324083278),(652,132506252288153),(654,16242262139),(655,12281913441),(657,4722803380417313579025),(670,7896026206101245640838),(675,126457662529583),(677,8855256894083166822423),(678,70376932360251),(682,14351864145614343323654),(683,8671005660219421368459),(684,14942159955973048975366),(685,1085466478122352670),(686,87421711753363),(689,3318037),(691,133606502006965),(692,87421510426771),(694,3186995),(695,711649014735487006),(697,1035908187906162790),(698,6936809037162194616460),(699,1080944184179867760),(700,702641815480746012),(701,1116946039942357079),(704,1008893188419747873),(705,1053922586415644778),(707,103365435662481),(708,711654513233231905),(715,75263934260707022521090102),(726,684627416971264024),(732,1499259),(743,247715023680618510),(763,63),(772,1085496718114914480),(773,1026942225639629000),(776,102266662355002),(777,391843406298734618),(778,927821796849270862),(779,12550643865),(780,8590934126),(781,133055739748507),(782,13893132430),(784,414381198463688735),(787,9150670557827942711496),(788,576527829693849647),(789,123708951339206),(790,4243165518152532975642),(792,1523758),(795,118211392823431),(796,125356741959815),(798,16712024187),(799,56629010030631),(800,8855401009271242760281),(801,123709555024025),(803,128654337368218),(805,131953878589552),(810,837769589873172507),(813,6789199049178161004692),(823,9150593984536695742522),(834,128655343706179),(835,98967322083358),(846,1753174),(850,98967322066972),(859,2039931),(860,12483256440),(861,463901001410535438),(862,1026922981702828155),(863,136352059785368),(866,9039931540541470687389),(867,8412728725738234290321),(869,1117025764334076084),(886,460561451427201758267407843357),(889,1085496717980967118),(900,131956832059503),(901,517946396499173398),(902,16108011631),(904,1058459725644046478),(905,8264979067335235330075),(907,113810125013137),(908,1035930175721955355),(909,1013431425616298014),(910,15839617219),(911,126459206049903),(912,100067639099446),(913,70730425516595134570651674),(914,103366241157273),(915,1013431425616527418),(916,1080949679992873053),(918,113810125037703),(919,15704998011),(922,4243188036150669549590),(923,136351522726040),(924,7637848342013284106256),(925,8965991420966902775942),(927,8412728729037172129949),(928,70728027219216661935603818),(929,132506923630800),(930,1085497268139466959),(931,132506923581642),(932,102265051635847),(933,70376126898235),(934,132506252411087),(935,118208171548814),(936,118208171557017),(938,8892389116999087227068),(939,16174743721),(940,544988887064903712),(941,118208171483271),(942,114363102060679),(944,1008886590141939808),(945,837749804301860922),(946,8412728728487886078105),(947,1026944424595808450),(948,64985629549024475609833505),(950,1026944423991722137),(952,1026944424931295426),(954,118209916428351),(955,130307161186400),(957,833200019615301654),(959,131955220668463),(960,8264857502583775559738),(961,1117024662808698958),(963,1876188),(965,819735405792378934),(967,9150593984536427307062),(968,113810125070475),(969,113812004135051),(970,1013409981984784438),(973,1876156),(974,508960090112655377),(975,1080977170870689822),(976,102815008759955),(977,12550815898),(979,842260551895662682),(981,8302030243598126940214),(983,136355549806721),(984,1117015865105063990),(985,123157383282784),(986,1035945575462789254),(987,68917073707744516361486534),(988,131956831969391),(989,129757473317052),(990,995414277253963912),(992,15235186856),(995,9150670557827942449320),(996,1117019166458519654),(997,4169459582458443063313),(999,927840489016516655),(1001,16108044399),(1002,1058470171071824010),(1003,128657893744736),(1004,1080987070167130256),(1008,1080949679992332315),(1009,8892019777293851410572),(1012,1035927975893524519),(1013,16710811702),(1015,968387732895285383),(1016,8412728726839155589314),(1023,102816753819802),(1025,136355549028442),(1028,1117015864971165825),(1031,8892357587952331268290),(1032,1532080),(1036,12483649695),(1037,111611101716619),(1039,4464503913093844484121),(1040,8892357580805304344770),(1043,113810125013127),(1045,9150670551227517247617),(1047,129207784038539),(1048,132506923581610),(1049,963870381855465495),(1050,265742617940377622),(1051,977344347165614102),(1055,3579078225698190778397),(1056,995412625906122888),(1057,252231819058208793),(1058,4722875449008146145360),(1063,134156593750204),(1064,4501442453732627988506),(1065,1085497268072218825),(1066,8412728725739174199490),(1068,118210050646163),(1071,16174743697),(1072,98967322034200),(1073,132506923630768),(1077,1117024664419311718),(1078,1482928),(1080,1116996073896181912),(1081,265729972281516054),(1082,87421510361227),(1083,8412728729038313152706),(1084,8892339553209232326689),(1085,15101264077),(1086,1117016417008984216),(1087,6309142291667310993422),(1088,15101296841),(1090,12550750362),(1092,549505682375450686),(1093,8412728724089973784721),(1094,118208171581587),(1095,128654941421674),(1096,1013422628717961364),(1097,125356406628520),(1100,3210012709596625584153),(1101,123709823754385),(1103,123709823770769),(1104,132506990739625),(1107,1080990366889271354),(1109,1085492866602901675),(1110,11812544665),(1112,576523981604741182),(1114,2914864804417272725521),(1115,74055598840513034964295874),(1116,11342651537),(1117,70376462598203),(1119,8486479672687237652682),(1121,1507485),(1124,1026924630164873355),(1125,12147990681),(1126,576521231550341167),(1129,544997684231815238),(1132,414381199000559645),(1134,1532057),(1135,1085495068377850032),(1141,62871669684262096637902986),(1144,1085496717980852429),(1145,126454441304094),(1146,66498447057536491931697290),(1149,499761),(1152,131954013175952),(1153,102264246067216),(1154,133606502310101),(1160,15101239504),(1161,102816283861146),(1166,1049399193229869094),(1168,529893348768790931806861123598),(1169,15772459214),(1170,131953476305008),(1171,1908905),(1174,113810125045905),(1176,1058460275534569670),(1178,8892389114799325806786),(1179,132506923532469),(1181,9003074080642455732428),(1183,66498742345067553988214924),(1184,132506990485703),(1186,1026942224498704541),(1190,4464630033127280664598),(1193,16174776465),(1194,16174522513),(1195,67707778714526292569571424),(1197,8929066404872709161106),(1198,873796744135131270),(1201,132506923573449),(1202,1035951073422860384),(1207,1089973375009251358),(1208,72846451646456524242059458),(1209,118208171458695),(1210,100065759191064),(1213,3357699267022003896351),(1215,1058470170803519626),(1216,132506990731433),(1217,102265185591326),(1218,8855274904080005603375),(1220,963853886832238615),(1221,87421443252359),(1222,963870386017198219),(1224,68917073748281311054282909),(1225,8412728726288862822557),(1229,6862891410292029530143),(1230,1080981022584717456),(1234,9150548933144977547322),(1235,132506923581626),(1237,136901614092318),(1238,127004197142558),(1239,16711647385),(1242,819754100107386934),(1243,68917073743778261719703746),(1244,68917073707745065244696744),(1245,8855148809893817745441),(1247,4722803382617142657056),(1249,100615985537171),(1250,515045623493308057539496787994),(1251,594273482669042598636180127761),(1255,113261778632782),(1256,549472143847800858),(1257,128658296397871),(1258,47153494062834282639663137),(1262,702645114417979425),(1263,8117486230120816607376),(1269,576527830096527407),(1271,12349472925),(1272,126455918166118),(1273,1085495067438088337),(1274,1094476967924981783),(1275,549472143847866394),(1277,355810761995763743),(1278,15235260584),(1280,128658297176175),(1281,128656685785135),(1283,132506386407601),(1284,9150688561780017922200),(1287,106665178554525),(1288,1053944577990287390),(1289,87421711687819),(1291,576527827814826031),(1293,123709555335313),(1295,8412728726287990104209),(1296,8412728714190879137937),(1298,711652313672663073),(1301,9150666047630171045977),(1304,1053944579600900150),(1311,1482905),(1312,120958897037493),(1313,131953543487632),(1315,1053965470590263392),(1319,132506722099345),(1323,102264782938136),(1325,102266796204086),(1326,711654513232846881),(1327,132506923622569),(1329,126456320450662),(1331,98967321968656),(1332,6641584557044945133601),(1333,8412728721890614984857),(1336,7600761203479598972961),(1337,8855139800492855271457),(1342,103915124400218),(1344,86871888060443),(1345,1090003616747274426),(1348,16107626607),(1351,15705317533),(1354,837749804301860987),(1355,8412526029666853675145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23418783571245 0x136026803f00f6 0x214a03dc54f0b89 0x1eec3b884d3101e) (w 0x269c24489370ace 0x31c2a7802f0b8a 0x67402685b50b92 0x10ea046c281007e)) (q (w 0x67424489370e3a 0x1dec14c40fd807e 0x215400080df0a7e 0x9c1f883ed1372) (w 0x6bc0468281033a 0x23643680fd009a 0x220429a87f11411 0x13404684231136))) (q (q (w 0x3f45218281033a 0x153c34d408d90da 0x13407e808d0d46 0x153c051869a811b) (w 0x11f2051c46d0d46 0x13f401740ff90fe 0xddc46c840482b7 0x440183e507ea)) (q (w 0x13dc27e85350066 0x12b405b8027034e 0x6bc0d4886b02b6 0x23602680fd011a) (w 0x13404680b710e1 0x135c4d340fd804e 0x3f40c6c03f0f82 0x1ec2e4408d811a)))) (q (q (q (w 0xa6c0f3834680f7 0x13401f808d14be 0x13dc0a382d881fb 0x9cc0d7815b095a) (w 0x13407e8283080a 0x3f601f808d14be 0x6241a0806903bd 0x1a8437881e303ce)) (q (w 0x8a41198239053a 0x6a40d8853f0a76 0x27440e381c9035e 0x21ac0d48539106a) (w 0x51c13981af01fa 0x9c4388279095a 0x2340cc8737080a 0x13e416c4069809a))) (q (q (w 0x51c03480df0002 0x21c41398279095a 0x1cdc20281af004e 0x1a6026808d0332) (w 0x182403e82791505 0x51e0cd81e900e6 0x3f40a3806900f5 0xfc02680a3011a)) (q (w 0x108c1de80be809b 0xd040378027008a 0x3dc3b6878302be 0xfc051804d0166) (w 0x2402034c86b0822 0x3dc034807b816e 0xfc051804d0166 0x2cc07b807a80d3))))) (q (q (q (q (w 0x1ee01f80a3009a 0x106c276848d0861 0x2204211899d058a 0x1a403d8045084a) (w 0x13405980f70eda 0x22b2034c03f0146 0x28fc0c6407b83d2 0x1a6026806900f6)) (q (w 0x14012814b0225 0x1ef404e82f1008e 0xf243218423084e 0x1a412783cf135e) (w 0x91c05e4025809a 0x38441a404d849a 0x103c14c406983ee 0x7dc29c88c30132))) (q (q (w 0x24402684ef0066 0x2541cf84f3005e 0x941668027004a 0x113c3a3404d812a) (w 0x8543aa82c5061a 0x1e6c29b884f071e 0x1ebc52f825b0912 0x236012804d007e)) (q (w 0x13340fb815b00e1 0x136401387b10a72 0x20242b38033109e 0xfc2448a5f04b6) (w 0x1c6012804d0f5e 0x76c038842901fd 0x23422e88b70a26 0x182442781e3071e)))) (q (q (q (w 0x297c12d879b0a6e 0xfc24482150a7e 0x1c6012804d0f5e 0x1ec43cd80bb0c11) (w 0x71403887c9004e 0x9402687af1062 0x9e44d3408d807e 0x1343d7803f011a)) (q (w 0x2474450408d804a 0xfc244853b13fa 0x1ec43e481a90f5e 0x10a40138025009a) (w 0x20aa048c071011a 0x134c04886090ace 0x1224038808d087a 0xfc012804d0f5e))) (q (q (w 0xfe09c8988804b 0xca026c33109b9 0x94042407189a2 0xd601a80258a7e) (w 0x9c32989b506e9 0x2460128618811b 0x1a1a04cc025142d 0x2c06a409d846e)) (q (w 0x24fc18a89df00c6 0x55418a89de8147 0x277a059c21b0432 0x941c640b781a6) (w 0x2f6012854c8177 0x22ea069c28d0069 0x9428640d5804a 0x3fe27d803281fb)))))) (q (q (q (q (q (w 0x82a09cc73b0065 0x130c1be41478986 0x57e012841c8297 0x142a0c4c0250831) (w 0x9420a418d804a 0x6b62618502834f 0x21120d7c4c309a5 0x241401941b1804a)) (q (w 0x71e01282628383 0x22c20e4c0250a11 0x944df41db804a 0x77e261861a83bb) (w 0xca0f2c0251199 0x130c36541f1840a 0x7ee4fa803283eb 0x25ba0ffc0250e95))) (q (q (w 0xa1401942038986 0x826261827a840b 0xf82105c02505bd 0x9421c42158986) (w 0xc62618030842f 0x26a10cc4c312b5 0x147204dc0250986 0x130c20d421b8986)) (q (w 0x1f603e80328463 0x18a211bc32b0065 0x130c0db423d804a 0x62c01941b7804a) (w 0x91e01289ea8317 0x4fa116c0250459 0x94291413f804a 0x1862618060804b)))) (q (q (q (w 0xb12019c5670065 0x11ec18084910e3e 0xd2126c42d0e12 0x15ec364425b8e12) (w 0x152424f808484c7 0x9ee2fb808484d7 0x1802142c42d0069 0xd2144c5e302ee)) (q (w 0x77c0a7428f8fa6 0xf4c0ed42978746 0xd9a154c20d0cae 0xfac0c4416582ca) (w 0xade19f815e855b 0xb36141842f0531 0x1dc42e881810cb1 0xb3e328865d128a))) (q (q (w 0x102424c88890ccd 0x296c4da86630c5e 0xa0c099829b12a6 0x6042f7858f0ba2) (w 0x83432e817b030a 0xb6652d803485a7 0x12bc1e98877005e 0xfd42e8817f0b1e)) (q (w 0x16c416782d30cb2 0xb3e10686510cba 0xa7414c82811369 0x52432f42d3885e) (w 0x11451f872085b7 0xb4c2c781830cb2 0xb3a16fc2cf0ca2 0xb3e16f85d1059a))))) (q (q (q (q (w 0x6c2166c2cd0ba1 0x12140a4865f08ae 0x199c19c82a90382 0x109417082dd0cc6) (w 0x60432c8235044a 0xb3c328865d0ba2 0x26d20d8c2d30b62 0xa0c461829b1482)) (q (w 0x14d20d8c1b1059e 0x1cda112c2830d8a 0x224428b821d021a 0x43614184230a6a) (w 0x196211ac42f0b61 0xb3c11a8185021a 0x43646181b10b1e 0x89432c81850469))) (q (q (w 0x194432e88c3021a 0x4360d8858f059e 0x18bc046832705b5 0x28fc000842f053a) (w 0x108c19c82a9077a 0x19643b28795084a 0x17440bf81830b62 0xb3c0d8858f021a)) (q (w 0xfda046c6510cba 0x62a086c6510cba 0x287c154888b0506 0x6c607d865d0ca2) (w 0x195c0ff802f0c99 0x8d64db8422844b 0x1cfc1f9835110a9 0x19741128235846a)))) (q (q (q (w 0x19744c842258ca2 0x108a167c3d30ca2 0x89611282cf07a6 0xaa415f814f07ad) (w 0xce43f880be857f 0x19744408425057e 0x197c11286530ca2 0x2fe154814907ea)) (q (w 0x194c05f806f0c5d 0x1be0d8858f044a 0xc54084812f05b1 0xde41e683f3021a) (w 0x197406083d300de 0x654037c20d0ca2 0x197c079862e817f 0x1fac27885970cc6))) (q (q (w 0xaa421183ef04aa 0x6c42c7806f017e 0x6da037c6510cba 0x197c1068663092a) (w 0x1d341058652817f 0x83432f80bf0062 0x8340db40bf8552 0x2fe27e80be8183)) (q (w 0xac05f83311169 0x83404686510cba 0x125c33181b10b1e 0x1bc2f780c10ca6) (w 0x194432e8992817f 0x1b205fc0bf0552 0x17bc046828b0362 0x195c112864d00de))))))) (q (q (q (q (q (q (w 0x14dc24683788213 0xa0c2118a8f10e2 0xc4c29b410d87ea 0x108c1bc827d01f6) (w 0xfd4084865d0ca2 0x1b40a7892081f7 0x8342f7808d044a 0x3ec05f81b100de)) (q (w 0x1be54a80bc80db 0x19c4339883f0be1 0x2fe11180010ba6 0x269a07dc26b0069) (w 0x426431884f140e 0xb2c122824b0021 0x2d43cd81b18026 0x101c03180cb029a))) (q (q (w 0x2c1fc828312aa 0x17f40bb85de841b 0x10405442238db2 0x2a60f6801b058a) (w 0x22e40a484890f8d 0x174c112c3db040a 0x39405c85d9005e 0x2c009800512ba)) (q (w 0x6c205cc09503da 0xe3c2ed80b9019a 0x4c1f280650152 0xc4425e40b98016) (w 0x2fa12ac1ed091e 0x39400f802f044a 0xe3c36481b112ba 0x2a40bb80cd070a)))) (q (q (q (w 0x141f282110172 0x19411181ed0026 0x254005858104aa 0x2e61068027011a) (w 0x26b445c846910c5 0x7c1d584dd040a 0x17e406c895d01ca 0x3341c2838f0362)) (q (w 0x17ec52e80a90576 0x95403280b901d2 0x160404a81ed0446 0x14009800b041a) (w 0x18e401d81168173 0x914125800c817f 0x45c1408a96819b 0x2fc2b780cd052a))) (q (q (w 0x135205fc3890722 0x6c16280a90082 0x17cc2fd8a5d017e 0x9540f682230172) (w 0x33414e401b8b02 0x1d840bb85788083 0x210401482fa817f 0x2fc004803b0152)) (q (w 0x6c108804100ca 0x160411181ed04aa 0x8f42c1401b8172 0x21439786390ec6) (w 0xa60f68609052a 0x1963b0817d0029 0x19431c837f000d 0xa4031814d01a2))))) (q (q (q (q (w 0xfe405c805d027a 0xa600d86170506 0xa0c01480cd0531 0xa0c43c40298036) (w 0xa6014805d8036 0x15ba031c8cb0ab5 0x18c02082950c72 0x2e4014828300ba)) (q (w 0xa0c3cd40298036 0x181a00dc01b0052 0xbc4c183591356 0x23423f8299029e) (w 0x26b42ff8283004e 0x91c2f640298c06 0x6c30180290062 0xa6013808d08fe))) (q (q (w 0x1062ed83db0ba5 0xe9402081730605 0x23401f8589095e 0xbc00f8211004e) (w 0x5cc2da404182ae 0xf9402084b70ee2 0x177a020c1570422 0x215202ec5bf02e6)) (q (w 0x31c0b985d51116 0xfb41f8805d0082 0x1060ab85890422 0x6c0bd82470dbd) (w 0x9c26480850062 0x1760ab804107ea 0x6c02e82470b89 0x9c26480850062)))) (q (q (q (w 0x6e0ab804107ea 0x23c0138975036d 0x10601389750b8a 0x87442780fb0b85) (w 0x25d40dc804110c2 0x9c14188c30536 0x6142d040418062 0x213c0db826b0fae)) (q (w 0x21c44a9821d088e 0xbc14180951186 0xfd40208027011a 0x1b4c18d84dc80bb) (w 0x2a6120867280c7 0x37c2a4808f00c5 0x24400f8027011a 0xfd4020803100ba))) (q (q (w 0x21412385768083 0xc4509875b12a6 0x230c3ba888d0506 0x1aec4d386f480bb) (w 0x19c0428347047a 0x1d82031c1e30062 0x23e4b9816f0ed2 0x8ec27984fd00c5)) (q (w 0x4cc054808f0506 0x2234141829b07ea 0x23402e88c30eea 0x1672031c041004e) (w 0x23e36c85bf030a 0xdc027857501ad 0x1740478063025a 0x1041fa888d1186)))))) (q (q (q (q (q (w 0xfd400d80290506 0xde07889568053 0x1063bf89711405 0x2844c6805102d1) (w 0x1040ed405d81de 0xbc1b6807f0c62 0xbcc17a87f100ba 0xa43b882e11116)) (q (w 0x18e1f883ed004e 0x7dc4fb82730a65 0x177c26b8611023e 0x6740cd84430882) (w 0xc4013808d0052 0xc41b68034811f 0xbc1e187268143 0x282054c3e5003e))) (q (q (w 0x13f419240a1804e 0xacc2ea80a90142 0x18e014808f00c6 0x18c403f8041036d) (w 0x1fc402e802f06da 0xb8444582f305ea 0x18c36686890ee2 0xfc41f680270052)) (q (w 0x176c0bf85ba8083 0xf0c2c8405d8b32 0x18e0bf801f005e 0x1644047c11506b1) (w 0x168c2cf85a70412 0x18c12f84fd09e6 0xf940bf859d0b26 0xa402e8031004e)))) (q (q (q (w 0x82404785d280c7 0x13cc2f285e10bd2 0xc4013825f09fa 0x18c01485d50bbe) (w 0x8e427885e8811f 0x45401a83250e16 0x7c01780df0ba6 0x9c0468063011e)) (q (w 0x18e01480410062 0xbc1bb88d90b65 0x18c06385a9003e 0xa41f2804100ba) (w 0x7c01786ec8083 0x16242e5836510aa 0x1c6c2f985fd0bf2 0x6c1f283f10082))) (q (q (w 0x29742fd40418052 0x29cc123836a80bb 0x2641b54063840e 0x174c38b811514e2) (w 0x23e0c0885901e2 0x79c04f81bf0539 0x174c08a806314d2 0x1dc0b6813700a2)) (q (w 0x6043ad808f0af2 0x7c1d6820080c7 0x60401885db00c6 0x10402e8027011a) (w 0x1b22031c01b0052 0x7c01786730786 0x18c047c5dd07ca 0x1f5204fc0290082))))) (q (q (q (q (w 0x206439184fd035e 0x1c5c0b588590232 0x1b243ad80370ec2 0x12043bb80348153) (w 0x4541b5823d0dba 0x5b402d87810173 0xc405480771036 0xf94031809f0eb6)) (q (w 0x6c014804100ba 0x25d416880348037 0xf0c2dd4063804e 0x9a400f802f0b66) (w 0x1041f2801b0b52 0x5fc2ee401b8052 0x6c4ee859b0b7a 0x1eca00dc0290082))) (q (q (w 0x196a014c24b048a 0xa7414087b30286 0x3ac0b580290532 0x1a92014c01b011e) (w 0xca2020ca670306 0x3c1e8816507aa 0x50c08780e313aa 0x69a047c3a50232)) (q (w 0x38c4ea8081050e 0xe94047816b02da 0xf7c0dd81e90f7a 0x9e414080410336) (w 0xf9414c829d04e6 0xa4013808d0036 0x60c2c8408f8b02 0x914020409f8ba6)))) (q (q (q (w 0xa4047824b0153 0x6da014c01b0b02 0x23e013808d051a 0x11205fc1e9047d) (w 0x129405f81ef0d36 0xa451f808f0932 0x1842014c6310036 0x9cc1a286a50492)) (q (w 0x28fc014829b115a 0x6c0188027011a 0x862014c01b11ba 0x23e09b83c50c8e) (w 0x1aac1b480bb0921 0x7c1de8a1b084e 0x1b3426b861107b6 0xf9402280f7033a))) (q (q (w 0x132401883f107da 0x11600d825d004e 0xda41af80bb0d35 0x1c9a05dc03107da) (w 0xef400f802f07b6 0x11434480bb084e 0x97438d80270992 0xa6014801b07ca)) (q (w 0x1162ed81770d91 0x198a05dc4970cf5 0x102c2f240bf892e 0xf408740d18cf6) (w 0x3a62498034807b 0x128412687450d55 0x10fc16182bd087a 0x66c4f8868f0882)))))))) (q (q (q (q (q (q (q (w 0x129404240ef833a 0x17dc0e386cc81f7 0x3a437541158dd2 0x1ba408a86ab036a) (w 0x19d2074c0310bee 0x11ec17c842b09ae 0x10f40ce80e9022b 0xf9415e84b70336)) (q (w 0x452074c6cd0f0e 0xf9415e84b7087a 0x6740cd86cd0f0e 0x4542608034822b) (w 0x17dc074814901de 0x1104221893a81d3 0xb04161878701d2 0x3be09383d481d3))) (q (q (w 0x24208ac77f0109 0xc142b941178b72 0x1d9209ec4a313a6 0x1fa43e5414381d2) (w 0x15ba0a6c5990da6 0x5ec2d9416580ca 0x5ec2dd41698be2 0x17dc142419b8bf2)) (q (w 0x69e1238602833b 0x3a413b840d04dd 0x13f4018819c836b 0x39c0668756838f) (w 0x20bc02a81b5038e 0x232c11d833700ce 0x17dc0428027029e 0x3e41d080e909fa)))) (q (q (q (w 0x39e01380030202 0x4f40e3c1b7029d 0x13f407385f7010a 0x39e01380030202) (w 0x80614c80e91191 0xdb4042877f038d 0x9c00180e70202 0x40607486c681cf)) (q (w 0x39c03d80cd0401 0x3a4013800301f2 0x3362fb813e8007 0xb12073c9810f81) (w 0x3a43b640f981d2 0x71e0748766827f 0x1fc2100c0e90f6d 0x3a41bc420581d2))) (q (q (w 0x460748010840f 0x1a006c0e90019 0x3a449a400781d2 0x83607489448413) (w 0x208210ec0e91125 0x3a4305422381d2 0x8ee07489b8844b 0x21da11ec0e91441)) (q (w 0x3a4255423f81d2 0x92607488aa8483 0x9c2126c0e90e7d 0x3a41d3425581d2) (w 0x9be07482e084bb 0xc8a138c0e9143d 0x3a4099427d81d2 0xae074802a8267))))) (q (q (q (q (w 0x3da142c0e910a9 0x3a41a740f781d2 0x8c60748230850f 0xed2146c0e90c71) (w 0x3a435e429d81d2 0xe60748038857b 0x97a02bc0e900ad 0x3a4030425f81d2)) (q (w 0xafe074860880c3 0x8d2160c0e914d5 0x3a44c9423581d2 0x436074810c8587) (w 0x11ca074c0e90361 0xa9c151863104d6 0x56c334846d0d0a 0xeac030868a8363))) (q (q (w 0xa941508397053e 0x13f434184f10d42 0x1860d886950292 0xa9c150844d0c65) (w 0x34a030c0610d22 0xc403086990932 0x6c60ca80d38c66 0x1a6415382a111a5)) (q (w 0x524348406180c2 0x34c0d886a100c2 0x184013864e80c3 0x34e03f805280c3) (w 0x13f4364896503b5 0x226c10241b1829e 0xa863798936853f 0x82a0e6c1cd1061)))) (q (q (q (w 0x2804048420b8bee 0xe615080388547 0xef418c81bf0225 0x128c04841138196) (w 0x6265158188837f 0xa3a12dc5f704b5 0x17dc07d428f8bee 0x92c122892481f7)) (q (w 0xa9611c870a8543 0x932153c1490e19 0xddc068424d879a 0xb2e38681da858b) (w 0x24402c82310291 0x1b7c09f842304b6 0x192c00983e50e52 0x15a409580050842))) (q (q (w 0x8c621a86d280b3 0x52411884fd0d85 0x108432581190e12 0xd402c8569000a) (w 0x15a400284210c96 0x4c09f82318bee 0x60c38b85a2859f 0x792168c6df0bca)) (q (w 0x1b4c2fb80850e1a 0x13f400284210cf6 0x6220f2c6c30ad2 0xe5416286df032a) (w 0x38c36982d103ca 0x15a409580050842 0x8c416786df00b2 0x270c1ff866280b3)))))) (q (q (q (q (q (w 0x1b0c1bb80590b8a 0xb0a0c4c6d3054e 0x152c3698013106e 0xa9c02c812b0116) (w 0x21f41fa88f48117 0x13c438241e58a0a 0x1c240b580af03ca 0x1b7c095800b0116)) (q (w 0x22e02c86c30312 0x4ac045892d0229 0x4a414c408b8bee 0x198c08f870b0466) (w 0x2bc00b867a815f 0x22c2f280270a96 0x1b4c02c82a70d86 0x5c27e870c802f))) (q (q (w 0x1b4c2938035002f 0x4d43d140358bee 0x4e202cc0350cf6 0x4c0028059036e) (w 0xd433d80170016 0x9e40f840178bee 0x7fc33d40358262 0x50a01ac6d3006a)) (q (w 0xa9c01a4059849a 0x16602c82c2806b 0x8f2045c5f70459 0x68430140af8026) (w 0xddc0138663002e 0x1b0c08ac6d3006a 0x15c1ee411f877a 0x15e09882771226)))) (q (q (q (w 0x1b4c01a83e50c59 0x180c02b83610cf6 0x15e08f8423002e 0x11c15c82f10509) (w 0x1b0c07283190226 0x14057811f00ae 0xd2c4e340058026 0x5e41028241084a)) (q (w 0xb0c4e340478bee 0x198c01f8013008e 0x17142d18179004e 0x17dc00b8603000a) (w 0xfd406e8422807f 0xd4369803f0d86 0x5c30180050b8a 0x4c08a8270800b))) (q (q (w 0x4043614035800a 0x160098005006a 0x180c00287e102b9 0x1b0a01ac5f7002e) (w 0xfe1d283bd09ba 0x21430182210b9d 0x5d42d1803f1436 0x179436980351376)) (q (w 0x5c30180050fc2 0x17dc16540058bee 0x38436184fd0da6 0x1600b8603000a) (w 0x78201ac5f702b9 0x17dc0b0403f8bee 0x15e2fb8162808f 0x8aa042c5f70451))))) (q (q (q (q (w 0x17dc44c40af8bee 0x44e2fb840081bb 0xac208ac0610ab1 0x1842aa411f80c2) (w 0x4a62fb81da80c3 0xcb2098c5f7103d 0x17dc04d41398bee 0x5762fb863e8137)) (q (w 0x2620b0c5f7048d 0x17dc0d340998bee 0x3f62fb80fc82c7 0x2420c4c5f70361) (w 0x55c10841a188b6 0x4760ab811c834f 0x172001c00b0005 0x126c048405d834e))) (q (q (w 0x6c6013853c834f 0x24206bc00b01ad 0x274c04d41b784d6 0x17c450880bc83b7) (w 0x78635b8090817b 0xd34245805f039d 0x73e3cf809080bf 0x2820f2ca030121)) (q (w 0x13f434e41f18a8e 0x2142110c6130423 0x7e409283e9098e 0x15b4030811f098a) (w 0x3242af85610ac6 0xb8c00c80ad0702 0x83c0bd8107020a 0x210c26f818d010a)))) (q (q (q (w 0x170200cc3b101b6 0x28a030c59f030a 0x2cc12880950fb2 0x28e0dc8283004e) (w 0x1cdc01084b503dd 0x6e4051801b032a 0x277414188c30536 0x5242a3401b8822)) (q (w 0x28e04c827a8043 0x2b61ad81ed02cd 0x101c30085f50c06 0x1264252826b0206) (w 0x13740a440b384f6 0x3d436980010c82 0x1e4438b857701b2 0x40c4aa86b1002e))) (q (q (w 0x9c13d8499094a 0xd6c0a280a4802f 0x7b44a9807f125a 0x129400b870d0d5a) (w 0x23aa00bc27b0946 0xd6c0f680790e22 0x29c453985e300fe 0x9ac0c08103002e)) (q (w 0x2cc13d8499094a 0x200bc41102f6 0x166406c87690e6a 0x1e44013818502de) (w 0x299a000c10313ba 0x20c00a80cf14be 0x1843c881490002 0x27742d085950b46))))))) (q (q (q (q (q (q (w 0x126425180b3002e 0x5ec13d826b094a 0x62088103030a 0x17040678a5f0021) (w 0x1e4400085ad0b8a 0x269a00ac4a30932 0x64c24c8577036a 0x5e13d87910aba)) (q (w 0x64c00b812f134d 0x1e4400a855d0aee 0x160a00ac27b0932 0x400a85c30aba) (w 0x1d7200ac26b0f22 0x5439688270036 0x5e07d85b6802b 0x1dfc465807b139d))) (q (q (w 0x5400b827b094a 0x1ec04e40158002 0x5e20884071196 0x25c2d1817d0c05) (w 0x2a200ac015002e 0x6e00a89dd00f6 0x6c14c82810081 0x6e00a89dd00f6)) (q (w 0x10600d80970b45 0x1040c180970bc9 0x74a00ac0150036 0xaac0c9801b92fe) (w 0x46c34d4041831e 0x1e604c861480c3 0x182020c15b0081 0x253204bc493093a)))) (q (q (q (w 0x128c050409981c2 0x1042b9809d84f6 0x5040f18810814b 0x6c07f878b038a) (w 0x2940c9818f0556 0x6e13d80410ae6 0x198a020c06f0ec5 0x125c369406f83ae)) (q (w 0x266c2f840a58d4e 0x9dc07785b28153 0x404840b384e6 0x33e05587368193) (w 0x102000c0010341 0x2cc03140ef8eb6 0x29742d5814f0062 0x16ec013808d080e))) (q (q (w 0x2772031c4110002 0x282059c41104d2 0x40598153002a 0x16f2000c14f00c6) (w 0x209c3b04063818e 0x2ce4468791006e 0xdc027857501ad 0xa0c461816b02da)) (q (w 0x31e27e86da809f 0x1aa409783870145 0x402780010166 0x1e0443a8760809f) (w 0x28e3ad825310b2 0x433983870171 0x5b402d881b0146 0x17740bf859b00ee))))) (q (q (q (q (w 0x16e0008063009e 0x16c01b87170311 0x13c2ee817f0b36 0xa7a01bc00100c6) (w 0x4c027c26f047e 0xccc03c405b8276 0x22340808a950556 0x16e3ad803700b6)) (q (w 0x185425280f101dd 0x5ac0b680f100fe 0x221202dc75b00b6 0x1e63ad88590036) (w 0x1d6c42c801b0485 0x79c109821c8147 0x28c132829b0532 0x13a02dc05b00f2))) (q (q (w 0x16e01b805b001e 0xa1203cc4fd0a8d 0x17841ab82d51262 0x17542eb85e50bc6) (w 0x18411a80788147 0xa1203cc4a50932 0x168c39c83570c56 0x1e4051817f0b2a)) (q (w 0x126413584a300c2 0x18c0d08395094a 0x9ec02d80370002 0x17cc0bc8592806f) (w 0x1e625180c680b7 0x2840a480c30109 0x27bc1198079004e 0x9c04685fb01b6)))) (q (q (q (w 0x9ec01b800100c6 0x129424c806080f3 0x1e4080814f0142 0x1264050406184f6) (w 0x40434d8079829e 0x126409486c8810b 0x7b4042814f0dbe 0x186000806104f6)) (q (w 0xee4102871b1135 0x12bc38d40858be6 0x9ea042c0850846 0xee4257407980f2) (w 0x2ce14f84228147 0xda4142804911bd 0x2cc03c89bb03da 0x17404281730baa))) (q (q (w 0xdc000806300c2 0x53c27e81f08093 0x4031805b046a 0x9ec02484070b12) (w 0xc412d4001806e 0x8d4015814f09fa 0x232c321819e8057 0x108a015c3bd0056)) (q (w 0x401583bd0052 0x22e40004029829e 0x22e404e89f08057 0x427e814f1196) (w 0x1a1c0bb87b2806f 0xa401b802b0d4a 0x1404015c001147e 0x17ca01bc0010052)))))) (q (q (q (q (q (w 0x24007801300ca 0xa3401e80068093 0xc0b2403d81da 0xac2c0800101ca) (w 0x6ec14a40038052 0x594008824b021e 0x554028803d0006 0xac2c0800102a2)) (q (w 0x160414180370052 0x52a02dc0290056 0xbac1d1814f01d2 0x83415c82bb0782) (w 0xac02485810002 0x176001805b0052 0x5e2c080170f65 0x17408883c10419))) (q (q (w 0x1242c080010006 0xf402d80290056 0x5a001c001006e 0x340b2401783d2) (w 0x54048400d800e 0x5c456800c807b 0x160400080030196 0xea401b80290056)) (q (w 0xa401585810506 0x23ec1ea40038002 0x90c2b987630d76 0x9c00d814709fa) (w 0x92c32d400d84f6 0x460588011115a 0x154033872d0019 0x363a881190e9e)))) (q (q (q (w 0xa3400388c307bd 0x3ac008800d010e 0x2343a8874f00aa 0x40018a3f004e) (w 0x440204007829e 0x1fc46e827b0f9e 0x3ac51f80070eb6 0xc3a8874f00aa)) (q (w 0xe0c0a540018002 0x1e39780908007 0x9ea006c1e504f5 0x5e2b98011837e) (w 0x1142002c0050aed 0x89c07a88590036 0x13f400b40299426 0x2234509875b152a))) (q (q (w 0x401740178052 0x38c3a040298e5e 0x4ac2c1402b82d6 0xae4c5802b025a) (w 0xde13f88b9111d 0x91414a81ed051d 0xdc2c38029111e 0xdc06485c2806f)) (q (w 0xde014803d0052 0x1443f18029051d 0xa2403b816d02de 0x6042e181830b42) (w 0x3201ec0370bc6 0xf42c180e30e2e 0x6042e180291316 0x178c14481830b42))))) (q (q (q (q (w 0x42c069400d806e 0x217c1ad84e90e2e 0x9ec3e98a0303da 0x19e422d802e8053) (w 0xde36881ff0122 0x223a014c02b0052 0xd2437e807b147e 0xa42d0800d02be)) (q (w 0xf615b86ae8057 0x1b02024c9d304f5 0x12427e84f10612 0x94c39780910056) (w 0x223c1ef85828057 0x121c0ca8147011e 0x283c3d08027049e 0xc1d140518d2e))) (q (q (w 0x4dc2c1802d0046 0x1d3c0758751029e 0x14438083ab0d82 0x9ea001c3a50f42) (w 0xdc39680239406 0x160c3c9803c805b 0x19e4001802d0f42 0xa42d0800d0056)) (q (w 0x26c27e80488007 0xae0178029829e 0x1cba016c97b0cf1 0xac0164037805e) (w 0xa4360800d0da2 0xc30080270cc2 0xa616383348007 0xda00ec01d015d)))) (q (q (q (w 0x36c023402b88b6 0x24427889d2805b 0x274a01bc27b0c7a 0x9ec048870b0292) (w 0x170c01b87010472 0xf601386610006 0x1b4400c81330c01 0x198411c86e70c46)) (q (w 0x170c01b8701004e 0xf433c85e30006 0x18dc01286ae8033 0x5ac2d0812d0b06) (w 0x1b04300888d002e 0x6406c80df01b6 0x9c33085e30056 0x170c01b87010762))) (q (q (w 0xab436840178006 0xdc38083b1001a 0xe00185c3002e 0x17bc3268a8101b9) (w 0x19c200bc02700da 0x96339801983e6 0xae0d581150ad5 0x9201bc7130d91)) (q (w 0x125432f402581c2 0x7fc308403d8cc6 0x3f413d4047868a 0x14639782a28093) (w 0x15a02ac0a10291 0x13f4337405b80ce 0x186093822080bb 0x842031c7590d39))))))))) (q (q (q (q (q (q (q (w 0x2fc32940658132 0x19fc10b867280db 0x197c0d3866080ef 0x1fe250811a80f3) (w 0x242039c07300f9 0x61c015407d94c6 0xc523402b8366 0x48401580ae810b)) (q (w 0x2ba015c1f70e16 0x23e267808783b2 0x7430981230055 0x2ec336401d899e) (w 0x102c16683308057 0x1e3c32b837709ba 0x2762088157004e 0x26636980990e09))) (q (q (w 0x12640fb80e10039 0x13f434e809d0132 0x1a7200ec055088a 0x9c3268411004a) (w 0x104400e805d09fa 0xa0c05b401d8292 0x2714111834d06b6 0x102c03383e50ba2)) (q (w 0xddc145833110a2 0x1e3c32b865509ba 0x55c01386510c9a 0x23a012c69d0822) (w 0x9413d81f701c2 0x1a7402a8541003a 0x23c02e8018811f 0x150434e802501c2)))) (q (q (q (w 0x13f400e841100aa 0x19435340198292 0x9ec25286530d6a 0x52400c8055004e) (w 0x5c09f85b08033 0x194432c84fd0d3a 0xa942dd4017804e 0x38443985db00b2)) (q (w 0x25ec36b86c90d12 0x55c00c80170422 0x9602c8138803b 0x47426c82830675) (w 0x942d980dd0392 0x19cc27e869d01c2 0x5c00e866b0cfe 0x5e0a481570032))) (q (q (w 0x9c03680610149 0x1540158055002e 0x184364401d802e 0x6600c80270cb2) (w 0xf4c013865104f9 0x6400e8055004e 0x384148827a8033 0x661088019002e)) (q (w 0x6400ec0fb0cd9 0x5e278801700aa 0x171200cca2b09b9 0x227c0a185a302f2) (w 0x1b4c1ed83e50032 0x28424c867b0d36 0x7c013808d01c2 0x78413d80170002))))) (q (q (q (q (w 0x38404380568033 0x12640378361004b 0x234000801f0032 0x6613d8027002e) (w 0x5d42d980590ba5 0xae335859102f2 0x9ec00c877f0141 0x9ac00687d68033)) (q (w 0x75410f8294801b 0x16638580690466 0xd1453e87250335 0x1760ab8127006e) (w 0x400f80e100b1 0x166013808d0a42 0x7b402c805d0239 0x6406a827b03d6))) (q (q (w 0xdc012405d802e 0x7dc000801f002a 0x5c06a8027011a 0x6f402c402584f6) (w 0x129401281ed00ba 0x6406a815704f6 0x25542c84025802e 0x9433980a902fa)) (q (w 0x9600c801702ae 0x148403481d504c1 0xefc0de827b03ee 0x55c06a80fb0236) (w 0x400f8027011a 0xde0128019002e 0x19ac01581ed0085 0xdc050801d0057)))) (q (q (q (w 0x5e00b8019004a 0x52200cc5250109 0xc36e4017802e 0x7600b808a8007) (w 0x960ac87e9007d 0x9401bc39b14c5 0x96293825704b2 0xfe070814f0d39)) (q (w 0x9401a801d0a42 0x5c386827b004e 0x9c00e8a5b003a 0x5c01b827a804b) (w 0x234000801f01c2 0x7412b8025004e 0x9c00b814c806f 0x74293827b0a82))) (q (q (w 0x17600b86ce80b3 0xa0c0c582870051 0x11bc30e804504c6 0x16402b806700ea) (w 0x234000801f01c2 0x9ec01b86b7004e 0x9400e85210a4e 0xa60db8002804b)) (q (w 0x1c6201bc20b0ca5 0x116048827b0946 0xa401281af134d 0x5c0224057802e) (w 0xfe01f8035008b 0x6fc32f405780ae 0x5c02b827b00b3 0x4436d4057804e)))))) (q (q (q (q (q (w 0xba401d87b480c3 0xd6c5278335014e 0x4117859f03da 0x2442a384a300b6) (w 0x55c0be827b008a 0x7c0708025002e 0x9c02b808d0002 0x20ca01dc01700c2)) (q (w 0x296a022c14f004e 0x5c0138a630736 0x148412b804504f6 0x148402240578a4e) (w 0xa4c237405b8a4e 0x15c02d803480c3 0xe1c01d40358076 0x95c1cd805c80af))) (q (q (w 0x7c070803b0a4e 0x9c01a808d0002 0x384030405b84f6 0xd40468001003e) (w 0x16c01d827b004e 0x16c056890280b7 0x6402b803502fa 0x19da00cc0250076)) (q (w 0x9600c80170022 0xd600c81fb0062 0x19bc1cc83d900ed 0xc4338814f0d3a) (w 0x6401280350d6e 0x161c46582bc806b 0x16440b4803b8506 0x19cc01a80a902fa)))) (q (q (q (w 0x66012801902ae 0x16cc4d282390319 0x9c326814f027e 0x19dc35b867f08ae) (w 0x229c33d80910062 0x9600c866b002e 0x2244c280f70b65 0x19b413d81a913f6)) (q (w 0x19ac33b864d004a 0x9600c8017004e 0x43201ac03d0121 0xf601383f5046e) (w 0x149c02286890272 0x9400e85210d6e 0xf8c00c40258032 0x6bc01c4045804a))) (q (q (w 0x15e0128045002e 0x11401b403f807e 0x9c00b803f0cbe 0x941df8018806f) (w 0x27f401982bc807f 0xfc244803900e6 0xdc35b80250032 0xaac3a3403380ae)) (q (w 0x960128033055e 0x2892019c54704f5 0x7b41f282f90c42 0xac21288bf0582) (w 0xd5c02f874d0086 0x6400b8157003a 0x5c02480250002 0x24403f87b8803b))))) (q (q (q (q (w 0x6400b801d0d26 0x295c09f8060803b 0x47413d81a90262 0x298c01886b9007a) (w 0x7c0708019002e 0x9c012808d0002 0x2a5200cc01d0d6e 0x64004800f0026)) (q (w 0x1cbc0ce4019803a 0x274c00c8006803b 0x5e00c801704f6 0x4ec098803b14ad) (w 0x24b42ab80b502ba 0x53c34e86b90e2e 0xc4397814914c6 0x240a00cc0171306))) (q (q (w 0x1a741d580190f3a 0x1ae41c38031029e 0x42449389fc804b 0xae4d38071109e) (w 0xc439780250c96 0xde1358002804b 0xa0c05582a10d7d 0x77406883e51186)) (q (w 0x1b7c51586d306ee 0x13c434e827b0932 0xa9c01dc70d09fa 0x97201ec0250122) (w 0x39c3a1828106a6 0x12244d381af089e 0xdc01e802b007f 0xd2012c0250122)))) (q (q (q (w 0x24201ac02714b6 0x9c52d81490076 0x296c0084037806a 0xee01280270cbe) (w 0xa4012803f006d 0x524012802714b6 0xcc05040258076 0xc7c4274029804a)) (q (w 0x297c4d389fd0f82 0x2843bf827a8067 0xa40198025006f 0xc135809a8053) (w 0x260c04840298052 0xcf40a780628077 0xa4048846f0c96 0xe1c04886b9004a))) (q (q (w 0x72c4fe403d8122 0x122401c8071109e 0xf60148025007a 0x9401e802104f5) (w 0x52402840218052 0x8601480250042 0xacc19783710c39 0x6c2414025856a)) (q (w 0xa60098009001e 0x3c15582af12fd 0xfe16483ae807b 0x10e46183f5019d) (w 0x53c022c70d0141 0x295c09886b88093 0x1a7404881a900a3 0xf409f827b00fa))))))) (q (q (q (q (q (q (w 0x3cc13d403d8092 0x244325846f1206 0x12401e869d01ee 0x4c00d87d480af) (w 0x6e1578009001e 0xf400d805700f9 0xfc35c405b8042 0x1a74048846f14ae)) (q (w 0xf402d807d007f 0x7438680210092 0xa5c172836e803b 0x1d44211887b084e) (w 0x24a024c0eb077a 0x28c0a7875b03be 0x1241de87510166 0x5b43a481b08093))) (q (q (w 0x8241ae862680b7 0x176244827d12c6 0x17439783bf0545 0x10202fc01d0042) (w 0x240078013034a 0x2600e809500be 0x13f41d2804d0d39 0x26b4013813f038e)) (q (w 0x80c2fc81cf002e 0x12007c017135a 0x204041827b02c2 0xc409f804300b6) (w 0x522002c4fd0292 0x7a002c005006e 0x23cc01d40138002 0x1e443b1401d802e)))) (q (q (q (w 0x24400c809f0aba 0x6a409885b30e5a 0x4c33986770cfe 0x74010827b0e1a) (w 0xa0c0cb8900803f 0x176c396855d0f22 0x1664098818314ae 0xe1c29380190352)) (q (w 0x7c04586b914c6 0x7401280210026 0x22e4023401984f6 0x96a00ec709147e) (w 0x240a00fc1a900a2 0x96c237864b01e6 0x84009801f003a 0x298c08986ac803b))) (q (q (w 0x9ec00e86db0dee 0x6b401540198032 0x640108001004e 0x1adc04a808a8033) (w 0x127c00340198032 0x6600c800304f6 0x80c13d803302c5 0x7600b8019135a)) (q (w 0x5c00e800d0179 0x15400c401d8042 0x542248716803f 0x1dfc36986df1456) (w 0x52401080130002 0x7c24c801d0032 0x13c400c803304f6 0x3400340138032))))) (q (q (q (q (w 0x82006c0210026 0x360068027011a 0xa41df80550079 0x32009c007001a) (w 0x15c01f400f801e 0x4c006809114c6 0x3402e80090002 0x6a004c1e100aa)) (q (w 0x1e00380090026 0x180c24a800f0bfd 0x112004c007002e 0x13c4004800d000a) (w 0x16003870d0292 0x26002805d0019 0x894100848b0641 0x1d3428c8207053a))) (q (q (w 0x3e1ab8911084a 0x2600280330011 0x8c00683bf0009 0x1404a80070012) (w 0x260148696800b 0x340038005012e 0x9f2003c035000b 0x1400686510552)) (q (w 0x8ec3e34013804e 0x1cc4b181c10c4e 0x194400380130912 0x4e0138005001a) (w 0x140098a3100f1 0x2540034013804e 0x126406040078026 0x198c013814904f6)))) (q (q (q (w 0x4e0138005000e 0x109c00984a70f55 0x340a482a90846 0x160028027000e) (w 0x242003c1bf0bfd 0x53c017400d827a 0x7f40024013800a 0x5e13a8004802b)) (q (w 0x1200cc1370009 0x9e4002401b826a 0x7e1338004803b 0x12010c7a70009) (w 0xbfc0024023910a 0xae3ff8004804b 0x12019c0c50009 0x95400240358486))) (q (q (w 0xf610a80048077 0x1201fc2190009 0xbc00240418f46 0x10e0ad8004805f) (w 0x742002c1cd0009 0x9240a382bf0016 0x2e0118041003a 0x13a401d81c300a5)) (q (w 0x167c4aa89f306b6 0x19c03a806b0d5a 0x8e4f881e904f6 0x8c03d802d0b81) (w 0x9ec04884a313e2 0x1c022827b00b2 0x11840d6400784f6 0x4022801113e2)))))) (q (q (q (q (w 0xa62000c031000e 0x600080170056 0xa5c019875d0019 0x3e411181ad1282) (w 0x68c1c780950412 0x7c29b8533061a 0x20c424480050e8e 0x404581af04f6)) (q (w 0x10c13d81db0062 0xe06680028003 0x2002c4ff0001 0xe401b400789ea) (w 0x151c04d8005035e 0x2006c00504f6 0x2a240004011822e 0x82420140178022))) (q (q (w 0x23c428f86db064a 0x1c00281af0df6 0x5c13d80110946 0x274a002c00d0002) (w 0x9ec008800509fe 0x63c01f40018002 0x7c2002c001007a 0x22a003c27b0086)) (q (w 0x10400a80310016 0x9c00280270086 0x16000800702e2 0x14001c21b0005) (w 0x63c01a400584f6 0x400d80190322 0xd423c81f48017 0x12c0cc8147003a)))) (q (q (q (w 0x1d6c3a787ef066a 0x20c27e80f505ae 0x1c01384f30016 0xc00080050036) (w 0x92001c02f04f6 0xd1a002c001003a 0x74027825f09e6 0x122003c003005e)) (q (w 0x4001802f04be 0x3c2bb400b800e 0x127c24c85730b06 0x840c781290946) (w 0x6c00580070e5a 0x400180050032 0xa4000c01304f6 0x22001c00104da))) (w 0xc0488001093e 0x4f6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h80 h86 h87 h95 h96 h109 h123 h126 h128 h136
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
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
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,(R u63 Z2390 63),Z3976⟩,⟨Z341,(R u126 (R u96 Z1539 96) 126),(R (R Z2750 u119 119) u125 125),Z4080⟩,⟨Z564,Z1881,(R u127 (R u123 Z3063 123) 127),Z4160⟩,⟨Z790,(R u34 Z2137 34),Z3848,Z790⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1332 82),(R (R Z2482 u111 111) u128 128),Z4006⟩,⟨(R Z401 u80 80),(R u34 (R u1 Z1663 1) 34),(R u63 Z2823 63),Z4099⟩,⟨Z630,Z1962,(R u63 Z3137 63),Z630⟩,⟨Z917,(R u123 Z2216 123),Z3913,Z917⟩⟩,⟨⟨Z185,(R u96 Z1426 96),(R u98 (R u82 Z2586 82) 98),(R Z4027 u87 87)⟩,⟨Z455,(R u98 Z1740 98),(R Z2911 u128 128),Z4119⟩,⟨Z703,Z2021,(R u63 Z3238 63),Z703⟩,⟨(R u82 Z1011 82),Z2258,Z3934,(R u82 Z1011 82)⟩⟩,⟨⟨Z275,(R Z1473 u157 157),Z2690,Z4045⟩,⟨Z531,Z1799,(R u126 Z2992 126),Z4138⟩,⟨(R Z749 u143 143),Z2053,Z3417,(R Z749 u143 143)⟩,⟨(R Z1155 u151 151),(R Z2300 u173 173),Z3955,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1283,(R u63 Z2398 63),(R Z3981 u87 87)⟩,⟨Z353,(R u63 Z1568 63),(R u126 Z2781 126),(R Z4084 u109 109)⟩,⟨Z595,(R Z1903 u109 109),(R (R Z3094 u59 59) u188 188),Z595⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2154 98),Z3897,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1366 u59 59) u155 155),Z2488,Z4011⟩,⟨(R Z405 u80 80),(R u98 (R u65 Z1689 65) 98),Z2877,Z4105⟩,⟨Z637,Z1985,(R u126 Z3220 126),Z637⟩,⟨Z935,Z2228,Z3918,Z935⟩⟩,⟨⟨(R Z191 u66 66),Z1436,(R (R Z2616 u59 59) u179 179),(R Z4031 u87 87)⟩,⟨(R Z484 u2 2),Z1763,Z2929,(R Z4124 u109 109)⟩,⟨Z714,Z2031,(R u63 Z3245 63),Z714⟩,⟨Z1037,Z2265,Z3938,Z1037⟩⟩,⟨⟨Z306,(R Z1494 u95 95),Z2697,Z4051⟩,⟨Z544,(R u98 Z1828 98),(R u126 Z3004 126),Z4144⟩,⟨(R (R Z772 u80 80) u111 111),Z2057,Z3496,(R (R Z772 u80 80) u111 111)⟩,⟨(R u96 Z1226 96),Z2331,Z3959,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1303 18),Z2435,Z3986⟩,⟨Z385,(R u63 Z1573 63),(R Z2802 u86 86),Z4091⟩,⟨(R Z613 u80 80),(R u98 Z1942 98),(R u123 Z3105 123),(R Z613 u80 80)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2161 98),Z3902,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1388 u95 95),Z2525,(R Z4018 u87 87)⟩,⟨(R u65 Z437 65),(R u34 (R Z1729 u2 2) 34),Z2897,Z4110⟩,⟨Z650,(R Z2006 u111 111),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z650⟩,⟨Z970,Z2242,Z3923,Z970⟩⟩,⟨⟨(R u65 Z225 65),Z1444,Z2623,Z4037⟩,⟨Z497,Z1779,(R u123 Z2940 123),(R Z4128 u109 109)⟩,⟨(R Z720 u80 80),Z2042,(R u63 Z3270 63),(R Z720 u80 80)⟩,⟨(R (R Z1072 u86 86) u87 87),Z2269,Z3944,(R (R Z1072 u86 86) u87 87)⟩⟩,⟨⟨Z314,(R (R Z1499 u95 95) u125 125),(R Z2724 u181 181),(R Z4055 u109 109)⟩,⟨Z551,(R u98 Z1838 98),(R u127 (R u123 Z3049 123) 127),Z4149⟩,⟨(R (R Z776 u95 95) u111 111),Z2063,Z3632,(R (R Z776 u95 95) u111 111)⟩,⟨Z1235,(R u126 Z2369 126),Z3965,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1325 82),(R Z2458 u176 176),Z3996⟩,⟨Z392,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u63 Z2815 63),Z4095⟩,⟨Z618,(R u98 Z1949 98),Z3117,Z618⟩,⟨(R u82 Z907 82),(R (R Z2193 u59 59) u171 171),(R Z3908 u109 109),(R u82 Z907 82)⟩⟩,⟨⟨Z159,Z1404,(R u34 (R u18 Z2551 18) 34),(R Z4023 u87 87)⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z4115⟩,⟨(R Z666 u109 109),Z2011,(R u63 Z3232 63),(R Z666 u109 109)⟩,⟨(R u82 Z1007 82),Z2254,Z3929,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1467,Z2656,Z4041⟩,⟨Z512,Z1791,Z2965,Z4134⟩,⟨Z735,Z2046,Z3325,Z735⟩,⟨Z1148,Z2282,Z3950,Z1148⟩⟩,⟨⟨Z330,(R u126 (R u96 Z1530 96) 126),Z2736,Z4060⟩,⟨Z559,Z1852,(R u127 (R u123 Z3056 123) 127),Z4155⟩,⟨Z782,Z2077,Z3756,Z782⟩,⟨Z1260,(R u126 Z2375 126),(R Z3971 u109 109),Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,(R u63 Z2392 63),Z3977⟩,⟨Z344,(R u126 (R u96 Z1542 96) 126),(R (R Z2752 u119 119) u125 125),Z4081⟩,⟨Z565,Z1882,(R u123 Z3068 123),Z4162⟩,⟨Z792,(R u98 Z2145 98),Z3866,Z792⟩⟩,⟨⟨(R u65 Z115 65),Z1341,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4007⟩,⟨Z402,(R u34 (R u1 Z1666 1) 34),(R u63 Z2824 63),Z4100⟩,⟨Z632,(R Z1979 u167 167),(R u63 Z3138 63),Z632⟩,⟨Z922,(R Z2218 u111 111),Z3914,Z922⟩⟩,⟨⟨Z186,(R u96 Z1427 96),(R u98 (R u82 Z2587 82) 98),(R Z4028 u87 87)⟩,⟨Z460,(R u98 Z1742 98),Z2912,Z4120⟩,⟨Z704,Z2025,(R u63 Z3239 63),Z704⟩,⟨(R u82 Z1012 82),Z2259,Z3935,(R u82 Z1012 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1478,Z2691,Z4046⟩,⟨Z539,(R u34 Z1815 34),(R u126 Z2997 126),Z4139⟩,⟨(R Z750 u143 143),Z2054,Z3418,(R Z750 u143 143)⟩,⟨Z1182,(R Z2302 u173 173),Z3956,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,(R u63 Z2399 63),(R Z3982 u87 87)⟩,⟨Z380,(R u63 Z1569 63),Z2782,Z4085⟩,⟨Z599,(R u98 Z1932 98),(R (R Z3096 u59 59) u188 188),Z599⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3899,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1367 u59 59) u155 155),Z2499,Z4012⟩,⟨Z406,(R u98 (R u65 Z1692 65) 98),(R Z2880 u184 184),Z4107⟩,⟨Z645,Z1988,(R u126 Z3221 126),Z645⟩,⟨Z940,Z2229,Z3919,Z940⟩⟩,⟨⟨(R Z193 u66 66),(R u96 Z1437 96),(R (R Z2619 u59 59) u179 179),(R Z4032 u87 87)⟩,⟨Z486,Z1769,(R (R Z2933 u59 59) u185 185),(R Z4125 u109 109)⟩,⟨Z716,Z2039,(R u63 Z3246 63),Z716⟩,⟨Z1038,Z2266,Z3940,Z1038⟩⟩,⟨⟨Z308,(R (R Z1495 u95 95) u125 125),Z2699,Z4052⟩,⟨Z545,(R u98 Z1829 98),(R u126 Z3010 126),Z4146⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2058,Z3505,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1227,Z2333,Z3962,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1316 82),Z2448,Z3992⟩,⟨Z386,(R u96 Z1643 96),(R u63 Z2808 63),Z4092⟩,⟨(R Z614 u80 80),(R u98 Z1943 98),(R u123 Z3106 123),(R Z614 u80 80)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2166,Z3905,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z139,Z1394,Z2537,(R Z4020 u87 87)⟩,⟨(R u65 Z440 65),(R u98 Z1730 98),Z2898,Z4111⟩,⟨Z652,(R (R Z2008 u111 111) u119 119),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z652⟩,⟨(R u18 Z972 18),Z2250,Z3924,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1447,(R Z2643 u119 119),Z4038⟩,⟨Z498,Z1782,(R u123 Z2941 123),(R Z4129 u109 109)⟩,⟨(R Z721 u80 80),Z2043,(R u63 Z3272 63),(R Z721 u80 80)⟩,⟨(R Z1075 u87 87),Z2270,Z3945,(R Z1075 u87 87)⟩⟩,⟨⟨Z317,Z1500,(R Z2726 u181 181),Z4056⟩,⟨Z555,(R u98 Z1839 98),(R u127 (R u123 Z3050 123) 127),Z4150⟩,⟨Z778,Z2064,Z3637,Z778⟩,⟨Z1236,Z2370,Z3968,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1328 82),(R Z2459 u176 176),(R Z3997 u109 109)⟩,⟨Z395,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 Z2817 63),Z4096⟩,⟨Z621,(R u98 Z1950 98),(R Z3123 u128 128),Z621⟩,⟨(R u82 Z909 82),(R (R Z2195 u59 59) u171 171),Z3909,(R u82 Z909 82)⟩⟩,⟨⟨Z172,Z1414,(R u34 (R u18 Z2561 18) 34),(R (R Z4024 u87 87) u109 109)⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z4116⟩,⟨(R Z669 u109 109),Z2018,(R u63 Z3234 63),(R Z669 u109 109)⟩,⟨(R u82 Z1008 82),Z2255,(R Z3930 u109 109),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1469 u157 157),Z2678,Z4042⟩,⟨Z518,Z1794,Z2969,Z4135⟩,⟨Z739,Z2047,Z3327,Z739⟩,⟨(R Z1151 u151 151),Z2286,(R Z3951 u109 109),(R Z1151 u151 151)⟩⟩,⟨⟨Z331,(R u126 Z1533 126),(R (R Z2747 u119 119) u125 125),Z4061⟩,⟨Z561,Z1854,(R u127 (R u123 Z3057 123) 127),Z4156⟩,⟨Z784,(R Z2112 u109 109),Z3773,Z784⟩,⟨Z1262,(R Z2377 u109 109),Z3972,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1280,(R u63 Z2394 63),Z3978⟩,⟨(R Z347 u87 87),(R u126 Z1545 126),Z2753,Z4082⟩,⟨(R Z588 u140 140),Z1894,Z3071,Z4163⟩,⟨Z795,(R u98 Z2148 98),Z3895,Z795⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1363 u59 59) u155 155),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4008⟩,⟨(R Z403 u80 80),(R u34 (R u1 Z1668 1) 34),(R u63 Z2826 63),Z4103⟩,⟨Z633,(R Z1982 u167 167),(R u63 Z3139 63),Z633⟩,⟨Z926,Z2223,Z3915,Z926⟩⟩,⟨⟨Z187,(R u96 Z1432 96),Z2594,(R Z4029 u87 87)⟩,⟨Z471,(R u98 (R Z1745 u66 66) 98),Z2919,Z4121⟩,⟨Z705,Z2027,(R u63 Z3240 63),Z705⟩,⟨Z1023,Z2261,Z3936,Z1023⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1479,Z2692,Z4047⟩,⟨Z542,(R u98 Z1826 98),(R u126 Z2998 126),Z4142⟩,⟨Z761,Z2055,Z3488,Z761⟩,⟨Z1192,Z2329,Z3957,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,(R u63 Z2401 63),Z3983⟩,⟨Z382,(R u63 Z1571 63),(R u126 Z2787 126),Z4086⟩,⟨Z607,(R u98 Z1936 98),(R u123 Z3100 123),Z607⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),(R Z3900 u87 87),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u123 Z1371 123),Z2511,Z4014⟩,⟨(R u1 Z414 1),(R u98 (R u65 Z1694 65) 98),(R Z2883 u184 184),Z4108⟩,⟨Z646,Z1997,(R u126 Z3222 126),Z646⟩,⟨(R Z964 u87 87),Z2230,Z3921,(R Z964 u87 87)⟩⟩,⟨⟨Z194,(R u96 Z1438 96),(R (R Z2620 u59 59) u179 179),Z4034⟩,⟨Z489,Z1777,(R (R Z2934 u59 59) u185 185),(R Z4126 u109 109)⟩,⟨(R Z718 u80 80),Z2040,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R Z718 u80 80)⟩,⟨Z1069,Z2267,Z3942,Z1069⟩⟩,⟨⟨Z309,(R (R Z1496 u95 95) u125 125),Z2700,Z4053⟩,⟨Z547,(R u98 Z1836 98),Z3015,Z4147⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2059,Z3553,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1228 96),(R u126 Z2367 126),(R Z3963 u87 87),(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1319 82),(R Z2456 u176 176),Z3994⟩,⟨Z389,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u63 Z2811 63),Z4093⟩,⟨(R Z616 u80 80),(R u98 Z1944 98),Z3111,(R Z616 u80 80)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2170,Z3906,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z146,Z1398,Z2538,(R Z4021 u87 87)⟩,⟨(R u65 Z443 65),(R u98 Z1731 98),Z2901,Z4112⟩,⟨Z656,(R (R Z2009 u111 111) u119 119),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z656⟩,⟨(R u82 Z997 82),Z2252,Z3927,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1452,Z2647,Z4039⟩,⟨(R Z509 u66 66),Z1789,(R u123 Z2953 123),(R Z4130 u109 109)⟩,⟨(R Z723 u80 80),Z2044,Z3317,(R Z723 u80 80)⟩,⟨Z1142,Z2271,Z3948,Z1142⟩⟩,⟨⟨Z320,(R u96 Z1527 96),Z2732,Z4058⟩,⟨Z556,(R u98 Z1840 98),(R u127 (R u123 Z3051 123) 127),Z4153⟩,⟨Z779,Z2065,Z3639,Z779⟩,⟨Z1247,(R u126 Z2371 126),Z3969,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1329 82),(R Z2460 u176 176),(R Z3998 u109 109)⟩,⟨Z398,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 Z2820 63),Z4097⟩,⟨Z622,Z1958,(R u63 Z3135 63),Z622⟩,⟨(R u82 Z914 82),(R (R Z2196 u59 59) u171 171),Z3911,(R u82 Z914 82)⟩⟩,⟨⟨Z175,(R u96 Z1421 96),(R u98 (R u82 Z2577 82) 98),(R Z4025 u87 87)⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),(R (R Z2909 u119 119) u128 128),Z4117⟩,⟨(R Z670 u109 109),Z2019,(R u63 Z3235 63),(R Z670 u109 109)⟩,⟨(R u82 Z1009 82),Z2256,Z3931,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1470 u157 157),Z2679,Z4043⟩,⟨Z519,Z1795,(R Z2990 u62 62),Z4136⟩,⟨(R Z747 u143 143),Z2051,Z3328,(R Z747 u143 143)⟩,⟨(R Z1153 u151 151),(R Z2297 u173 173),Z3952,(R Z1153 u151 151)⟩⟩,⟨⟨Z333,(R u126 Z1536 126),(R (R Z2748 u119 119) u125 125),Z4062⟩,⟨Z562,Z1866,(R u127 (R u123 Z3061 123) 127),Z4158⟩,⟨Z786,(R Z2115 u109 109),Z3774,Z786⟩,⟨Z1267,(R u63 Z2385 63),Z3974,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1282,(R u63 Z2396 63),Z3979⟩,⟨(R Z349 u87 87),(R u63 Z1566 63),Z2769,(R Z4083 u109 109)⟩,⟨(R Z590 u140 140),(R Z1900 u109 109),(R (R Z3092 u59 59) u188 188),Z4165⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2152 98),Z3896,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1364 u59 59) u155 155),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4010⟩,⟨(R Z404 u80 80),(R u34 (R u1 Z1669 1) 34),Z2859,(R Z4104 u109 109)⟩,⟨Z634,(R Z1983 u167 167),(R u63 Z3140 63),Z634⟩,⟨Z934,Z2224,Z3916,Z934⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1433 96),(R (R Z2615 u59 59) u179 179),(R Z4030 u87 87)⟩,⟨Z472,Z1746,Z2922,Z4122⟩,⟨Z706,Z2028,(R u63 Z3244 63),Z706⟩,⟨Z1025,Z2262,Z3937,Z1025⟩⟩,⟨⟨Z300,Z1481,Z2696,Z4048⟩,⟨Z543,(R u98 Z1827 98),(R u126 Z3003 126),Z4143⟩,⟨(R (R Z771 u80 80) u95 95),Z2056,Z3495,(R (R Z771 u80 80) u95 95)⟩,⟨(R u96 Z1225 96),Z2330,Z3958,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1297 18),(R u63 Z2402 63),Z3984⟩,⟨Z383,(R u63 Z1572 63),(R u126 Z2793 126),Z4090⟩,⟨(R Z612 u80 80),(R u98 Z1937 98),(R u123 Z3101 123),(R Z612 u80 80)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),Z3901,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u123 Z1377 123),Z2513,(R Z4017 u87 87)⟩,⟨(R u65 Z434 65),(R u98 (R u65 Z1695 65) 98),(R Z2884 u184 184),Z4109⟩,⟨Z647,(R (R Z2005 u111 111) u119 119),(R u126 Z3223 126),Z647⟩,⟨(R Z965 u87 87),Z2233,(R Z3922 u87 87),(R Z965 u87 87)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1439 96),(R u123 Z2622 123),Z4036⟩,⟨Z491,Z1778,(R (R Z2938 u59 59) u185 185),(R Z4127 u109 109)⟩,⟨(R Z719 u80 80),Z2041,(R u63 Z3269 63),(R Z719 u80 80)⟩,⟨(R (R Z1070 u86 86) u87 87),Z2268,(R Z3943 u87 87),(R (R Z1070 u86 86) u87 87)⟩⟩,⟨⟨Z310,(R (R Z1497 u95 95) u125 125),(R Z2722 u181 181),Z4054⟩,⟨Z550,(R u98 Z1837 98),(R u127 (R u123 Z3045 123) 127),Z4148⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2060,Z3613,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1231 u86 86) u87 87),Z2368,Z3964,(R (R Z1231 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1323 82),(R Z2457 u176 176),Z3995⟩,⟨Z391,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z2814 63),Z4094⟩,⟨(R Z617 u80 80),(R u98 Z1948 98),Z3113,(R Z617 u80 80)⟩,⟨(R u82 Z901 82),(R (R Z2191 u59 59) u171 171),Z3907,(R u82 Z901 82)⟩⟩,⟨⟨Z158,Z1403,Z2539,(R Z4022 u87 87)⟩,⟨(R u65 Z446 65),(R u98 Z1732 98),Z2904,(R Z4114 u109 109)⟩,⟨Z658,(R (R Z2010 u111 111) u119 119),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z658⟩,⟨(R u82 Z998 82),Z2253,Z3928,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1466,Z2652,(R Z4040 u109 109)⟩,⟨(R Z510 u66 66),Z1790,(R Z2963 u125 125),(R Z4131 u109 109)⟩,⟨Z724,Z2045,Z3318,Z724⟩,⟨Z1146,Z2273,Z3949,Z1146⟩⟩,⟨⟨Z328,(R u96 Z1529 96),Z2733,Z4059⟩,⟨Z557,(R u98 Z1841 98),(R u127 (R u123 Z3055 123) 127),Z4154⟩,⟨Z781,Z2076,Z3642,Z781⟩,⟨Z1248,(R u126 Z2374 126),Z3970,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1331 82),Z2472,Z4000⟩,⟨(R Z400 u80 80),Z1659,(R u63 Z2821 63),Z4098⟩,⟨Z628,Z1961,(R u63 Z3136 63),Z628⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u123 Z2204 123),Z3912,(R (R u82 (R Z916 u66 66) 82) u86 86)⟩⟩,⟨⟨Z184,(R u96 Z1425 96),(R u98 (R u82 Z2583 82) 98),(R Z4026 u87 87)⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z4118⟩,⟨Z671,Z2020,(R u63 Z3236 63),Z671⟩,⟨(R u82 Z1010 82),Z2257,Z3933,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1471 u157 157),Z2680,Z4044⟩,⟨Z522,Z1796,(R Z2991 u62 62),Z4137⟩,⟨(R Z748 u143 143),Z2052,Z3412,(R Z748 u143 143)⟩,⟨(R Z1154 u151 151),(R Z2299 u173 173),Z3954,(R Z1154 u151 151)⟩⟩,⟨⟨Z335,(R u96 Z1538 96),(R Z2749 u119 119),Z4063⟩,⟨Z563,Z1867,(R u127 (R u123 Z3062 123) 127),Z4159⟩,⟨Z788,Z2117,Z3823,Z788⟩,⟨Z1268,(R u63 Z2388 63),Z3975,Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
