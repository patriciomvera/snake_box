import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2563737 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 103366643826858) (lf 62129655382064) (lf 15704490090)) (node (lf 14362787991) (lf 15906513101) (lf 3293509) (lf 14362787991)) (node (lf 811043) (lf 119311441649815) (lf 524318) (lf 811043)) (node (lf 35737416622121) (lf 15101305041) (lf 1876032) (lf 35737416622121))) (node (node (lf 909820593553129612) (lf 35737886392352) (lf 2007157) (lf 909820593553129612)) (node (lf 32437673615379) (lf 53331750412361) (lf 100065222246416) (lf 32437673615379)) (node (lf 126455515512999) (lf 119311441764505) (lf 102266258800686) (lf 126455515512999)) (node (lf 133603213615283) (lf 2007269) (lf 1015875) (lf 133603213615283))) (node (node (lf 44532435656719) (lf 127008023060679) (lf 1121530463204868280) (lf 44532435656719)) (node (lf 17594266632214) (lf 132505178546321) (lf 100065759117336) (lf 17594266632214)) (node (lf 11745468587) (lf 121510733439131) (lf 12214337590) (lf 11745468587)) (node (lf 30790016876566) (lf 66528037642343) (lf 133055269191766) (lf 30790016876566))) (node (node (lf 3422773267) (lf 1663051) (lf 2040049) (lf 3422773267)) (node (lf 35736342732825) (lf 14564368595) (lf 100066027552796) (lf 35736342732825)) (node (lf 15906349229) (lf 121510733455517) (lf 117660227125306) (lf 15906349229)) (node (lf 101717107974297) (lf 129758144512202) (lf 136354475212896) (lf 101717107974297)))) (node (node (node (lf 109962438246537) (lf 1548349) (lf 16175177905) (lf 136355683172466)) (node (lf 88520954929289) (lf 1695823) (lf 3318163) (lf 88520954929289)) (node (lf 1876137) (lf 118761685827734) (lf 14630469662) (lf 1876137)) (node (lf 62126769446929) (lf 1859683) (lf 16241279040) (lf 62126769446929))) (node (node (lf 1171471) (lf 811075) (lf 134706483601589) (lf 1171471)) (node (lf 14698373275) (lf 62128917192721) (lf 113259361976336) (lf 14698373275)) (node (lf 12416524455) (lf 136903762043081) (lf 117659421818926) (lf 12416524455)) (node (lf 3825639475) (lf 57181517430822) (lf 15369617486) (lf 3825639475))) (node (node (lf 114908697059465) (lf 126458200129735) (lf 1024059) (lf 114908697059465)) (node (lf 1318945) (lf 8855446076609906933904) (lf 117657945423896) (lf 1318945)) (node (lf 15772000427) (lf 990912328639266970) (lf 119858981978166) (lf 15772000427)) (node (lf 101717107859607) (lf 136904835915977) (lf 15369715802) (lf 101717107859607))) (node (node (lf 116560313417877) (lf 129207314784459) (lf 3162371) (lf 116560313417877)) (node (lf 35736342700049) (lf 14832836821) (lf 113260167282716) (lf 35736342700049)) (node (lf 26391433527310) (lf 1008927827197329612) (lf 15369453626) (lf 26391433527310)) (node (lf 136901614297241) (lf 1941613) (lf 16108003440) (lf 136901614297241)))) (node (node (node (lf 1400973) (lf 68723839311901) (lf 1990771) (lf 1400973)) (node (lf 7969714099905612644488) (lf 43435675926542) (lf 3244397) (lf 7969714099905612644488)) (node (lf 125356406571176) (lf 53332287348809) (lf 15704342558) (lf 125356406571176)) (node (lf 132503030849705) (lf 133056343867619) (lf 14362001475) (lf 132503030849705))) (node (node (lf 25840603750407) (lf 1876169) (lf 66528238960728) (lf 25840603750407)) (node (lf 121508719763613) (lf 123709085573321) (lf 128652524994576) (lf 121508719763613)) (node (lf 11879653513) (lf 136903762026649) (lf 15369355310) (lf 11879653513)) (node (lf 12685090997) (lf 128108608413863) (lf 133054732320846) (lf 12685090997))) (node (node (lf 7674566190327676371080) (lf 14564270279) (lf 876635) (lf 7674566190327676371080)) (node (lf 53328528793629) (lf 120410953392339) (lf 126454038577176) (lf 53328528793629)) (node (lf 15772115115) (lf 53332555816989) (lf 128655075131446) (lf 15772115115)) (node (lf 101167352037526) (lf 9150634525732254580904) (lf 133055537627226) (lf 101167352037526))) (node (node (lf 47832447000599) (lf 15772278987) (lf 3326211) (lf 47832447000599)) (node (lf 87046201075363972785569808) (lf 16443416725) (lf 128653330300956) (lf 87046201075363972785569808)) (node (lf 96218744414351) (lf 1008927826794610844) (lf 133053390143546) (lf 96218744414351)) (node (lf 1531963) (lf 132507057873101) (lf 1876092) (lf 1531963)))) (node (node (node (lf 1663119) (lf 103915929829532) (lf 134156727894226) (lf 1663119)) (node (lf 7969822190145161560200) (lf 114363102445710) (lf 83572547584016) (lf 7969822190145161560200)) (node (lf 127005338443943) (lf 66526963769417) (lf 1015838) (lf 127005338443943)) (node (lf 1466419) (lf 893029) (lf 15704342595) (lf 1466419))) (node (node (lf 13892722831) (lf 1630279) (lf 16712114393) (lf 13892722831)) (node (lf 8117414157133615939724) (lf 132505178595473) (lf 9664692240) (lf 8117414157133615939724)) (node (lf 15637749897) (lf 9150593986187708924056) (lf 133052584837166) (lf 15637749897)) (node (lf 16443220149) (lf 1044962122311188646) (lf 123159664394326) (lf 16443220149))) (node (node (lf 7674638256168252833928) (lf 15638077641) (lf 8389566525) (lf 7674638256168252833928)) (node (lf 35736342749201) (lf 119861130461395) (lf 136349643374616) (lf 35736342749201)) (node (lf 15906218155) (lf 68725987057693) (lf 12214829110) (lf 15906218155)) (node (lf 66524816023607) (lf 7315742763) (lf 126458870415456) (lf 66524816023607))) (node (node (lf 47832446984199) (lf 14027432139) (lf 3350935) (lf 47832446984199)) (node (lf 123705863905425) (lf 48384350666774) (lf 10469998620) (lf 123705863905425)) (node (lf 96768768655502) (lf 53332488683552) (lf 13825065024) (lf 96768768655502)) (node (lf 103916399648939) (lf 1080994217999302828) (lf 15436054630) (lf 103916399648939))))) (node (node (node (node (lf 92919001391241) (lf 103366643826842) (lf 62129386946608) (lf 133057014022256)) (node (lf 1253401) (lf 15906611405) (lf 3162443) (lf 1253401)) (node (lf 10773348927599370633250) (lf 118211661586583) (lf 548894) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 15101304993) (lf 15435874368) (lf 35737416622097))) (node (node (lf 10537279629) (lf 581699) (lf 68727597867123) (lf 10537279629)) (node (lf 12550643867) (lf 62128917192783) (lf 102264245534736) (lf 12550643867)) (node (lf 126456052383911) (lf 123709622509769) (lf 11677466670) (lf 126456052383911)) (node (lf 133603213631667) (lf 1892455) (lf 117661569302606) (lf 133603213631667))) (node (node (lf 79724190736521) (lf 127008023109831) (lf 1024115) (lf 79724190736521)) (node (lf 17594266632206) (lf 8855446076609906966728) (lf 102264782405656) (lf 17594266632206)) (node (lf 129204361732267) (lf 120960977617098) (lf 12214362166) (lf 129204361732267)) (node (lf 30239925518358) (lf 108807456308923179341512744) (lf 136353804124246) (lf 30239925518358))) (node (node (lf 5570256915) (lf 58829979639883) (lf 2040033) (lf 5570256915)) (node (lf 35736342732817) (lf 14832804051) (lf 102265050841116) (lf 35736342732817)) (node (lf 15906218125) (lf 121510733389981) (lf 119859250413626) (lf 15906218125)) (node (lf 136901614297269) (lf 129758144512170) (lf 15033401440) (lf 136901614297269)))) (node (node (node (lf 109962438312073) (lf 35738222026781) (lf 16175145137) (lf 16241361010)) (node (lf 119307280490633) (lf 43985767317574) (lf 3162467) (lf 119307280490633)) (node (lf 1482925) (lf 118211594469526) (lf 15033171998) (lf 1482925)) (node (lf 97318524526737) (lf 106994141370980030466244642) (lf 16643981376) (lf 97318524526737))) (node (node (lf 25840603766799) (lf 11953940565911115726914) (lf 1103514964915290292) (lf 25840603766799)) (node (lf 1286173) (lf 123709085573325) (lf 119856431841296) (lf 1286173)) (node (lf 11342766217) (lf 119311441666201) (lf 119858445107246) (lf 11342766217)) (node (lf 12416622771) (lf 56631426072614) (lf 126457662455886) (lf 12416622771))) (node (node (lf 114908697043081) (lf 1646665) (lf 942187) (lf 114908697043081)) (node (lf 18144022470681) (lf 8855446076609772716176) (lf 119856968712216) (lf 18144022470681)) (node (lf 12550791339) (lf 120410617757850) (lf 123157516910646) (lf 12550791339)) (node (lf 100617327796375) (lf 136904835915945) (lf 126458467762266) (lf 100617327796375))) (node (node (lf 1237015) (lf 14698520779) (lf 3187075) (lf 1237015)) (node (lf 53328528744465) (lf 16443449557) (lf 119857237147676) (lf 53328528744465)) (node (lf 26391433494542) (lf 1008927827197329564) (lf 126456320278586) (lf 26391433494542)) (node (lf 136901614280857) (lf 68727060930667) (lf 16242221170) (lf 136901614280857)))) (node (node (node (lf 1663117) (lf 103916399665309) (lf 134706483716307) (lf 1663117)) (node (lf 7969822190145161576596) (lf 114912858267791) (lf 3285391) (lf 7969822190145161576596)) (node (lf 1368103) (lf 66526963769431) (lf 16107044894) (lf 1368103)) (node (lf 132503030849681) (lf 133056612303075) (lf 14630469699) (lf 132503030849681))) (node (node (lf 43433863536647) (lf 1745101) (lf 66528238829624) (lf 43433863536647)) (node (lf 121508719730837) (lf 132505178595529) (lf 131951059927056) (lf 121508719730837)) (node (lf 15637815465) (lf 123709622395033) (lf 126455514972206) (lf 15637815465)) (node (lf 12416622741) (lf 127008828350631) (lf 136353267253326) (lf 12416622741))) (node (node (lf 7674638247921714299016) (lf 15638012103) (lf 876603) (lf 7674638247921714299016)) (node (lf 18144022437905) (lf 133605092925651) (lf 128653061865496) (lf 18144022437905)) (node (lf 7315234859) (lf 68725718605853) (lf 131953610063926) (lf 7315234859)) (node (lf 100617260679318) (lf 9150666052578913616040) (lf 136354072559706) (lf 100617260679318))) (node (node (lf 47832446984211) (lf 15772377291) (lf 3178785) (lf 47832446984211)) (node (lf 88521223381137) (lf 1761367) (lf 131951865233436) (lf 88521223381137)) (node (lf 96768768688294) (lf 1843297) (lf 136351925076026) (lf 96768768688294)) (node (lf 4094124075) (lf 132507057873069) (lf 128658296356966) (lf 4094124075)))) (node (node (node (lf 1400987) (lf 35738154893360) (lf 134156727894194) (lf 1400987)) (node (lf 1269787) (lf 113813011087502) (lf 85771570872336) (lf 1269787)) (node (lf 127005875314855) (lf 66526963769369) (lf 12482723875) (lf 127005875314855)) (node (lf 92487031319405306755432466) (lf 1876195) (lf 16107044931) (lf 92487031319405306755432466))) (node (node (lf 113811198713999) (lf 56630687948871) (lf 16712114361) (lf 113811198713999)) (node (lf 8117414155484147122316) (lf 123709085556881) (lf 85772107743256) (lf 8117414155484147122316)) (node (lf 8560118009301034123400) (lf 1794139) (lf 136351119769646) (lf 8560118009301034123400)) (node (lf 1499191) (lf 127558852591782) (lf 15369683030) (lf 1499191))) (node (node (lf 1812127763) (lf 15638143177) (lf 8389501021) (lf 1812127763)) (node (lf 53328528793617) (lf 133055269994707) (lf 10201563160) (lf 53328528793617)) (node (lf 12685025453) (lf 123709890978005) (lf 12482773050) (lf 12685025453)) (node (lf 66524279136281) (lf 130307900334283) (lf 128657893703776) (lf 66524279136281))) (node (node (lf 118209782161559) (lf 14832738507) (lf 3178821) (lf 118209782161559)) (node (lf 123156108116120) (lf 47834259308566) (lf 11677319198) (lf 123156108116120)) (node (lf 96218677297294) (lf 53332488618016) (lf 14362001472) (lf 96218677297294)) (node (lf 103916399648923) (lf 1974385) (lf 131957099724906) (lf 103916399648923))))) (node (node (node (node (lf 110511187435657) (lf 103366643761306) (lf 16175177961) (lf 136355548954736)) (node (lf 101715094462613) (lf 15906480269) (lf 3244363) (lf 101715094462613)) (node (lf 1417385) (lf 118761685926086) (lf 13825064990) (lf 1417385)) (node (lf 62126769446959) (lf 15101272273) (lf 15704342592) (lf 62126769446959))) (node (node (lf 95118293082253) (lf 614467) (lf 136905641320661) (lf 95118293082253)) (node (lf 14698127515) (lf 53331750412305) (lf 9664200720) (lf 14698127515)) (node (lf 7046897705) (lf 136904298930391) (lf 11677491246) (lf 7046897705)) (node (lf 102266796671155) (lf 57181517660230) (lf 119860592590926) (lf 102266796671155))) (node (node (lf 114908697059469) (lf 117661570236615) (lf 1024107) (lf 114908697059469)) (node (lf 17594266599438) (lf 8855378520966094717072) (lf 10201071640) (lf 17594266599438)) (node (lf 12550774955) (lf 120960977617050) (lf 113261912113206) (lf 12550774955)) (node (lf 101717107957927) (lf 132506789404873) (lf 14362312790) (lf 101717107957927))) (node (node (lf 117108525703317) (lf 12175328519691929477186) (lf 1974497) (lf 117108525703317)) (node (lf 53328528777233) (lf 16443416787) (lf 10469507100) (lf 53328528777233)) (node (lf 1433647) (lf 123709890928797) (lf 123157785346106) (lf 1433647)) (node (lf 101717107875993) (lf 129758144315562) (lf 15436914790) (lf 101717107875993)))) (node (node (node (lf 1171597) (lf 68723839311931) (lf 16174948529) (lf 16644014200)) (node (lf 119309428007061) (lf 43985767317518) (lf 3342691) (lf 119309428007061)) (node (lf 1876141) (lf 1777753) (lf 1875998) (lf 1876141)) (node (lf 132503030849709) (lf 133606435250403) (lf 1015872) (lf 132503030849709))) (node (node (lf 43432789811215) (lf 1679561) (lf 1117027413064843444) (lf 43432789811215)) (node (lf 103914386186389) (lf 132505178595533) (lf 123154966773776) (lf 103914386186389)) (node (lf 15637749927) (lf 136903762043033) (lf 123156980039726) (lf 15637749927)) (node (lf 12685058227) (lf 128108608643271) (lf 128656685744206) (lf 12685058227))) (node (node (lf 114910844559497) (lf 7047159881) (lf 942171) (lf 114910844559497)) (node (lf 18144022470673) (lf 1728595) (lf 123155503644696) (lf 18144022470673)) (node (lf 129205167055019) (lf 1810525) (lf 15369420854) (lf 129205167055019)) (node (lf 101167352135846) (lf 136904835670185) (lf 128657491050586) (lf 101167352135846))) (node (node (lf 30238650343447) (lf 129207314800843) (lf 3227907) (lf 30238650343447)) (node (lf 53330676293657) (lf 16443482325) (lf 123155772080156) (lf 53330676293657)) (node (lf 25841342136334) (lf 1008927827197264028) (lf 128655343566906) (lf 25841342136334)) (node (lf 136901614182553) (lf 68727060930637) (lf 16644874360) (lf 136901614182553)))) (node (node (node (lf 1269903) (lf 103916399599773) (lf 134706483716275) (lf 1269903)) (node (lf 7969822186296669536392) (lf 114363102478534) (lf 3252619) (lf 7969822186296669536392)) (node (lf 56628540203047) (lf 53332287348761) (lf 16241279006) (lf 56628540203047)) (node (lf 132503030800529) (lf 827491) (lf 15033172035) (lf 132503030800529))) (node (node (lf 43433863667727) (lf 1876173) (lf 66527433523256) (lf 43433863667727)) (node (lf 8117288054694580748428) (lf 114912858284177) (lf 133050571571216) (lf 8117288054694580748428)) (node (lf 12416524425) (lf 136903761928345) (lf 128654538260526) (lf 12416524425)) (node (lf 16443187381) (lf 127558852821190) (lf 13825441870) (lf 16443187381))) (node (node (lf 7674638256168252850316) (lf 13490512009) (lf 745531) (lf 7674638256168252850316)) (node (lf 35736342749209) (lf 133605361361107) (lf 131951596797976) (lf 35736342749209)) (node (lf 11879686315) (lf 68725987057749) (lf 133053121708086) (lf 11879686315)) (node (lf 1515577) (lf 1925227) (lf 14630748250) (lf 1515577))) (node (node (lf 47830836371463) (lf 5436448843) (lf 3178789) (lf 47830836371463)) (node (lf 123705863938201) (lf 48384350765126) (lf 133051376877596) (lf 123705863938201)) (node (lf 792729753094504590) (lf 53332555800657) (lf 12483264570) (lf 792729753094504590)) (node (lf 4094124059) (lf 1080994218402152620) (lf 131956831289446) (lf 4094124059)))) (node (node (node (lf 1663131) (lf 35738154893344) (lf 134156727763122) (lf 1663131)) (node (lf 32437673631771) (lf 1712209) (lf 9663922192) (lf 32437673631771)) (node (lf 127005875364007) (lf 123709622509781) (lf 1015843) (lf 127005875364007)) (node (lf 102816619602099) (lf 1908965) (lf 16241279043) (lf 102816619602099))) (node (node (lf 13892968591) (lf 118211393167559) (lf 16712016089) (lf 13892968591)) (node (lf 8117414157133615890572) (lf 132505178579089) (lf 10200793112) (lf 8117414157133615890572)) (node (lf 1400875) (lf 6241869851) (lf 11677958190) (lf 1400875)) (node (lf 30790016974886) (lf 127008761233574) (lf 128657222615126) (lf 30790016974886))) (node (node (lf 3422740499) (lf 14564270217) (lf 8389500989) (lf 3422740499)) (node (lf 53330676293663) (lf 133055538430163) (lf 10469228572) (lf 53330676293663)) (node (lf 15906250925) (lf 123709890977997) (lf 12482797626) (lf 15906250925)) (node (lf 66524816023605) (lf 130307900137643) (lf 131956428636256) (lf 66524816023605))) (node (node (lf 12215058583) (lf 15906480331) (lf 3227973) (lf 12215058583)) (node (lf 123156108116112) (lf 119311441748167) (lf 12214255646) (lf 123156108116112)) (node (lf 1450033) (lf 53332220182560) (lf 14630469696) (lf 1450033)) (node (lf 103916399583387) (lf 62129655578704) (lf 133056611369066) (lf 103916399583387))))) (node (node (node (node (lf 110512261243017) (lf 102816283967642) (lf 16175177937) (lf 16107143280)) (node (lf 119307280507029) (lf 8707854109071898132620) (lf 3277139) (lf 119307280507029)) (node (lf 1482921) (lf 118761685926038) (lf 14362001438) (lf 1482921)) (node (lf 62125695688721) (lf 1013430876934635680) (lf 16107044928) (lf 62125695688721))) (node (node (lf 112710479126669) (lf 680003) (lf 136905641320629) (lf 112710479126669)) (node (lf 120409073885339) (lf 62127843434513) (lf 9664225296) (lf 120409073885339)) (node (lf 11879653543) (lf 123709622509721) (lf 113261375242286) (lf 11879653543)) (node (lf 133053122248883) (lf 57181517660198) (lf 123159127523406) (lf 133053122248883))) (node (node (lf 97316511015049) (lf 126457663258823) (lf 1024091) (lf 97316511015049)) (node (lf 17044175241230) (lf 8855446076609906966672) (lf 113259898847256) (lf 17044175241230)) (node (lf 129205167038635) (lf 120960977551514) (lf 117659958689846) (lf 129205167038635)) (node (lf 101717107957911) (lf 132506789404841) (lf 123159932829786) (lf 101717107957911))) (node (node (lf 116560313385109) (lf 129206509478091) (lf 16644964576) (lf 116560313385109)) (node (lf 53330676293661) (lf 14295916693) (lf 10469531676) (lf 53330676293661)) (node (lf 26391433527334) (lf 123709890863261) (lf 12483076154) (lf 26391433527334)) (node (lf 136901614297257) (lf 129207784521898) (lf 15705350250) (lf 136901614297257)))) (node (node (node (lf 1269901) (lf 68723570860061) (lf 1085497268139327664) (lf 1269901)) (node (lf 6789122479188201341064) (lf 43985767284750) (lf 3309929) (lf 6789122479188201341064)) (node (lf 1876149) (lf 53332287348821) (lf 15435874334) (lf 1876149)) (node (lf 97318524493969) (lf 128658297356515) (lf 13825065027) (lf 97318524493969))) (node (node (lf 43433863553039) (lf 1745097) (lf 2039929) (lf 43433863553039)) (node (lf 121508719730843) (lf 114912858316945) (lf 126453501706256) (lf 121508719730843)) (node (lf 12416589993) (lf 123709622493337) (lf 11677769774) (lf 12416589993)) (node (lf 16443154611) (lf 128108608643239) (lf 131955220676686) (lf 16443154611))) (node (node (lf 6493974569610265067656) (lf 14027399367) (lf 942139) (lf 6493974569610265067656)) (node (lf 35736342749213) (lf 102158438020455122562727954) (lf 15369175064) (lf 35736342749213)) (node (lf 15772016811) (lf 68725987057755) (lf 126456051843126) (lf 15772016811)) (node (lf 101167352135830) (lf 8855486620552901755048) (lf 131956025983066) (lf 101167352135830))) (node (node (lf 47830836387863) (lf 14698537163) (lf 3293443) (lf 47830836387863)) (node (lf 53330676293649) (lf 14832803989) (lf 15369207836) (lf 53330676293649)) (node (lf 97318524477583) (lf 995415378645057692) (lf 131953878499386) (lf 97318524477583)) (node (lf 1116994424628740264) (lf 110016824868412175078228012) (lf 1015909) (lf 1116994424628740264)))) (node (node (node (lf 1400975) (lf 103916332548268) (lf 133605898215603) (lf 1400975)) (node (lf 7969822190145161576584) (lf 114363102478478) (lf 3187075) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 66526426882073) (lf 16643981342) (lf 100617059377319)) (node (lf 1080961228892078224) (lf 860261) (lf 15435874371) (lf 1080961228892078224))) (node (node (lf 11745239183) (lf 125358554317000) (lf 16712114409) (lf 11745239183)) (node (lf 8117414157133615939732) (lf 123709085573265) (lf 136349106503696) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 8265118743802991411352) (lf 131953073193006) (lf 15637881001)) (node (lf 12685058197) (lf 127558852821158) (lf 119861129461846) (lf 12685058197))) (node (node (lf 7674638256168252850312) (lf 14564335817) (lf 8389566557) (lf 7674638256168252850312)) (node (lf 53328528793625) (lf 133605361377491) (lf 133051108442136) (lf 53328528793625)) (node (lf 12684992683) (lf 68725987057741) (lf 136351656640566) (lf 12684992683)) (node (lf 35737953558553) (lf 7315742795) (lf 15369764960) (lf 35737953558553))) (node (node (lf 47832447049751) (lf 7315628109) (lf 3309875) (lf 47832447049751)) (node (lf 123705863938193) (lf 48384350765078) (lf 136349911810076) (lf 123705863938193)) (node (lf 96768768688270) (lf 53332488683600) (lf 548928) (lf 96768768688270)) (node (lf 3959775259) (lf 1067481769849749676) (lf 136354877866086) (lf 3959775259)))) (node (node (node (lf 1663147) (lf 35738154827808) (lf 133605831098546) (lf 1663147)) (node (lf 50029859676187) (lf 62127843434573) (lf 95667175669776) (lf 50029859676187)) (node (lf 100067236446375) (lf 136903762043093) (lf 100067235512366) (lf 100067236446375)) (node (lf 133602945179827) (lf 1941733) (lf 16643981379) (lf 133602945179827))) (node (node (lf 113261375783055) (lf 127007486189767) (lf 16712016057) (lf 113261375783055)) (node (lf 17044242358287) (lf 123709085524113) (lf 95667712540696) (lf 17044242358287)) (node (lf 102816082665643) (lf 121510733439179) (lf 102266795671606) (lf 102816082665643)) (node (lf 30790016974870) (lf 1908841) (lf 131955757547606) (lf 30790016974870))) (node (node (lf 5570224147) (lf 15638012041) (lf 8389369917) (lf 5570224147)) (node (lf 18143888220177) (lf 6241853525) (lf 95667980976156) (lf 18143888220177)) (node (lf 12684992653) (lf 123709890977949) (lf 113262180548666) (lf 12684992653)) (node (lf 66524816023577) (lf 129207851638955) (lf 133055940280416) (lf 66524816023577))) (node (node (lf 14362542231) (lf 14832771277) (lf 3260741) (lf 14362542231)) (node (lf 417827) (lf 119311441748119) (lf 12482723870) (lf 417827)) (node (lf 35737416622125) (lf 15101305049) (lf 15033172032) (lf 35737416622125)) (node (lf 102816351084699) (lf 62129655578672) (lf 136355146301546) (lf 102816351084699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x148a307c2d70609 0x1292308c1870312 0x1846308849f030a 0x8da309c2a30515) (w 0x93c14b461584ae 0xac0b446178536 0x186e0c182208c33 0xa5a30ec1150755)) (q (w 0xabc14b461f802e 0x188e1c683b48c43 0x10c2195c32b046d 0x77c11046258782) (w 0x18a609481ce8c4f 0xd0a315c1d90379 0x4b41e9462d84da 0x18c616b83428c5f))) (q (q (w 0xa62319c2790c29 0xad411b46358032 0x185c1244637855e 0x125424846398536) (w 0xfbe11583ef08fa 0x59a248c14d02f5 0x68c0e7463b822a 0x18fe14e837c8c7b)) (q (w 0x158a320c1850441 0xd1a321c45108a6 0x1916137829b002a 0x191e06e80d90959) (w 0x59a0dac1b50859 0x95c1844649830a 0xf041d4464b849e 0x10d61e084348c9b)))) (q (q (q (w 0x872327c1ab0349 0x4741db4651841a 0x195619a80988ca7 0x195e2b184470ae9) (w 0x196605180a50ac5 0xa5232dc2b1046d 0xd7432d465d8486 0xcae190832a8cb7)) (q (w 0x74a155c2ab046d 0xc4c2ab465f823a 0x1782330c54b0a8e 0x198e2a5857f03b2) (w 0x8aa2ddc5bb0221 0x17c4088447b88f6 0x199e01e817a8ccb 0x714334c01502f5))) (q (q (w 0x71609f82050402 0x106a335c26f068d 0x19be1cd866d8742 0x80c338c01b0401) (w 0x19d60a681728ce7 0xf8a33bc14d07c9 0x2cc0344679871a 0xa52177c1b705de)) (q (w 0x173233dc2990032 0x190e321856d08aa 0x5ea33ec11d0775 0x82c27c467f823a) (w 0xf042c3420b841a 0x83623184650b16 0x1a0626f82110a79 0x1a0e1cd83a10831))))) (q (q (q (q (w 0x1a1601e814b02ed 0x1a1e00e83e50725 0x1a2629483130a75 0x13b42f183530b8d) (w 0x55c0b083e486a7 0xe7c14083f88d17 0x8bc11982ca8d1b 0x1a3e108821c8597)) (q (w 0x1a4613082cd0695 0x1a4e0088017009d 0x1a56082810b03dd 0x1a5e2a481150b95) (w 0x80a34cc1990401 0xeaa34dc1ab0362 0x974004469d8226 0x17fc0ec85848d3f))) (q (q (w 0x11ac23480008d43 0x11ae0ed81c088d3 0x872351c2e306e1 0x76426c46a58412) (w 0x76429146a783ae 0xacc11b46a98a3e 0xe461cd83908d57 0x1ab600d801d07cd)) (q (w 0xf9a357c26d0535 0x882358c0170032 0x61420046b383b2 0x1ade0ec85008d6b) (w 0x5aa35cc3e90801 0x1b40df46bb822a 0x55c0ad81768d7b 0x1b0609381768d7f)))) (q (q (q (w 0x196a241c4970905 0x9b41a5465b86b6 0x1b1635282028d87 0x1b1e29b81830965) (w 0x1b1a364c165030a 0x76c2c546c78c22 0x1b2e11e830883b7 0xb5c1a546cd8646)) (q (w 0x1b461f584008d9f 0xa6a314c6290241 0xd741a346d38486 0x1b5e00a82968dab) (w 0xd0a36cc35d046d 0x83c27246db86ba 0x1b761748236841f 0x192e13f864b060e))) (q (q (w 0xc1a36fc23d0529 0xc8c11b46e184a2 0x9ec1a246e3863a 0x1b9e17182368dcb) (w 0xd12374c35b0db1 0x1bb61a186eb803a 0xf041ff46ef85ae 0x1bce139834a8de3)) (q (w 0xaaa1f5c3eb07f9 0x4a409042ab8562 0x18a631481d28563 0x74a37ac1b90859) (w 0x61c0b546f78346 0x1bee0d182068df3 0xe3a37ec1b90431 0x944122438f8736)))))) (q (q (q (q (q (w 0xdac119836c8dff 0xdb6154837c86d7 0x1062380c2d7060d 0xb541a2870385da) (w 0x1c1e13682948e0b 0x14cc11d85270556 0x1c2611c8531071a 0xc2a385c31506f1)) (q (w 0xac25046e18dc2 0x5dc363470d8a3e 0x1b941a546c782fa 0x1c3e0d1841e8dcb) (w 0xeea388c3b30721 0xfda389c259049e 0xa8c14643f78506 0x1c5e12a800a8e2b))) (q (q (w 0xcbe199832f046d 0x1c660d781b90401 0x30238dc02d0185 0x33425d471d813a) (w 0x2c02c471f8932 0x1c86121830a8017 0x1b5a360c6c102f5 0x68c20d46d7803a)) (q (w 0x14e416b852a8e47 0xa32392c443088e 0x312393c02d054a 0x1dc17c4729805a) (w 0x1cb603b80c08e57 0x1bea397c4470a79 0xf1c1db473182a2 0xa841be47338236)))) (q (q (q (w 0x1cd61a783788543 0x48239bc34d06f1 0xd641bc4739824e 0x1cf639584fa8e77) (w 0x14dc39fc3c10749 0x1d0e1c483a48e83 0xdea3a0c7410a65 0x1cbc2954745853a)) (q (w 0x1d2622485208e8f 0xd2c29e874b8152 0x9c4123474d8e8e 0x9cc3a3474f860a) (w 0x1ccc0d2474d8e9a 0x1d4612383048e67 0xdea3a9c2490529 0x13ec24f82a901b6))) (q (q (w 0x1d5e15184008eab 0x4823acc1210399 0xbd23adc1cd020e 0x3441bd475d8476) (w 0x29c27d84df06b2 0x149c15184490a42 0x14dc14082d70ea6 0xa0c13e834707e2)) (q (w 0x14ac16a82370a7a 0x14b4298874d0e5e 0x12fa3b0c4630ebf 0xa9c1fe476381f2) (w 0xe1c25f80f9093e 0x149c3ae830d062e 0x14f439285290ea6 0xfa413e82830502))))) (q (q (q (q (w 0xf043af874d059a 0x14cc3b0853b0a6e 0x8dc16a87468e4b 0x1d3439285310ec3) (w 0x127a392c75f08ca 0x4bc0e8475f81f2 0xdde15183768ecb 0x1d9e213819f0835)) (q (w 0x1da61f3801b068d 0xb5411b827d0506 0x1c94223852b071a 0x1c96298874d0a7a) (w 0xed223ec47d0455 0x18bc1de474d848a 0x187c1f3462f876a 0x9a436d476b84e2))) (q (q (w 0x1db609683ce8db7 0x14c411b874b0dc9 0x1d2e29e84470a56 0x10b2240c4810455) (w 0x1dbe20c841f035e 0xf923a0c7410a75 0x38410e477182a2 0x37427d477383be)) (q (w 0x187e30f83e48eeb 0x2a41a54777855a 0xf9400d834a8ef3 0x1d223a7c31f0e9e) (w 0x7fe1f2834b03fe 0x9b4293823b0c25 0x107429e81ff04c2 0x14dc3a78529084a)))) (q (q (q (w 0x14ac23184610a5a 0x1d2c29987250e5e 0xfb61f683fc8e93 0xf823a7c31d0ea1) (w 0x1df61f1877b803e 0x7fe295827303fd 0x1c943bfc41d0a7a 0x1d7c1c347818e5e)) (q (w 0x8723afc29d054e 0x32407b81df0d02 0x1d7c1c3849f097e 0x148c145829d054e) (w 0x14cc11d84650a6e 0xf4431f840e8ebf 0x13ec082815b01ba 0x148410080a70432))) (q (q (w 0x7fc20f844907be 0x14f43a487250a62 0x14dc397852b0a46 0x1d7c29686890c26) (w 0x18b413085270476 0x10a41768343068a 0x1d2429d874b0f02 0x14a4397852b0a66)) (q (w 0x7fc175877e83ff 0x7fe397874b0e4a 0xbac176862d0ea1 0x1cbc29581ff0f02) (w 0xd6c31641ff8e96 0x1cbe121830487a3 0x1d2633c838d0ef5 0x8720ffc72503fe))))))) (q (q (q (q (q (q (w 0x75c110474b83be 0x10ae1d0842a8ebf 0x10b20dac3a10369 0xe741e7442d8742) (w 0xf4e1ce83d2879f 0xfd21fcc39f07f1 0xbb437a43f5873e 0xe5e1cb83c28deb)) (q (w 0x66a132c22504c9 0x89c167419b81fe 0xe2e080838a859f 0x21e1c46f0001) (w 0x11b4000446f88e2 0x40e23a81028003 0x122a115c47f0455 0x1254000446d892e))) (q (q (w 0x11c624a847c8003 0xf0a115c4930455 0x122424043c38912 0x11be23c846e88eb) (w 0xe2e1ca82290715 0x1bd21c9c39b0725 0x6c34343958742 0x14c43b081fe88f3)) (q (w 0x1194231874088fb 0x1c2413483e10712 0xb5c134852907c2 0x8cc0ff87250e8e) (w 0x1c943a4447d88fa 0x71c327447d88fa 0xf0e1e1847688ff 0x11de29a84450a79)))) (q (q (q (w 0xb8c381447d88fa 0x106c172841e8903 0x122603b81be85cb 0x122e3088681043d) (w 0x124e25f86110c4d 0x19e05c81b700cd 0x19ca0dbc1b90ce5 0x1dc06244958346)) (q (w 0xc5c03782f6892f 0x3d424985228c4f 0x193e0ac83f88927 0x1bd61f0868787ce) (w 0xd1a381c75d0a65 0xb3417a470984da 0x1d86221853c8e83 0x1dfe23e877b8a72))) (q (q (w 0x3123c0c26f052d 0x9b437a478380de 0x1e1604d872c8deb 0x124e07b80c90925) (w 0xed2092c125072d 0xde21cbc241078a 0xed23c3c5230eea 0xe341cb47898482)) (q (w 0x1e2e0f081ce872f 0xf823c6c38d0edd 0x1ec184478f871a 0xbe402f82ce8f23) (w 0x92c115405f85ea 0x17c166848703fe 0x14e4292852f05ea 0x8dc16a81fe80bf))))) (q (q (q (q (w 0x494219422b8a62 0x9a41f041258862 0x2941a3424b87e2 0xa2e132828a859f) (w 0x8aa218c273059d 0x2941b8448784d2 0x9cc116822f0d9e 0x1b3a3c9c2d703fe)) (q (w 0x9cc1a34795814a 0xc09d47978152 0x1e660a883e68277 0x11242908273071a) (w 0x8b41fc479b8a7a 0x1e3c1f3872502b2 0x1e6c3bd479d871a 0x1da613987688f37))) (q (q (w 0x1e7e1de8253076d 0x11da3d0c2a306f9 0x112429e44778f36 0x8bc216479b8a42) (w 0xe3c1ef871903fe 0x1e8e0d1870f083a 0x3443d1872d0a3d 0x26c05384df09f6)) (q (w 0x11dc3cd83450686 0x1d6a3cdc5290ef6 0x80a3adc42d036a 0x10741b88395014e) (w 0x7fc0d1822d045e 0x111422485350a42 0x1cf23d1c3730a7a 0x14cc3d1851f0476)))) (q (q (q (w 0x1dec294868908ee 0x6e4216451f8f36 0x8ec3a0851e8e7b 0x1a2429484770a66) (w 0x6b40d344778e8e 0x14d228fc207040a 0x113c22585210f2e 0x1e6e23b86ef0a72)) (q (w 0x14d23d1c2610c25 0xdcc29e84450f26 0x1d1c23b879b0ef6 0x1d1e051820488ef) (w 0xb6c36d479382a2 0x1194296479b8466 0x122c29147a588ee 0x137c34087728917))) (q (q (w 0x148c071848a8d03 0x1d8a245c49f09be 0x127e291848b0d02 0xfe23b1c6230a65) (w 0x124c24f4773828e 0x11243cb85208927 0x111c29584450a6a 0xbbc339449f8a7a)) (q (w 0x75435480990346 0x1a3c06784fa8d53 0x122c25f80050d52 0xdfc23e853d0d02) (w 0x11f6291835f09be 0x122e1f3877307c1 0x14ac29d847d093d 0x14e42248521088e)))))) (q (q (q (q (q (w 0x11dc296853d0886 0xfb224fc7a50a6e 0x124c29d429f853e 0x1e9429b84770a5a) (w 0x9841a343ed893e 0x124e0d181cc88ef 0xdea24fc0690131 0xd8411b468186b2)) (q (w 0xa0c32746a986c6 0xdea327c3e107ce 0x120c23d47738546 0x47c1db447b8516) (w 0x1e9623085368907 0xf82319c2e10c65 0xc7c11b47a787e2 0xf243c4431f8652))) (q (q (w 0xed4128874c8f13 0xcd419882368f53 0xba413f86148663 0x1eae05980988c2b) (w 0xdea3d6c06f05f1 0x1dd629182a30eea 0xd3c1f684610a6e 0x8bc3bf47af8a7a)) (q (w 0x1ea417e81fe8eff 0x1ec6311838d04a2 0xb5c0ff82530609 0xf24243879c8f67) (w 0x1e763d7852c890f 0x8da3d7c06b0181 0x68c10147b584fe 0x1ee622285348f6f)))) (q (q (q (w 0xfb416b832903fe 0xca63bd84470a56 0xb34134878f0e05 0x14ac0ff87250456) (w 0x111c186825b0f72 0x1c0e19485290ef6 0xcd425f87ad09f5 0xc343a0830d03fe)) (q (w 0x1c0c3d885330476 0x14a4144877b07da 0xca629e87b90652 0x12fe11c823b0ec5) (w 0x17c242831108e1 0x14bc1ea84bf0516 0x17a145c4110a4a 0x104425f828b06ea))) (q (q (w 0xc3c14f847a80bf 0x14cc11d83770622 0x14bc1fd82a3090e 0x14a41df853d0a4a) (w 0xa2e29a852b0f66 0xa8c145845b07f9 0x11141df84610a6e 0x1dd4296428b8a7a)) (q (w 0x17a14fc3ed0f4a 0x1bbc294835706aa 0x14d4295829f069a 0x1e74145853d088a) (w 0x1dec1f6852d0652 0xa2e16c841880bf 0x17a14fc1a30eb1 0x1d4a02fc3ed08c6))))) (q (q (q (q (w 0x18b2187c29504a2 0xc343c3431185c2 0xe414d43298a5a 0xdde01c829686eb) (w 0xfb612186350cb9 0xd1a1fec1b90405 0xba418844718d52 0x11ee13387a68623)) (q (w 0x9b4243c6d7068d 0x14a63448786897f 0x1b72297c23d03fd 0xe43c0453384f6) (w 0x1a2605487308c6b 0x1bbe01c8271052d 0xb4c381c4250831 0x14be29783048ea7))) (q (q (w 0x8aa3acc2b50ddd 0xe43ac8297055e 0x111c295875504da 0x14b43bd853d0a6e) (w 0x14f43dc805f0a4e 0xabe13386208457 0x1aaa310c2670529 0x1ddc11b46ab855a)) (q (w 0x14bc16985310e4a 0x8ac230853a8a5f 0x8dc16981fe8e4b 0xb4c35541ff8a62) (w 0x19ea1f6c72f07da 0x99c0ff4755847a 0xacc3aa41ff8a5e 0x17c29387b903fe)))) (q (q (q (w 0x10bc29441ff8a7a 0x1dec296832903fe 0x1b9a0ffc7250456 0x294335422b84f6) (w 0x14ac1ac84df069a 0x14b40ff853d069e 0x18ba0ffc05f0a4e 0x47a159c3b504b6)) (q (w 0xa0411b4329824e 0x14a611f839089bf 0x11f2296c23d0c1d 0x148429584bf0706) (w 0x111422484470a6a 0x119423185370a76 0x1dfc15587610a72 0x14c402f852703fe))) (q (q (w 0x8f4182405f8a7a 0x11f61c483a683ff 0x12fe12d813307a5 0xfe2290c38d0c5d) (w 0xde2293c42d0216 0x9b42a8452f8cc2 0x14c622384450a92 0x154229ac0dd09f9)) (q (w 0x10240bb453788a2 0x1cdc1a3453b87ca 0x18be0a582048a7b 0xc22373c13d02d1) (w 0x77c2ab4725864e 0x1d860a682068eb3 0x87a3b1c38d07cd 0x112429f47758312)))))))) (q (q (q (q (q (q (q (w 0x85410981108eef 0x1dfe0c2821e8ef7 0x40e0bf81810205 0x5fe1b38365046d) (w 0x81a0c0c0cf043d 0x4423c0c205035a 0x5bc19447878a9a 0xbac17084188653)) (q (w 0x1e960c981768f3b 0x1e723d3c14d0409 0xf414d479d871a 0x1ec617082d88f5b) (w 0x1ece360812302f5 0x5e236cc2e90db1 0x4c438b47b98326 0x48a38bc05100aa))) (q (q (w 0xe3434347bb825a 0x96c11b46878f1e 0x1ea61c6879d0f52 0x30a3dec11902e5) (w 0xcb426647bf813e 0x13723e0c1d70cc6 0xa043b540e581ca 0x1f0e0d682188ed7)) (q (w 0x7c1a347c582b6 0xd1c17187b48f8f 0x1f2612787b58696 0x107c20c81af0349) (w 0x1f3600d87b28f97 0x18ce14c86330611 0xc2c1838251048d 0x1f3e16b841e848f)))) (q (q (q (w 0xb5c20c81af083d 0x1f440d2841e8fa3 0x52c28f47d385ae 0x1f5e08e81d08fab) (w 0xed41de812d023d 0x1f063e0854a8fb3 0xa5a3edc2390755 0x8da3e4c29b0f92)) (q (w 0x90c3ec47dd8482 0xeae1c483aa8fbf 0x1d7a1ffc3bf07fd 0x18cc39047e1830a) (w 0xea2319c2430da6 0x5841fc43a9822a 0x1f9612083088fc7 0xf923f3c18502d1))) (q (q (w 0xc3418447e98dce 0xb6c17183468fd7 0xb8c16d47ed8ef2 0x1fbe08a85d885b7) (w 0x922235c07108d5 0x9f41f347f184a2 0xd424e427d87c6 0xac25447f3805e)) (q (w 0x100a3fac7f30a0a 0xd406247f7854e 0x1fbe3f7854a8ff3 0xbda3fdc18502d5) (w 0x36c25247fd80ee 0x1b523ffc57f0a02 0xfcc1f146d584d2 0xf8c3f182049003))))) (q (q (q (q (w 0xd428047e384fa 0x1e8c1f348038af2 0x20162f581108f47 0x5da403c5690221) (w 0x202e1028809802a 0x20362868111027e 0xb720e2c15b0389 0x1434088480f85c6)) (q (w 0x204e15386d09023 0x442236c46d0715 0xb940da48158b02 0x48c0b941b58836) (w 0x2066232857e902f 0x15ea40dc38d0779 0xeda40ec5830476 0x6c4100481f871a))) (q (q (w 0x4bc09481729043 0x209617182d89047 0x1afe09f86bf0409 0x16ba0d5c1ab1041) (w 0x13e2410c2a50552 0x17521a8c34f06a2 0xd461a884eb06b2 0x1b3a413c23b0a89)) (q (w 0x4a40bc48298032 0x20b60a683e69057 0x20be116822f06dd 0x16d21a8c35106a5) (w 0x1f41834353888a 0x20ce1e083a69063 0x20d60a5803702ed 0x20de15d82bf046d)))) (q (q (q (w 0x574082810b1019 0x56c404480d82c2 0xb2241cc201040e 0x1422163c2c7045a) (w 0x143428c84470dd2 0xb0616082368593 0x142241dc0a70689 0xab4310483d869e)) (q (w 0x96c1288622855b 0x210608d81a4907f 0x9c43c7838d0ed5 0x118413886871087) (w 0x211e1e583b6908b 0x142c424c31305e9 0xb34138868708ca 0x1ccc408484b8a0e))) (q (q (w 0xf9c343815902a2 0x1462399c38d0f1e 0xf4c241484d888e 0x10a41388732909f) (w 0x8dc172884b0832 0x8fc42285171086 0x8e41c6850d0486 0x211609b81d09087)) (q (w 0x14223d1c7a30a15 0x2136139884b909a 0xb4c20c84290e65 0x1cce1c6823305ca) (w 0x67c428c1b5039d 0x214e08383d30906 0x69408d8845076d 0x214c21688110836)))))) (q (q (q (q (q (w 0x8dc1f8876f0606 0x53c0a882450e66 0x1e3c0ac88430a1a 0x1cce1c6884d07ce) (w 0x59c3fa817d00a5 0x53c00884fb02da 0x21341f3813d0d62 0x44c4218255049e)) (q (w 0x1cce1c687330f3e 0x1e8a422c1d10349 0x144c282823908c6 0xe3439981491002) (w 0x112427f47a39086 0x1df41fc827d02a2 0x14641c687a308c2 0xf1411b47338e66))) (q (q (w 0x8b434343c587e2 0xb9421383c507a6 0x1f64408819f0836 0x7c0a781490f1e) (w 0xe341de812d0a1a 0x1f620a4c7330c46 0x20340d2442782ca 0x1be23d1c10b023a)) (q (w 0x9c4029849d0fea 0x1ccc1de81130d62 0x13ec1c6814907ce 0x97c216841b0f46) (w 0x4b41e9822f04b2 0x144c3998623077a 0xfe40b1815d0216 0xe340a483e304fa)))) (q (q (q (w 0xb54223850889f7 0xf2411b84250832 0x52413e87330c46 0x146427d850d071a) (w 0xf8c3998623080a 0xa5a0a4c38d0292 0x112428c440584da 0xc5c266442589fe)) (q (w 0xc542f044fb8626 0x132227dc4fb09b2 0xb122dcc5b90636 0x170a162c22f0466) (w 0x168a27dc4fb0b72 0x1d422dcc4c7062a 0x5ca399c30504a6 0x14523d1c179002e))) (q (q (w 0x10340bb480d8292 0x22408c6d70036 0x3bc285484384aa 0x1512077c647093a) (w 0x1512323c5530546 0xc8c36c484d806a 0xfde1cf83f68db3 0x1ffa3b6c39d0ed9)) (q (w 0xe6c23c40ef81de 0xf161cf83c488f3 0x1cea341c6830edd 0x3b43a5473b81ce) (w 0xb94216841a8e97 0x1dbe0ea868e885b 0x1f223ffc2450c45 0x53c0bb485384da))))) (q (q (q (q (w 0xe6c1cf877c90ab 0x16d411d85f88efb 0x216600d880890af 0x216e1db879f07a5) (w 0xe4242ec01f052d 0xa9c2d3485f882e 0x9f41fc4861895a 0x17b4088486387c6)) (q (w 0x219e368858c90cb 0x9c431c48698b0a 0xe4c20b834a90d7 0x21be03d81ce90db) (w 0xe3a438c1a30369 0x68c249842d0236 0x21d61b386e290e7 0x44243bc39b0221))) (q (q (w 0x5344054879833a 0x21f616b841890f7 0x1de243fc0a7068d 0x85443c488184e6) (w 0x802441c207040a 0x1b4428c48858346 0x22262218518910f 0xc1c18582510db9)) (q (w 0x68c0ce842a9117 0x223635884908857 0x223e431815d07c5 0x216a448c1870939) (w 0x4740e648938266 0x217600b885c912b 0x144244bc23b0a09 0x111428a88998292)))) (q (q (q (w 0x208c43b489b8886 0x79c43b489d8356 0xff4391489f83c6 0x6c00f86ce87fb) (w 0x228e23284d49143 0x442452c0190695 0x16a408848a78bce 0x16ac08a85449153)) (q (w 0x22b615e82369157 0x22be227844b0ad9 0x132603b806d0991 0x130c27f806f0ac1) (w 0x130403785469163 0x179408844c98992 0x1b9444583448a8f 0x96c30745e585ae))) (q (q (w 0x95c307425b84a6 0x9bc39948b3849e 0x14cc240860f075a 0x1b94367825b046e) (w 0x702299c2d7068a 0x11242f1473380ee 0xf9c42f8206916b 0x217e3bc80a902a2)) (q (w 0x22de2ed84450bc5 0x22d42b283a310be 0x171c22385e2916b 0x176a45ac8b51173) (w 0x111c22285c704e6 0x1c8a45ac8b50bc6 0x11aa438c8710876 0x1024447446b822a))))))) (q (q (q (q (q (q (w 0xa141fc488f87c6 0x22ee01a85a6850b 0x161a45ec02b0189 0x143a308c6c90c22) (w 0x1072364c4d101aa 0x8ec14748bf8346 0x230e13983e69183 0x202a1aac35508e9)) (q (w 0x202a23ac14d111e 0xf8c431888f02c2 0x110c2e048c5829a 0x23262248560918f) (w 0x68c21681510e31 0xc6415048cb8e46 0xc661ab83548543 0x224a1aac11d0f45))) (q (q (w 0xd5e1aa8653023a 0x1c2241cc14b1071 0x1c642164709814e 0x224e104821a8e33) (w 0xfba464c8c90b89 0x1ac442a427784ee 0x215601e817687df 0x217a466c2610e29)) (q (w 0x105c1f3485f84e6 0x2a44408273040e 0x16f40a884470b6e 0x171422288c90b8a) (w 0x16f615c86ee8b6f 0x16de2e285b7118d 0xf922e2c119108d 0xf92133c3f104ce)))) (q (q (q (w 0xb62423c3f104d2 0x11a2463c41f05ca 0x132428340a18142 0x1ac400d87c888d3) (w 0x5741f248c987ce 0xaf416048cf82aa 0xb061e08402857b 0x23460d681b10399)) (q (w 0x872469c02f02d1 0x111c2e648d583b2 0x110c2e845cd888a 0x66e1e1819a8ba3) (w 0xbea1e1c14b0e8d 0x66a3a3c223044e 0x87a030c0ff00c2 0xc343fe40ff8306))) (q (q (w 0x235e01e86c08337 0x17f22e8c4470ba1 0x13a246cc4450886 0x8ec30e48db8422) (w 0x237e0cc848891bb 0x312470c035092d 0x140402f88e39006 0x239e014849691cb)) (q (w 0x208425482a30965 0x1754226860a9043 0xf2c1dd45d18ba2 0x8140b087c291d3) (w 0x23b6222855891d7 0x152a477c2ed0855 0x62c0bb48f1892e 0x13f247ac13f11e7))))) (q (q (q (q (w 0x1d64260484d909a 0x76c26247598d4e 0x1c425e41db8d4e 0x5e2353c2f30992) (w 0x190247bc18f022e 0x125c2a948f983b2 0x1d5e0c2875691f7 0x23f62d284510b59)) (q (w 0xf92469c18311a5 0x1efc27248ff84e6 0x20f641e85189203 0x240e27e88d50a2d) (w 0x1752482c23b0751 0x46c24949078892 0x242e22f821c9213 0x442486c3130e69))) (q (q (w 0x11242b741af835e 0x9c05a490f8c0e 0x244e03280b49223 0x1154483491586c2) (w 0x7840cf886e920f 0x24660118050922f 0x246e34583f907c9 0x247630384450bf5)) (q (w 0x17342ea84510c01 0x181c22385ce8b9b 0x15140ec85b2923f 0x248e03280989243) (w 0x482492c0e709d1 0xf3411b41218256 0x249e06884e4879b 0x229a494c1550221)))) (q (q (q (w 0x1802495c80708a6 0x8ec395492d8896 0xc4c17c472b8626 0x114c27f492f8476) (w 0x36c24d49318a22 0x11442e940db81a2 0x224428944518bfe 0x15b6224856c9123)) (q (w 0x24ce22984450ae9 0x24d629f84530aa1 0x24de28884450a31 0x36e06d80e50939) (w 0x3962af803509fd 0x1c7232bc9070cad 0x1154284493981a2 0x1124332493b89fe))) (q (q (w 0x1124305493d900e 0x15c24a0c44f127f 0x25064a085750886 0x172a4a1c4470955) (w 0x250c25c4945888e 0x251e06684ec9287 0x131204ac0810129 0x12f24a4c0dd01ae)) (q (w 0x4424a5c0dd01da 0xd43c1494d8bd2 0x253e398838e8f07 0x232a2b6c9330ad9) (w 0x24b430548cb871a 0x105c32748d991b2 0x1802496c3470696 0x1b42300c9330ada)))))) (q (q (q (q (q (w 0xa9425a49338552 0x9c41ba49518b62 0x254e1ce83b486eb 0xce24aac2430611) (w 0xce6183830b04a2 0x1272180c3010dfd 0xb6c44049339266 0x255e2e888d90f2e)) (q (w 0xa124acc4430cc9 0x594308416382c6 0x14ce1ce8532850b 0xff2308c1bb0d4d) (w 0xe6413b43fd833a 0x3fe06c80fe84ef 0x21ca1ccc0d91179 0xe3420c46a7820e))) (q (q (w 0x204601e881090e7 0x1fb245ec9571281 0x1bc42e749578032 0x5660ac811092b7) (w 0x143a45ac8b50bb1 0x8ec2af4897912e 0x34c24d495d8ad6 0x1c7e38f84bc92bf)) (q (w 0x257e38f80cb12bd 0x218a4b0c2a71181 0x45c33a486382c2 0x158418985648ceb) (w 0x108e21184da8ac3 0x36c25689470a15 0x251e01e886a81b7 0x258e30184430c0d)))) (q (q (q (w 0x1d424b2c4430c19 0x259e16b86db0dc6 0x1fe230cc1870c31 0x256c2e9496980d6) (w 0x137406f849c92b7 0x201a06fc95f0e3e 0x15842b9471f91ee 0x201e09f81108ac3)) (q (w 0xe3a47bc1170f45 0x2024414495f84e6 0x23024b5c8a102ee 0x252c280496d8546) (w 0x3b4261494b9292 0xff4216496f8ab6 0x25c60d18731071e 0x3444b880a309c9))) (q (q (w 0x28c4b849738a02 0x39c06e84dd12eb 0xe4435497392e6 0x25e61b9846692ef) (w 0x1622373c6e7040d 0x249c280497b889e 0x230e0a788c2924f 0x25f62ad84550af9)) (q (w 0x249c07380dd09b9 0x15e406e8504924f 0x160c06e850e92ff 0x260e05189269303) (w 0x1a7e049869f011d 0x5a24bec0dd12f9 0x111c3064985806a 0x2626224860c930f))))) (q (q (q (q (w 0xe2434e498b8ae6 0xbc405d469d82f6 0x1e9601b87a4931b 0x23da4c7c18d0221) (w 0x223c1f748f78322 0x45c0b943ef829e 0x25c432b49918322 0x20742bc49938ba2)) (q (w 0x2656189853c903b 0x265e46c87971281 0x264c4a0888111b1 0x266419f87989333) (w 0x264c46c8941132e 0x25c430049978722 0x264c3798999932e 0x266e35582948de7))) (q (q (w 0x257642b844912b9 0xb5c2db82731329 0x26644cb89930de6 0x16341ac84e48de7) (w 0xe4435686f286b3 0x5431c499391b2 0x6c38c4995803a 0x264c37981a30e46)) (q (w 0x180238cc643071e 0x1c6437989978152 0x41c0d5829e8e33 0x28c339868b0432) (w 0x6ae0d1801d0036 0x264c38c86f30cae 0x5400d853a9333 0x1bcc4cc853b803a)))) (q (q (q (w 0x16d24ccc71912f2 0x39401a899d8892 0x1094061899f884a 0x101c20249a190d6) (w 0xdc411782e90ea2 0xfc44d082d70686 0x5400d80a507ca 0xdcc0d5805f003a)) (q (w 0x1c644bc86f30136 0x1c6429d89991326 0x24ea0d5c9790de6 0x6ac4b9840792fa) (w 0x110c2c646f38ba2 0x222428a47198b12 0xa52444c71901ba 0x156a49dc2b904de))) (q (q (w 0x22240d5497b92f6 0x8ec49d85049113 0x113c27f493b8472 0x25f6224858c889f) (w 0xd2c139838f0d05 0x26664be855a9327 0x266406e893b05e9 0xb3416b85b70626)) (q (w 0x32401189151326 0x249c1b980ef1296 0x25e444489731302 0x249c05281ab0de6) (w 0xda20d5c1ab0de6 0x1445646f38902 0xdc349891500aa 0x22260c987a50046))))))))) (q (q (q (q (q (q (q (q (w 0x182231ac2b90c69 0x262a456c1ab12ca 0x22b60d588ad12e2 0x1fb248ac14b040d) (w 0x2a41a347ed8152 0x9bc243426b84d6 0xace4a982b2890f 0x1fb249dc2d10555)) (q (w 0x1844234495384de 0x1a0c115864e88d3 0x1f7430746118902 0x25c60a587b28fbb) (w 0x18c24b9c24f0609 0x58c1f2497984e6 0xe6c1cf83e09317 0x25c0d980689327))) (q (q (w 0x76c2a049a18122 0x364067849a9347 0x269601684b88937 0x130c251806d0e51) (w 0x269e06480f501ee 0x16124bfc97f0b4d 0x15f24d4c5db01ba 0x14424d5c50901ba)) (q (w 0x33c27549ad9352 0x32c28049af8a12 0x12ea065c4e5098a 0x3743b949b181aa) (w 0xa0c240836e9367 0xda24dac749071a 0x171a4dbc22d045e 0xa0c37949b99356)))) (q (q (q (w 0x10b2379c749071a 0x1aea3a4c10f0736 0x35c3b949bb830e 0x26fe3b9850a937b) (w 0x12a24d8c0cf1361 0x12a62bc850501b2 0xe6c084839d0905 0x13b4067850a9383)) (q (w 0x144a276c9270afe 0x1f62493c5050546 0x15e24e1c38d0482 0x204c2524925924a) (w 0x12f407084dc9027 0x16d2065c0cb1362 0x33c49b40e191b6 0x1d3e171874e91b7))) (q (q (w 0x26c63fa828502d1 0xa0c13d87710cad 0xdac4da874f06de 0x16321b7c5cd105e) (w 0x201a3a7c4f9019e 0x37427f48078342 0x8144038202905f 0x156c41785648407)) (q (w 0x20be0578914900f 0x30a474c11911d1 0x26cc27f49b58136 0x157c1a684ff8ab6) (w 0x12524e2c5650ade 0x202a417c1a3105e 0x271e10e817d0412 0x105c41880070131))))) (q (q (q (q (w 0x81c43b889d105e 0x84c05982150fc6 0x8dc1c183c3015e 0xd9c232877d0dc6) (w 0x17340a6836f06ca 0xa0c13d8676815f 0xb8c17487508efb 0x1df44e4c369105f)) (q (w 0x173405789b70de6 0x270c30849cb8cae 0x143a308c38d1382 0x14624e0c4af01b2) (w 0x61408a816b006a 0x16d42c685f90ab2 0x184402f8447123e 0x18462e689cb08ca))) (q (q (w 0xdbc30888cb12e9 0x1dc2308c6570b9a 0x20bc1b4828304f6 0x1bcc4db86570ee3) (w 0x1dc2308c5cd0c22 0x18423b8c6f3136e 0x241c4e248cb88c6 0x544465861108c2)) (q (w 0xda4141827b07ca 0x232c37989b7105e 0x11744ad43698b9a 0x173c2e581850436) (w 0x2bc23289c30a56 0x17242e6836f02fe 0x7642ea89070ac6 0xda42e985490afa)))) (q (q (q (w 0x241c2b185cd0ee2 0x172e23180af86d2 0x1d5c22ec45d043d 0x18462be81851356) (w 0x14ac30884610b9d 0x171c4e485630efa 0x17342e589b70de6 0xda448385d50b4a)) (q (w 0x196439840af815e 0x241c057836f0ac6 0x30a057c3690b9a 0x38c24e4369806a) (w 0x19042d740e389ba 0x14ae4e3822086df 0x158e2f080dd0a2d 0x152229ac5350a95))) (q (q (w 0x39c3b945378a6e 0x38e24d80e28b97 0x30a2e7c17700bd 0x11a427e45e1813a) (w 0x1c417c44698992 0x184611d82fa8993 0xa3232cc06b0189 0x1eec0b946f384c2)) (q (w 0x1dc611c828e8eaf 0x2d23bec4610c05 0x63c08847bb8046 0x118c2ef482f8316) (w 0x241e01480c49197 0xa3a4adc6410a71 0x9e41614975806a 0x26ae36885fc8587)))))) (q (q (q (q (q (w 0x14524dbc0a71105 0x118430449c381ba 0xf1c0f2813a938b 0x270c2c4413b8236) (w 0x24fe49f85709387 0x271e25a80d90a29 0x33c27a835f0ba1 0x16244e185df0a2a)) (q (w 0x23643cd85d09393 0x272e03b80c68f37 0xe1c193879b065d 0x177c2f589c90192) (w 0x1ae4301479b9386 0x13d40118912939b 0x244e0648515019e 0x11e400d83e71355))) (q (q (w 0x16244e68913003a 0x1e6c41b829d0c16 0x17ac4e484650c06 0x2f223cc9c30bbe) (w 0x58e1fc816302c2 0x1e6e02f817d10b1 0x177c2328603030a 0x244e2c484791386)) (q (w 0x26ae05a808b00b1 0x27361c3832f004e 0x6c440280451055 0x2dc02580250132) (w 0xe1441b8065016a 0x145406784f5139a 0x5f40c2805f1226 0x17ac232860308f2)))) (q (q (q (w 0x16244e185df0192 0x962c489c71392 0x9426b80d50a29 0xd414840258b12) (w 0xf5c3f485fc808b 0xa3420083e904c2 0xf5e108877e816f 0x155223cc33f0c9d)) (q (w 0x94438345fd8fc2 0x1d1414a425184ae 0xa3e153828e852b 0x1eca3f0c1ab0b15) (w 0x4741de47b3829a 0x1fa647583e4877b 0x302415c7c502ed 0xda402f48eb8196))) (q (q (w 0x244e3ac89a286d3 0x30a4d1c02d0519 0x3543af49c38056 0x25164a285f8938f) (w 0x15e2295c14d0a55 0x50c47949219242 0x24461b3891091e7 0xdea4e4c2630e4d)) (q (w 0x6144e349cd8552 0x30c0148490938f 0x1c263548708939f 0x21e44a681b1039d) (w 0x73a4a6c1170bd2 0x7ec28980cf0ede 0x85427985870c0e 0x1bec4b141fb929a))))) (q (q (q (q (w 0x7ee4a6815703f6 0x112c2fd476f8c5e 0x4741c8860308ea 0x11d609f81fb110a) (w 0x17a423a88790ce1 0x7ee3b781fb022e 0x364110447583a2 0xdc0be84b30b0e)) (q (w 0x144c0ea817b02e6 0x7ee0fd814b08ea 0x65a23ac12f0f45 0x52c3d1817b006e) (w 0x5f40c085868ce3 0x13cc28982091012 0x87a0c0c2070146 0x12cc2c3851301b2))) (q (q (w 0x5ec0b9803702fa 0x7ec10481810396 0x8140e586688303 0x52c0fd81810402) (w 0x7ee06780c08303 0x1732334c9af0af9 0xcbc1c3476f84e2 0x15cc0ec855a90f3)) (q (w 0x1dbe137876e929b 0x1dbe3b782b706ed 0x13de2c580cf09ed 0xfda4a4c9490afd) (w 0x6443de496382c2 0x132618b84c8935f 0xde24ddc02b1375 0x18cc2e049d18626)))) (q (q (q (w 0x18ce2f5806b00ee 0x87a4e9c07705f5 0x7ce01a816903e6 0x87235cc6b907c1) (w 0x6140f949d583ea 0x232613688c893af 0x124205bc035016d 0x27660a68177024e)) (q (w 0x23c049825d0db9 0xaf4355803e8127 0x1b764da86e684bb 0xf041d446e7830a) (w 0x7840ce81ce8753 0xd1c351834a93b7 0x277606c87748d47 0x68c1c8888d11b1))) (q (q (w 0x8cc1fc488d8396 0xc0422083e50856 0x171447483cb0726 0x68c0828991111a) (w 0xf400c814b038e 0x1e8c0ad8670911b 0x223423081cb0c5e 0x263c0b94671802a)) (q (w 0x2522446c19d1322 0x252c266850b01aa 0x252e18a84989293 0x135a4c8c1850da1) (w 0x10aa4efc4db0886 0x87a4c6c8ef131a 0x16324f0c57901c2 0x14124f1c607030a))))))) (q (q (q (q (q (q (w 0x142c41e8513137e 0x144c3bf8500937f 0x16bc3bf857893cb 0x8244f287f913cf) (w 0x27924f4c46100d6 0x140426e85190422 0x26c05187af09bb 0x814008898c93cb)) (q (w 0x15e44f3820901c2 0x27944f4820481c3 0x1fe426e49e788c2 0x279c0fc8011131a) (w 0x118403589e501c2 0x3bc05187ba81c3 0x5ea26ec0c909da 0x19c60e5814b0ce2))) (q (q (w 0x220a4c6c3470ba1 0xbfc220839d079a 0xd8c3bc87ed06c2 0x5400c898d0ba2) (w 0x1ec07d800a85ff 0x1a8c3f6822d04fe 0x3144df400b86d6 0x1f0c082800b068e)) (q (w 0x68c07082ff0f8a 0x118c23081c700d6 0x3400c802900be 0x541028671007e) (w 0x544ab85d08017 0xfc03d8948807f 0x2e23181a30016 0xfe1c887e311b1)))) (q (q (q (w 0x174217fc0350a1d 0xc041dd803f0152 0x38417884dc807f 0x17c23188ef0856) (w 0x4cc02740e18ce2 0x28c44180230272 0xe7406484ed01de 0xf2c42f88d8809f)) (q (w 0xbc61ce88830ba2 0xc0641088610bb9 0xa143fa89e1051a 0xb0e12c82c2851b) (w 0x154029808901f5 0x84130828d0586 0xbc43e287c302be 0x17c23081a3040a))) (q (q (w 0x118c005804f0ce2 0x2a406089be8043 0x1ac02780210136 0x2e005846108c6) (w 0x68c005803f0881 0x38423081cb038e 0x860a888d88017 0x82005c1a30016)) (q (w 0x28c1a840218346 0x584102403f8152 0xf2c14d8111002a 0xf943cc8391075a) (w 0xe7401088d904e2 0x86005819d0346 0xe441dd82431179 0x72c0d182710f32))))) (q (q (q (q (w 0x68c46c80210016 0x8635687e28017 0x17e2027c14d07c5 0x15fa029c56b0892) (w 0x2422044c5791392 0x85424a40e183ce 0x57e0d188c681f7 0x4420e3c1e50221)) (q (w 0x2652146c1290d36 0xa62161c01b0cfe 0x1db213cc29b04f2 0x2c0e842f18762) (w 0x10b405483fc86c3 0x7c29e436b8346 0x168c1898213124a 0x11842d984650b4e))) (q (q (w 0xec605487b70df6 0xec443b81e50d4d 0xe3437d87b702ae 0x11942d381ab0152) (w 0xdae230836b0b66 0x1cec43b80fb09d1 0xde207dc57903ca 0x16cc2d1831312fe)) (q (w 0xdac2d2834f0b4e 0x118423285a70b6a 0x1254104874a869f 0x169c1a784c706d7) (w 0x15e423085b308ca 0xdae1b58578869f 0x74c07d83b30fd5 0x245c437807b085a)))) (q (q (q (w 0xd3c0d5836b098e 0x68c2d385b50b66 0x18a207dc46108ca 0x1ec0f281111072) (w 0x6ac26c891710de 0xd3e0d1874907da 0x1d121b5c9951159 0xec636b803f1306)) (q (w 0xecc24988d1038d 0x7c355829b05ca 0x1bec42e8157002e 0x13ec1b584950762) (w 0x68c3a4830d069e 0x1ac17c41c788c2 0x8e41d985b70dee 0x1aac14d86d305ca))) (q (q (w 0x1d2442e8017003e 0x81a1e6c4610346 0x71c0d183cd0762 0xe3c0a68266838f) (w 0x1ec195842d0c52 0x13641b5834f122e 0x68c3a481c70356 0x1b5c10341c788c2)) (q (w 0x3fc02f426790ba 0xae420684ad0d0a 0x142c24a820904ce 0x71c07fc57f0346) (w 0xbac17088be838f 0x1d2413383ed0d56 0x18fc13342e18346 0xdf2175c1a301da)))))) (q (q (q (q (q (w 0xae425280eb81d6 0x13ec1758267053a 0x20c23081a305c2 0xb920e3c0ff038e) (w 0x99c35583b1129e 0x68c3a480ff038e 0x3ee23280fb08c2 0x16cc1e0847d10e1)) (q (w 0x3fe2d580fb0b5e 0x3fc0f188390221 0x44c2d481a30562 0x224c24a40ff8252) (w 0x197c02f818503aa 0x16bc2bc81c90346 0x23f207fc0fb01fe 0x58410386790152))) (q (q (w 0x5160d18495028a 0x68c0a281b71151 0xd4c2d641458236 0x514391838d036f) (w 0x13a40fd8504828b 0x68c103809b0146 0x12a20e3c06b0af2 0x87c0fdc0c90d26)) (q (w 0x17c0908739030a 0x16bc10481c70296 0x68c07f81cf0af2 0x68c33980fb028a) (w 0x7ec3bf805e81ff 0x22a4097813508ea 0x8240d881c702ae 0x3fc37b84930ce6)))) (q (q (q (w 0x3ec0d185af0af2 0x10ec44f872281ff 0x516369807e826b 0x71e2498871071e) (w 0x21dc1e983b70491 0x4d40e381e500f6 0x5c00f829b0c2e 0x2344249815702a2)) (q (w 0x126c2894135892a 0x221c44c41c78b0e 0x7ec24d886883f7 0x1a2c1428249038e) (w 0x32c10c82b700f6 0x1402142c29d09da 0xa1410e82e18182 0xa6c30b817b00be))) (q (q (w 0x26c051801d002a 0x23440ea8135040e 0x99c24a82090926 0x92209ac06b0346) (w 0x71c24d86c703f6 0x13b406582b710de 0x1dfc3cd41c7853a 0x71c0608513043e)) (q (w 0x26c24a82090346 0x7430b80a30036 0xadc25241c7802a 0x139417080cd09da) (w 0x5414d81c70a02 0x99c04d80a3003a 0x4d40e4806b0346 0xe3c181870e838f))))) (q (q (q (q (w 0x4420e4c29b0c72 0x7ee20d83fd0742 0xa6c0e4811b0766 0x1cc40ab8017003e) (w 0x68c09a81c70df6 0x21dc3364135892a 0x1bec0ab828d038f 0x7260d881290346)) (q (w 0xecc43b88390561 0x7400a829b10e2 0x73c09481b10392 0x68c24a813503a6) (w 0x1eda07dc0fb01fe 0x68c0e781d30392 0x4d6067851081ff 0x23620e4c3610399))) (q (q (w 0xaf420741d3892a 0x12c40be81850bf6 0x4d41fb88d3043e 0x16b42e685e7068e) (w 0x4f400b801f0f92 0xebc054805f0df6 0x13c416a838f023a 0x16142e68723117e)) (q (w 0x8240dc88d10426 0x179c46c810b03a6 0x173416b807e826b 0x124c0f281d391b2) (w 0x3fc0ab88a70236 0x1952133c8d903fa 0x2c40e981e7000e 0x1bf41ca80b30d52)))) (q (q (q (w 0xe3c20d85cd068e 0x236407f85e704ce 0x7c0ab8135114e 0xd242e6400783fa) (w 0x1c3c1c780e1072a 0x7c46c8007117e 0x4d40ab88a703fa 0x1c05486fa800f)) (q (w 0x1732003c5cd11b2 0x1c24a40b38152 0x33c3fc400791b2 0x17343e485b50a32) (w 0x21dc109858d09f2 0x55c0fe806b0736 0x7c00b88d9092a 0x7ec08d814b00be))) (q (q (w 0x124c00384450236 0x73c24a815703fa 0xcd43d5400791b2 0x74c1a380b10d52) (w 0x55c2e682190eb6 0x4241fe870f0242 0xe3c20d82e5053e 0x124c0a5801f000e)) (q (w 0x23640e7849503fa 0x38605986fa800f 0x872003c8d9000e 0x2362090c57d0cd2) (w 0xe7c0ac40e181c2 0x5660e38110826b 0x173400f81d30ef1 0x6c40ab815903ca)))))))) (q (q (q (q (q (q (q (w 0x1c46c80e1092a 0x1c05980fe800f 0x1612003c60111b2 0x12c2059c55b08a6) (w 0x13c2070c4a308a6 0x12920acc4e308a6 0x38c2728501019a 0x38e0678518819b)) (q (w 0x71e1af801f10fd 0x81c49b80dd0bc6 0x163407184f9014e 0x26a2071c5cd0c02) (w 0x29c1038937038e 0x38c22285cd0c02 0x71c46d84f0838f 0x38e07184450b0a))) (q (q (w 0x11142c680dd0bc5 0x51c40041c79352 0x4ee0ca813a83a7 0xb0a0cac0f71221) (w 0x3cc44441fb802a 0x6ae21781aa83fb 0x7f2133c0d90e51 0x265c2e641fd814a)) (q (w 0xa364768550850b 0x18342c681d90d89 0xa34142860101c6 0x1f242da429f800e) (w 0x24742c686e7006a 0x5c00f805f08c2 0x17c42e680e30296 0x18041428207053e)))) (q (q (q (w 0xd43e485ac853f 0x81c00b801f092e 0xa142e6860101c6 0x11142f38007051a) (w 0xa1448a40e3853e 0x38e071805f0c02 0xc7c2ff81db0865 0xbb43ee830d0656)) (q (w 0xa3414286e5068a 0x10843e7838f0cde 0x16dc2e682d7083a 0x38e46c800701c6) (w 0x24dc0718445053d 0x17fc222860c81c7 0xa7e396855683b7 0x13f2158c0a91229))) (q (q (w 0x137c14b42bd8d6e 0x68c32142c38c2e 0x225c3264007800e 0x141c28b85130a1e) (w 0xbae08981c885c3 0x1462178c25305e1 0xefc3fb4335934a 0x178c22485648693)) (q (w 0x5400c87b4869f 0xd864b7856486a7 0x27621b5c9010af9 0x111c2ac43958d62) (w 0x15221d8c549075f 0x15921e6c4cb00da 0x205a1f6c5c708aa 0x111c2c641438286))))) (q (q (q (q (w 0x49c3b243f78afa 0x103603687f887fb 0x145a210c5630b15 0x253429f42bd857a) (w 0x12b443089a28857 0x98c28585a70bba 0x98e2e385a70bb6 0x1272217c6bb0a1d)) (q (w 0x115628085130312 0x11d628082bd0441 0x45c33a812f0925 0x126e45d850a88fb) (w 0x12c628980350b5d 0x82c27182110ae9 0x4541d786968417 0x5405d4211928a))) (q (q (w 0x6444c740bb801a 0xd1c16d834a89bb 0xf8409a83e685b7 0x54448d8792826b) (w 0x1dc28744df84e2 0x35c3c144e98a9e 0x14163bb855881af 0x1342283c95d05e9)) (q (w 0x1d7417b854f00e2 0x14f616b888a80e3 0x130a23cc4790831 0x11e22b1c4db0892) (w 0x14c1df84610e86 0x180412c870712ba 0x250412d85b704a6 0x159a129c3c90cae)))) (q (q (q (w 0x94a12dc5ef0892 0xe940294253886e 0x14e3008389071a 0x158c1b080ed12f9) (w 0xe96139879486c3 0x109221bc99d0abd 0x168e3b9847981ba 0x13fe1a684ff0add)) (q (w 0x112430385a30b19 0x118c1a7834d09fe 0x1b0a27fc43708c2 0x1bd42208413014a) (w 0x118c1b884ff04a2 0x2504116822f04a6 0x94e300865708c2 0x4141fc801b07c9))) (q (q (w 0x1a8c1768441079e 0xe6c354838d046e 0x187a1e7c26d0c9e 0x9b41e7828304fe) (w 0xc3c36b86ce879f 0xe6c1c683cf0c2a 0x11844a0826d0c9e 0xc3e12986010cae)) (q (w 0x1aa427c85cb0b19 0x195c1a684490be2 0xd3c230890f04a6 0x243a1e7c30f086e) (w 0x13fe21b834f0ee6 0x138c27f80e70ab5 0xc3c1e785690d52 0x195c230834d069e)))))) (q (q (q (q (q (w 0x82c10e430f84a6 0x1aa427c858d01ce 0x1ba418781d5069e 0x39e22485f10cae) (w 0xf3e1a784790b19 0xd3c224890f0ee6 0x11e621b8461069a 0x8e44ae860f0b6d)) (q (w 0x118c23c44ff8cae 0x62401d84b888f3 0x1634320822100be 0x118c1e781d50892) (w 0x94c23c826d0c2e 0x180432b844901ce 0x156a073c461121e 0xa74202425381ba))) (q (q (w 0xa43b9837b0abe 0x16dc035853c879f 0x1b3a23cc497018a 0x125c23c85b704d2) (w 0x22c223cc0c30136 0x11e42f2850503d2 0x30c062809b00d6 0x15a430086571282)) (q (w 0xd3c187842504a6 0x109412983cf01ce 0x180432b834d069e 0x118c0738461121e) (w 0x424086893c81cf 0x10142834253821e 0x250400d80150ec6 0xd0c16683470b6e)))) (q (q (q (w 0x195c073860104d2 0x6c1f28600861f 0x39c1a3830f0502 0xcc4134832d061a) (w 0xa0632b860104a6 0x10da029c3bf00a5 0x1184487830d0f42 0xa04231834f06c2)) (q (w 0x9441888336861f 0x180432b8463061e 0x12e2128c2f30502 0xc7a140c4a30892) (w 0x9442db863104d2 0x180432b80e71282 0x9cc300425184a6 0x1d041a1430f8cae))) (q (q (w 0x16dc1a78315061e 0x39c32b860112f2 0x13e2188c5631282 0xc4218ac4e30892) (w 0xe34356431188c6 0xcdc4ca84fe866f 0xc441878361868e 0x195c300825112f2)) (q (w 0xd82188c94101ce 0x195c300825112f2 0xd86187894101ce 0xd1c30089791329) (w 0x250418780e70cae 0xd1c3008941066e 0xf3e073830f0cae 0xd1c30083371281))))) (q (q (q (q (w 0xcde073830f0cae 0x11e6212899f1395 0xd8412880530881 0x39c18783430826) (w 0xf9c029c9410cae 0x6c188860103d6 0xc3c32b80e7068e 0x6c1f3860083d7)) (q (w 0x195c18780e7068e 0x17c467817486c3 0x7a4282812308f2 0x7ac088836100a6) (w 0x18044bc85b704a6 0xf3c04d83111282 0xd1c00a801b066e 0x14e187865701ce))) (q (q (w 0x4b409c81cd0129 0x7b420984170882 0x14c083806907ce 0xd0c16a84310036) (w 0x18041288979068e 0xc3c4a080e70cae 0x209c27440538622 0x225c17b82f50ffa)) (q (w 0x77c28b409585ea 0x217c28440e7897a 0x110c28a8149088e 0x24120a4c9370a32) (w 0x6cc04841758782 0x36425041cd812e 0x36425541e98a82 0x33c27941eb8afa)))) (q (q (q (w 0xc5c25e42518a26 0x1b3c05742f58a2e 0x9361268402861f 0xc461698321060d) (w 0xc5e2c284450b19 0x2682190c38d0d61 0xd7c37480cb0666 0xcde064858106b6)) (q (w 0x14a1b0c0151149 0x274c2a087e10e62 0xe8c1798501103a 0x14c3f042f38afe) (w 0x3bc24b854101f6 0x15fc17982890072 0xd84166843106be 0xe8c2808029002a))) (q (q (w 0xcdc00286e885e7 0x13142f080cd09da 0x274063806b00de 0x1be27285010b02) (w 0xd1c037885f0ab5 0xbcc1d180290032 0xc842c1406f802a 0x20a42bd406f80de)) (q (w 0x1cd2037c01500de 0x36428940c79292 0x13f2179c5870966 0x9c43d641e983d2) (w 0xed421e82b28643 0x1e7441f82368567 0x19e0118066866f 0x3ea075c2a501d5))))))) (q (q (q (q (q (q (w 0x10fc0e442a58512 0x7ae0f5850886c3 0xed6259802b0a25 0x145a003c0070ba1) (w 0x270a1e7c4d901aa 0x12dc2b9851703ee 0x136a0fbc16913a2 0x1f0a209c4cb088e)) (q (w 0x197401e825d09be 0x214c10381610506 0xb441f28391040a 0x1e5c0a887990152) (w 0x9b44c989530ef2 0x97615288d90ba2 0x9744a042a58cae 0x11e63b1886a887b))) (q (q (w 0x18dc061802b01c1 0x24c40ac80cf090e 0x5402f84790166 0xb5404d80a50036) (w 0x18c41a1834703f6 0x1802070c26f04ba 0x82c10f415984ba 0x3640fb834f06be)) (q (w 0x16dc21282810306 0x54037805f0bca 0x14c0148039007a 0xd0432541f7869a) (w 0x7dc429829710d6 0x3840ac88c9071a 0x38621e826f04ba 0x4341cf83e11255)))) (q (q (q (w 0x384087839b0212 0x386152825d04de 0xa0403783990849 0x251c4bb886b00be) (w 0x9b44c988c9071a 0xd0604d80c083ef 0x1b3c1d284250196 0x1ac12e81f700f6)) (q (w 0x2504152826d01c2 0x25c2070c15904ba 0xa0c2074159807a 0x33c27741f784fe) (w 0x9212ec5810a1a 0xb441888669089a 0x33415f82bb046e 0x13b4193807b060e))) (q (q (w 0xc1a13fc25d0196 0xe1c03d86e9101e 0x32c193827f04ba 0x2ba141c4ed0192) (w 0x1ba4115828306ee 0xc1c1c3825d019a 0x32c193827f00f6 0x2682115c4ed0192)) (q (w 0xc1c171822b04aa 0x1ec3928327070e 0x32c27680c904fe 0x9fe22284f88457) (w 0x13ac0a8876310bd 0x110c223831509ea 0xa0e13f84f109f2 0x13c4223827309d5))))) (q (q (q (q (w 0x173a13fc4f904fe 0xa0a152c17d030a 0x61410d427f84fe 0xafe20b851e8507) (w 0x216a18ac40b076d 0xf4a09bc3b7026e 0xf8a09cc25f0272 0xfac289425f90c6)) (q (w 0x25cc3a843778a32 0xf864c085d8876f 0xee21f1c19f118d 0x87c2c443b987b6) (w 0x77c076895a87b7 0x1164305440b8b12 0x77c18d84330e96 0x16c221ec58909ae))) (q (q (w 0x118430187730dde 0x3b446c837b053a 0x10f4304858909ae 0x87c22f860a889b) (w 0x14e42c4818501da 0x10f4304844d0efa 0xbac37c443d89ae 0x14e40ea81d70aaa)) (q (w 0x1824029861b0b12 0x135c076802f0816 0x10f425a85390b12 0x3b407085fc805f) (w 0xbc2d885390b12 0x77c4e2402f89ae 0x135c076861b0b12 0x180c21e84b50b12)))) (q (q (q (w 0x266a017c539005e 0x3b6117823f0772 0xbae01784650bbd 0x14e417586410c05) (w 0x232a175c589004a 0xbac0ef8609005e 0x13d2017c58909ae 0x2362175c35f07ae)) (q (w 0xbac4a085d10f2e 0x94232860b0c06 0xbae2c485390ba2 0xbac2ef82a3016d) (w 0x2de29c8589030a 0x30c01486331271 0x15c4464809d0722 0xbac01285df0bd6))) (q (q (w 0x3842aa85d111b2 0x214a1dcc0b70b62 0x23642e885eb0152 0xe41dc80b70b62) (w 0x122a05bc0b70b62 0x8b415a87070a52 0x23642f5826d0e12 0x1c5215ac9410ba2)) (q (w 0xd44d9834d08ee 0x250405382b50b62 0x177c2e880b709ea 0x14e42c483fb05d6) (w 0xad607989aa816f 0x2dc30185bd11b1 0x23641c887988773 0x174446c82731282)))))) (q (q (q (q (q (w 0x16c43fc85388817 0x1ac1dcc0250772 0xfcc0a388fe887b 0x4ec4a089db100a) (w 0xbe46c85d1005e 0x4ee0ec890b06f1 0x90411b8151108d 0xc34183830905a2)) (q (w 0x17ac30589410276 0x236417580250bbe 0x1dc2e085890ba2 0x180c21e802f0aaa) (w 0xbe20583b9016e 0x4ee4da86f30695 0x2dc301802f1389 0xdec22f821e805f))) (q (q (w 0x177c29c860b0306 0x12d41758589004a 0x51e14e80b7805e 0x116c13b81530c31) (w 0x273435a824d05be 0x54e0c182a906da 0x1c4407684710d45 0xf9436b8391075a)) (q (w 0x1c1c00b884707ce 0x2dc4a8840504da 0x17ac2ce81530c06 0x162401285df0a72) (w 0xf5401784b505d6 0x14542e8814711b2 0x2de18d80ea805f 0x6aa075c0a90f4d)))) (q (q (q (w 0x47442f40ed823a 0x5cc3b081ad034e 0x24fc43d814d1012 0x51e01788d90ba2) (w 0x51c0be802507b5 0x236401780eb0412 0xeea012c9410ba2 0x2272017c133024e)) (q (w 0x5cc44a820102b6 0x68c38c40eb823a 0x1d8407586ac828f 0x65a0a3c14d028e) (w 0x5cc1f288cf0812 0xdc44a8823023a 0x54e0a7867f0032 0x51e291814712f5))) (q (q (w 0x24a440a815d0cf1 0x207c0cf83550266 0x51c0a9811d0b02 0x54e46c81478a46) (w 0xdaa0aec03d0a45 0x34c18786cf0176 0x78432f84c500fe 0x4440cf88d10366)) (q (w 0x1e8c00c8015031a 0x54c280858111ee 0x12940ae8523023a 0xd540cf84dc80ff) (w 0x160403f80bb912a 0x148a03fc1530a46 0xd242c3418386aa 0x8e414741a7894a))))) (q (q (q (q (w 0x5f40d3867d0367 0x15e403f85870a46 0x1fe0c184a502ba 0x15e442e829d10cd) (w 0x65c099867d0366 0x12940a385850b0e 0x5e40be867f02aa 0x576291811d00fe)) (q (w 0x20620a2c01f0289 0x12940a28579016e 0x78426284610b16 0x67c32f85810176) (w 0x5540ae8191102a 0x47403f81790cfe 0x2ca03fc52302a6 0x1fc014867f0296))) (q (q (w 0x38a03fc1470a46 0x62c0c78815033e 0x1fc0a981470a46 0x189203fc52306aa) (w 0x1b6c20940b38846 0x133c371862105fa 0x111426d40b7898e 0xaac05b814589a6)) (q (w 0x2de18e84cf098e 0x2ce26c80b30049 0xc3405989670825 0x2dc14484cf0646) (w 0x2ce451832509a2 0x1e3205bc4430049 0x133c05b852105fa 0x2cc18e8323064a)))) (q (q (q (w 0x2ce0a284db08ca 0x2de17682e30839 0x1c041af806b11d5 0x277c20984bd0166) (w 0x54e1af8412828f 0x17c41881a30561 0x8f403584c70ff2 0x183c16b87010dd2)) (q (w 0x12ec065809f0996 0x2cc2b184bd099e 0x27e0a389df02a6 0x277c209897909a5) (w 0x27e04f84db088a 0x92059c81b0049 0x1b404f41478f9e 0xe840d7415388d2))) (q (q (w 0x57620f802482ab 0x1eb20c1c72d0b6d 0xa7a0c8c243003a 0x28c0fd85c309ee) (w 0x64604d81910a2e 0xe44225882d0bfd 0x740ac80fb004a 0x21520c8c1910512)) (q (w 0x1e04102886502b6 0x21920c8c19111ae 0x19641fe87d7038a 0x12dc06c8029033a) (w 0x59403f8517006e 0x162c4ee860480ff 0x5cc01b84dd096e 0x145c102820902f6)))))))))) (q (q (q (w 0x11420cbc5ed0f02 0x1ac1238417072a 0x1dc2e186cf0322 0x81c2d980d90e52) (w 0x5dc00c85570a2e 0x48c0938835096e 0x162c0c881970df6 0x2362093c5d10247)) (q (w 0x48c1c881271186 0x276435f88648247 0x1a2a093c14d0f02 0x1e0410288650032) (w 0x1f520bbc127029a 0x464099881f00fe 0x81c09381770f7a 0x1fe00a814d0246))) (q (q (w 0x162a093c44b0049 0x5de25b851701b2 0x236416b80190ef1 0x49c2ff419180fe) (w 0x3fc2ab412780fe 0x26d4394806b00ee 0x5dc0c885c3024e 0x145c0148037096e)) (w 0x1278b66 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652358),(3,15705260215),(5,1121499123834839191),(16,1080993118353318058),(18,1982578),(23,127006882013353),(31,123157852938333),(34,355825057190502431),(39,1062978719843836079),(41,2039994),(47,1425454),(48,34456821090472030252523526),(51,544757696257672149703024877713),(55,1094503916765306944),(56,69519949927279535533473871),(63,9150643509288452087928),(68,67707446438912794321739793),(73,564567458592767445992035500180),(74,8486430115491096485970),(79,123709487775768),(80,117570471193471488694116358),(87,1094496220117393614),(89,1058472919313989746),(91,133605495578802),(93,73451135912689120964960431),(99,8264825960891226480728),(101,10470228001),(102,10470162465),(107,3579060206901097914393),(109,123155772473377),(111,85772108693537),(112,1695927),(113,1917106),(114,927843781712404495),(115,1116976274834137118),(117,69823841746828046554751146),(118,824254950284402785),(119,15033565217),(125,133603213631566),(127,1094477526070411414),(129,117269494144196338226946082),(144,981870486714023992),(145,74961887160650264221007992),(146,108807788399861599707005000),(147,74961481417855632936132728),(154,1058470170803470504),(155,9150666051479267647654),(156,136355549880457),(157,66196436616743308373516302),(161,71032878224385271357874344),(162,15704719384),(163,1017933926738837618),(164,1531934),(169,8301854571868054609943),(170,134702188298408),(172,1035941726299537583),(174,124258908258418),(175,8966135553199758074039),(177,72544293924472767756083348),(186,36574175471421786570547247),(187,136349106503713),(191,1026944424931295389),(192,1080966727188471920),(193,963800558974787610),(202,8301958157414907936913),(205,977328953398583327),(213,126456119107681),(218,1117026313418776754),(219,15705161806),(227,128657893105695),(228,1121499123901980838),(230,7969808679346279465096),(233,1085496717980688557),(237,16644915320),(244,100065222246433),(245,119856431841313),(249,23878683279857277890461727),(251,1085495068377850032),(254,72846193333463555530498193),(255,972895731106570441),(257,73450656103665879947215002),(261,102265050898493),(262,123702105399360),(263,702630265642000443),(264,1035947773276839975),(277,118209782186017),(291,1035946125889749142),(293,1085496717980950733),(296,1080949679992610849),(297,1876154),(301,1523813),(302,15369207841),(303,1080993118353334442),(305,72544183262030423676551264),(306,1486246157188956235),(307,355820106770726929),(309,120960977576123),(316,113813212414094),(318,129207784546474),(319,1277980),(320,12483428368),(321,508942496047759407),(322,1917083),(325,9003105606939157643476),(326,15704965174),(330,7637861882498644672544),(336,544988886527975456),(338,765690009562390577),(341,1026944424327389391),(342,1085496716705767622),(343,1058459725644046478),(344,120409074057391),(345,1080990919330308294),(346,4462667441651053929332178511077516),(350,136351656124446),(351,68614325631402508985647258),(352,544997684231667760),(353,8744783628215493673102),(354,1080981022584717456),(355,1080987069898670224),(356,123709890822174),(357,1080987070167130256),(359,120960977551517),(365,1089991520709853338),(368,74962256289207965280682014),(370,133605831123122),(375,14832607381),(376,131957033328807),(377,131951059927073),(378,1116976276444995614),(383,1035883994690215951),(384,1080987069696835665),(391,8966113033551817031834),(392,1094492921246458006),(394,1085494518957351078),(395,1916992),(396,122408351372412926619615298),(399,1121521666105204940),(400,129206509420719),(404,100067437764751),(405,1026940026482163865),(407,1026944424662892697),(408,1121521666105114777),(410,79173159346191),(411,8966176092744169758924),(412,74961665925842512922214550),(416,85214298890262),(423,15033909344),(424,123159933321309),(425,1026941125591105679),(427,9150666051479267631279),(428,85768417288256),(432,1121524412870746278),(436,783669768019501082),(437,8043483012865754128398),(439,72543149586752627638919200),(442,129206509420689),(443,1080922741420982302),(453,194621209395299),(455,15705358563),(456,16242229475),(457,16242262243),(459,8966203116541158547657),(460,292759816382890001),(466,1094503916765896861),(468,4464621029225151258671),(469,124801482539046),(471,12214558774),(472,14631223350),(474,1080943082922696719),(475,8486475169637500330190),(478,1040455772025577647),(481,103366643802269),(482,8892398125847945208020),(486,8043600154838469697559),(487,1116976278525190177),(488,8670983144970466771151),(489,1117024664621220008),(491,4612194960922563051549),(496,126458870415393),(497,8966135553199758041269),(501,563012083009781840),(502,123159933567072),(503,15772434607),(506,131957302050988),(507,1785920),(508,131957301805228),(511,128100688822320),(514,1058466322915647630),(515,119859250470945),(518,2914833287466285522969),(521,14630977560),(528,136354475212833),(530,1523742),(531,1040455772025569327),(533,1116994974383554617),(534,1117026313418735794),(535,8485749998277332549646),(536,129207382007965),(538,544997684231733304),(539,13825949774),(551,12483190814),(552,136355147104376),(554,131951059410974),(558,563009881167495200),(564,117659959230487),(565,4464575984431777832985),(566,213862662881379),(567,1842008533760098310),(570,1116992766367498270),(573,1085496717980852429),(574,8966176068551893704873),(575,102266997989527),(576,133605831188693),(577,8560329705972183711912),(579,120960977600719),(580,391843957598208031),(584,1058448728514674830),(585,1094477526137757862),(586,133603280773303),(587,391843406298734606),(589,1008919572671488015),(591,534854176828936409132123234440),(596,113259361976353),(600,1080977167783157775),(607,1117024664621359281),(612,544983388365709337),(622,1085492866602901679),(630,15033663521),(637,1117015867252736089),(642,12483739702),(655,1089973926376063130),(656,614091710584585833374241325254),(659,9150688574425945243852),(661,8670811983985437507616),(662,8966104026902922125513),(663,614085967227473207596107087904),(664,932356735510749238),(665,1094502817254269082),(666,1008906376451637281),(667,128657491673142),(669,132506923163803),(675,1035926881885814886),(688,9150593984536695742522),(694,15704998013),(731,1753174),(732,7896134288640320413774),(733,963869287847886934),(738,1121523315976298665),(742,1917146),(743,96768432914478),(744,1982682),(754,8966144560948835467414),(768,1917114),(775,1094495120471548102),(776,463918595878543382),(777,508960089509019718),(778,125359158403281),(780,508932599234945041),(782,463924642386993199),(785,1094503917638443206),(787,544983389170819097),(789,544971292731129894),(790,1058466873409683663),(791,103366643802266),(792,1094495670428688586),(794,132505849684113),(796,1035945575932575886),(797,463901001410535466),(798,1094477526137757846),(800,508942495779250208),(802,120960977592518),(803,8855364996965891448886),(804,508942495175229478),(805,8412710711340798976150),(807,1080993118353596618),(808,562985691509096480),(809,1044962122311065775),(811,1786042),(813,8412728729038447321295),(814,1040449725382910154),(816,9150593984536427307062),(817,1117015865104793657),(818,98967590600828),(819,113811198918822),(820,119857237147681),(821,120960977592474),(823,16309330098),(827,1062978718233223343),(828,1094504467595583658),(829,13960339654),(832,563003285104230429),(833,1117026313418997970),(835,8966198612941531087050),(836,1094503916765667511),(838,131957301846188),(839,562985691307573277),(840,120406858686539),(842,136351858475181),(844,103366643761203),(846,8375610032866944933958),(847,55616786528941771532173456),(848,1117021357562339383),(849,8265127745504016564378),(850,103908211359776),(851,74962366987671961165291689),(852,1026942225773822109),(853,1085492868750647503),(854,15772434587),(855,1058466322848465038),(856,15772434575),(857,544971292731113504),(860,8670987639217533354032),(862,252231819058208793),(863,842269349196808334),(864,96218677321870),(865,1058466323049865370),(867,8855202846491604951089),(868,1035911484024561697),(869,972895730905194646),(870,1013428127551529110),(871,1094495120404332698),(872,563012083009585200),(873,1040449725315760270),(874,1058469622188712090),(875,13960339611),(876,8412728729038447386839),(877,1058469622188753101),(878,56523849324072777302663182),(879,968388282987135177),(880,118211594494102),(881,1026944424662982860),(882,120410617782426),(884,1026944424931451080),(885,120960977617099),(886,14765744338),(888,544997684567400496),(890,8855495625552529318092),(893,1094477526070542490),(895,119311374598343),(896,1094495120471548054),(897,1121529913046376658),(898,1094498968963555482),(899,1058466322915647686),(901,436899747228549145),(902,6715398548333900587023),(905,127007620407462),(907,62871485144761566481203340),(909,355801964828901393),(910,265729972281516054),(911,460569009612024922585177374778),(912,1040449725517127830),(913,1099011914909311159),(915,436892599530545169),(916,355801964828868625),(917,36573806509518714615291935),(918,391843406298734618),(919,1040450275608510671),(921,391843957598109727),(922,563003285842886688),(923,121502545149984),(925,563003285641371677),(926,136355885252797),(927,544997684231815238),(931,5839020054),(934,8560329705974331457736),(935,85770228736031),(937,1121529913046393045),(938,118211460325577),(939,8597218666330316988586),(940,1116992773347090489),(942,463919145969926223),(943,292764215570333721),(944,1058448728716075162),(945,1094503917571096746),(947,1121529913046130869),(948,129207784669403),(949,1067482319471370445),(951,15101190289),(952,109406776320014),(953,508960090381475872),(954,508942496047562769),(956,120410617757883),(957,1026924631440031901),(959,508942496047685664),(960,102816485294234),(962,698105774689484831),(963,819754099772031030),(964,1121523315976626377),(965,824258249557745814),(966,74962366992199753001500882),(967,1094504467595583690),(968,972895730301067417),(969,129205234262173),(971,129207382007995),(972,129207784521915),(975,127008761258150),(976,508960090113040416),(978,132502896590993),(979,1058449279075868826),(980,601709892008019875145216278732),(982,113813011087535),(983,83015275634714),(984,119861331804371),(985,8671005645374336917646),(987,1094478076094898330),(988,1085463728604979342),(989,8117288054694580748433),(990,1040428282691272873),(991,409845160357371918),(992,67707852753721205614714937),(993,103915862720668),(994,103915862761628),(995,120960977297562),(996,8412701699742960402574),(997,1094498968359354550),(998,1035927981598662798),(1000,1094498968963571893),(1001,8966135553749580988598),(1002,1089973926376104090),(1004,1040455772025569454),(1005,109408319979558),(1007,8523413693780991590574),(1009,8855495625550381531290),(1010,1040450275608436886),(1011,508942495175229454),(1012,71031845229236790691594394),(1015,8486511180284925698087),(1016,126458401571015),(1017,79170139185167),(1020,355810211233259542),(1021,508942495175196686),(1022,396364601467789343),(1023,73450914556265487358607560),(1024,1085496717980573866),(1025,113253993013263),(1027,123157785034785),(1028,96768768688283),(1029,846779546095444138),(1030,129208119345182),(1032,132505044115611),(1033,43525941701110664744402992),(1034,98967590600768),(1035,8486322025807343861928),(1038,1035945575864393792),(1039,1094503917638443174),(1041,101716571013289),(1042,121510666354899),(1045,6973675500414187045006),(1047,1026919682966675601),(1049,544997684231815206),(1051,1026944424327389329),(1053,990912328639144093),(1054,119853277749278),(1056,8523233530552564129959),(1057,109412682432649),(1058,6863017556719449718934),(1060,544988887064920134),(1061,1785886),(1062,927841582420713487),(1063,614090803558139179633424580776),(1064,9150679559526484951190),(1065,8670996655768945770638),(1067,1035941172315086919),(1068,11812593819),(1069,9150666051479267508390),(1071,129208053096635),(1077,1058472370632253582),(1078,8634098664021563957402),(1080,1094498966815842487),(1081,1099011915513651410),(1082,8412728729038313152669),(1083,124806650757288),(1084,68917073743773313178796185),(1086,1099011914909573335),(1087,990912328102273181),(1088,129207314825403),(1089,68915671624569631903293594),(1090,1094478076094898346),(1093,8412710711340798935190),(1094,596756014607177867081553363110),(1095,129207784317098),(1096,1080943078694838302),(1098,1040432681274720431),(1101,15503171614),(1102,8375664084311025746090),(1104,133605361377451),(1109,8486430115490425069607),(1111,15704998003),(1112,963872585039691799),(1113,1094495120404390089),(1114,15436873824),(1115,15705309280),(1116,15034171488),(1118,1982678),(1120,463918595744325646),(1121,129207784661167),(1122,1080993118353318063),(1124,1058471271926030543),(1126,914292853273387022),(1130,544971293066715168),(1132,1982698),(1134,3800470679781707800623),(1135,806192165813674015),(1136,3210089283435748392991),(1137,7600346814585157967894),(1138,927837185045168150),(1139,644062579161038879),(1140,1121523314097250473),(1144,67706560945655459191447566),(1145,1058442131310518414),(1146,842269349196734606),(1148,4464621008333423632416),(1149,72542264296171569928200206),(1151,129758144454826),(1153,9150404751430273728542),(1155,78617229123606),(1157,563001085074538528),(1158,4612231007314721300512),(1161,136351656902713),(1163,1094492919233421465),(1164,7674566196924947480712),(1166,16108044400),(1167,16107913328),(1168,1117005969499996217),(1169,65289853400915678606860424),(1171,1080977166776803358),(1172,1026919682966642856),(1174,73451099037210425460940954),(1175,4464575989931483717654),(1176,15704997918),(1177,43525941701110665952231454),(1178,128655344189494),(1179,1916958),(1181,68917073739273562312286415),(1184,1982650),(1185,14630912016),(1186,15436824678),(1188,15033630753),(1189,5608458770086332391440),(1194,1040450275608486038),(1196,98967590600819),(1198,1035941176475836487),(1199,126459072700619),(1200,4169428079254035374094),(1201,130307833176253),(1202,16643981427),(1203,4929207435027467398317500863725768),(1204,680086977596620831),(1205,1094495120404119727),(1206,4169428084752130891790),(1210,360331405596942367),(1211,1058472370632253585),(1212,1094503916833038551),(1214,524347),(1215,123159127375905),(1218,355810761995796511),(1219,16643981403),(1220,16643981371),(1221,1080993116742566029),(1224,4612194984014522097711),(1226,126458200187035),(1227,15705268379),(1228,1523776),(1229,8892357580805170086086),(1231,113262180294671),(1232,65289816399338940839149704),(1235,557129238669591904271804588063),(1238,128657893703713),(1239,1085494515534741673),(1240,1080977169930641450),(1243,68916852234211894783967389),(1244,123159932780577),(1245,4169428061659701960721),(1246,4169401060405050335257),(1248,1035907085978050593),(1251,4169256924873861881881),(1254,508960090381090833),(1255,71031291772864227788972058),(1256,544988887400505376),(1258,292766415130460187),(1259,34155069282443334821085215),(1260,1058448728514699406),(1263,16241590296),(1265,131949717233711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563737,get4 s2563737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4093807f08a1 0x9cc496820680ff 0x14028800f0022 0x1bc3cb83810dd2) (w 0x111422385850cd2 0x33c3a7897d0ab6 0x32c066825d0192 0x1092007c4ed04fe)) (q (w 0x119400781278292 0x1fe40db400f89da 0x64622285f28293 0x65e0db823b10ae) (w 0x67625780d90b05 0x69e24e80d50931 0x69c07480d90979 0x69e109887681d3))) (q (q (w 0x6be3c6842910e5 0x9bc243893b0685 0x1ba432d87548367 0x19e401241b38366) (w 0x7ee22385b4838b 0x92126c2d70049 0x684012419f833e 0x97620d80248343)) (q (w 0x9213bc4190049 0xe34012428f883a 0xb5e2088392853f 0x9216fc4150049) (w 0x104416e42eb882e 0xb4e169802485bb 0x9216ac2d50049 0x1b3c01241a38346)))) (q (q (q (w 0xc6e208839085fb 0x92191c7050049 0x1e3401243258d06 0xd261cb80248687) (w 0x921aac6230049 0xb94012436d8902 0xe363a9802485cb 0x921c8c78f0049)) (q (w 0xa2c01243938c1e 0xe5629080248517 0x921cbc52d0049 0x1f4401243ad8fa6) (w 0xf6e34380248773 0x921f3c4110fa9 0x6d401243f38f52 0xff62168024836b))) (q (q (w 0x92204c7ff0049 0x1c8c012440b90fa 0x105e4428024882b 0x9220cc4930049) (w 0x1f2c012441b8d4e 0x107e4508024883b 0x92211c63d0049 0x14cc01244298e02)) (q (w 0x10f64598024885b 0x92225c5e50049 0x1d9c012444d90e2 0x116e3b1802488a3) (w 0x92238c8510049 0x10444a04477922e 0x12064b3802488f3 0x92243c4111179))))) (q (q (q (q (w 0x2bc012448b92d6 0x124e3188024815f 0x9224ac4950049 0x1bec01242038406) (w 0x12ae40f80248933 0x92257c7b70049 0x3fc01240fb81f6 0x12d6208851e81ff)) (q (w 0x1742265c41111b1 0x10444ef44cf8822 0x134e337802489a3 0xb6a26bc7030049) (w 0x25e401242db8822 0xc3e18780248823 0x921d2c3a50049 0xf8c012447d88fa))) (q (q (w 0xcde19b802487c7 0x92037c06f0049 0xc4401244d98d12 0x57e0af80248623) (w 0x9205dc0bb0049 0x3c01240b7816e 0x960d78024801f 0x1cda0d7c4430ab1)) (q (w 0xde42a544df861a 0x150406784fc86f3 0x32448c44e589c2 0x8c27244e989ca) (w 0x20dc1c2892289d7 0x13be29a8540870b 0x15342748385870a 0x1392274c4e50192)))) (q (q (q (w 0xe162a680c9070a 0x20405a81af061d 0x8c01c8019002a 0x13a427280c9011e) (w 0x13c6221830e811f 0x542a08535070e 0x32404380810032 0x23c01c83850ab2)) (q (w 0x1bc42a7408789d2 0xa1c12283bb07d2 0xdfc2ab8553097e 0x11941978333064e) (w 0xca42a0853508c6 0x8c00c805902fa 0x139401c83850a9a 0x324043809709d2))) (q (q (w 0x4bc0d88786810f 0xd9c34a8059017a 0x3242a68463106e 0x23429a823309ca) (w 0x14d2046c541010e 0x1534046808f865e 0x9c047408d8a82 0x13942a68541011a)) (q (w 0x23e41b8386811b 0x2f40d880a3042d 0x118c1b28695016a 0x13ac29a84e50192) (w 0x2d210bc087010a 0x6400a808109e2 0x13942ac80c90072 0x21604384eb010a)))))) (q (q (q (q (q (w 0x21402888370a69 0x3242a68541042e 0x4bc02c408589d6 0x14d4231883703de) (w 0x73427580870a9a 0x324042809100ca 0x1662a084e5011a 0x5fc1c380150569)) (q (w 0x124023804309de 0x1427280c90a9a 0x6c40f7404380b2 0xf943688550808f) (w 0x58c00d801d054a 0x32402a829d0576 0x15042a984e50ab2 0xa3c05287b08093))) (q (q (w 0x6bc19381b9035a 0x1340ad83870f0e 0x10c00180ad0092 0x140bf84650192) (w 0xe2a684e500b2 0x5fc032808b011d 0x12c43c4043800a 0x9e002817f004e)) (q (w 0x9c05e80030169 0x3242a6817f0086 0x13bc02c800509ca 0x3542a0400383d2) (w 0xe00184c109fa 0xd12013c4690189 0x120a021c24d014a 0xd7c1d84049918a)))) (q (q (q (w 0x14c443f85488097 0x1174200404d888e 0x15040c482a70006 0x15623285530ab2) (w 0x231202cc26910fd 0x1342ac4085853e 0x141402580550a8a 0xccc1f98070809b)) (q (w 0x20dc11b8387061a 0x93416a85450b6e 0x20ec1348531059a 0x111c146854910fe) (w 0x13425080f70096 0x15340d785050ab2 0x41409f88168097 0x9343758492809b))) (q (q (w 0x153436c837880ab 0x1541a6830d0006 0x13f438e84e080ab 0xc44083a50a7e) (w 0x93402a842900d6 0x1c613982fc80ab 0x49202ac0550519 0x24342d94087891e)) (q (w 0x22e2d285a70b6a 0x12b2046c5b90b4d 0x83c2c6408f9296 0x111c33240918416) (w 0x1724087810d0212 0x2f61af883a815b 0x16a420481750a8d 0x17c23285e90dea))))) (q (q (q (q (w 0x1534231804f0bda 0x102c20a85e70b76 0x19944ac8253088a 0xe84118839b015a) (w 0x4241cf839d046a 0x143207bc10d021e 0xa8c2a388c1006a 0x16a420485bb00be)) (q (w 0x94c37a840b009e 0xe84118839b12b2 0x4241cf839d046a 0x3dc2eb810d021e) (w 0x18ac2f640f78bd2 0x3dc0564125822a 0x179c22285f0815b 0x230c24140ad815a))) (q (q (w 0x111420a85c90bce 0x43c3328253088e 0xe7408683a10212 0x42408789590736) (w 0x43c4ac40f7821a 0x49209fc10d0212 0x1534027805f08c2 0x94c22284150bce)) (q (w 0x4fc26981990cca 0xe6c05680f70a8e 0x42440a839f0742 0x3ba027c10d021e) (w 0x118c07340ad8072 0x32405a80cc81ef 0x4361af86448213 0x42600a800d0211)))) (q (q (q (w 0x43e009801d0169 0x1eea092c9070535 0x3e41c340f381e6 0x82c2ad40f9856e) (w 0xaa428540918122 0x144424e851306ee 0x58e08a8732827f 0x9720bac0e10101)) (q (w 0x9c409241898a4e 0x20f41388294824b 0x1ac07781250a16 0xc0c1ba81750606) (w 0x414346412582ea 0xc6c1f28713023e 0x2324190801706a6 0x13c38386af04da))) (q (q (w 0x934168826d1336 0x5d418180e1024a 0x132c126411f809e 0x47c2e6811f02ea) (w 0xaac26782d2823f 0x5d418181b30cf6 0x209208fc04f023e 0x240c2804125867e)) (q (w 0x6b608f81fe82eb 0x262a0d7c11f0609 0xb7405741b18022 0x7be027823683d3) (w 0x192a0ffc04f0655 0x13c155420b809e 0x85e02786e2841f 0xd0a118c04f065d))))))) (q (q (q (q (q (q (w 0x13c0884235809e 0x8de027831e8223 0x1aa2129c04f0c29 0x13c198428f809e) (w 0xa6e0278394852b 0x20da152c04f0f91 0x13c32d42ab809e 0xaee02786aa856b)) (q (w 0x222a18fc04f1105 0x13c2254321809e 0xcae02784808653 0x7f2197c04f1335) (w 0x13c10141fd809e 0xcc602786e88407 0x5fa199c04f10e9 0x13c4db417f809e))) (q (q (w 0xd0e027877a867f 0x24a1a9c04f1251 0x13c4644093809e 0xdd6027888c86cf) (w 0x1372161c04f0585 0x13c4294377809e 0xcde027833686f3 0x2ea012c04f0049)) (q (w 0x13c0d940bb809e 0xe16027882e8367 0x1862027c04f0db1 0x61e0c3840107b2) (w 0x1d1a1cac4450b41 0x47c4aa439b80ee 0x21242c8411f8e5e 0xe7e11b811e873b)))) (q (q (q (w 0x76429586510ab9 0x11842bb859f0b42 0x15da1d0c3950b32 0x11942ca83a101ba) (w 0xeee22485a08743 0x125c27380d10b29 0x8fc2c8828f0662 0xb8c15d832f0cba)) (q (w 0xde436183470052 0x3461ca859904da 0x102c0f782ed0821 0x92e14f83490496) (w 0x11611282230089 0x1142c780a901a1 0xeec2ae83a10a4a 0x1684063859481a3))) (q (q (w 0xab418681ff042e 0xe6c2c88243023e 0x3442c983950b32 0x31c022858e818f) (w 0x11628183a10a4a 0x31e2c984470b41 0x2204068c4490ab9 0x16842238593049a)) (q (w 0xc941b686ec8577 0x111c2c982ed849a 0x168423082bb071e 0x16542d08443073a) (w 0x88c23084650b3e 0x82a022c045044e 0x88c30e420b8f5e 0x1cfc2cf42278452))))) (q (q (q (q (w 0xc9634c862a8577 0x140c06e84630b29 0x110c2d043498aee 0x89e113859686db) (w 0xde409e89850b1d 0xf5c273439b8fc6 0x166c0c2839b014e 0x1ac414f85a1008a)) (q (w 0xa7c28185770692 0xdb429283950b32 0x89c2d084470b26 0x88c39f42278a4a) (w 0xd26022859b0452 0x166c08983ff0955 0x7141f48325008a 0x1142cd8185027a))) (q (q (w 0x14942cc83490b2e 0x15c25343258412 0x4cc201829d0082 0x12ac42d83bf0272) (w 0x59c0b481130052 0x1142cd8185064a 0x167c1a48597053e 0x86c06485990a4a)) (q (w 0x764022859b030a 0x76411085250b3e 0x15dc0c282270b3e 0x14941ca80450b36) (w 0x184c2ca404186da 0x4ce1dd855c80af 0xa7c3ef40418082 0x6ec0ac81328273)))) (q (q (q (w 0x118c15d41678082 0x1142cd82290446 0x89411180570b2e 0x59c2c780450b36) (w 0x114042813280af 0xe542cc40418082 0x15c1b68041008b 0xa7c04283ac8083)) (q (w 0x168426c80d080af 0x31c02280410a86 0x47c129865c8083 0x1061b68040808b) (w 0x31e14f83ef0fb1 0x118c14d822f0469 0x9dc0ae81551002 0x2cc1aa812d053e))) (q (q (w 0x118c400829a81a3 0x8bc16983e30222 0x2cc1aa812d053e 0x622099c0c701a2) (w 0xf1418483c90396 0x34409982d903de 0xa7c0e2827d066e 0x34606383550166)) (q (w 0xf141e9822d07b5 0x4d40cf845105ca 0xa7c068801f0722 0x31c0598355025a) (w 0xb6423182348167 0xa7c13e81ef0482 0x9c420440c78166 0x3461fc810507a6)))))) (q (q (q (q (q (w 0x116c0e282d308ca 0xa7c063822f04fa 0x12420e412d88c6 0xc1c42d83d30396) (w 0x11941fc80d1020a 0x9f419b845b038a 0xa7c06382e5045e 0xe42024c12d08c6)) (q (w 0xf6a00fc049003e 0xf7411980c788ca 0x120a068c049003e 0x4b614f8107033e) (w 0x12ac09688410269 0x41c422412d853e 0x4b417883d3026e 0x41c427412d853e))) (q (q (w 0x54409683fd08e2 0x8d4122830307de 0xa7c0f783f108c6 0x12400f83dd0166) (w 0x8b406340b381a2 0x126024801f07ba 0x2cc14f876b03dd 0x7e068801f0092)) (q (w 0x80a024c3710dd9 0x4744e740b3834e 0x133c46184ca818f 0x31c23c40d18636) (w 0xe1a063c4cb01a2 0x2a425a40d186be 0x33c0638368820f 0x26c05184f90a32)))) (q (q (q (w 0x3842da858d08f2 0x2c4b240c78886 0x13440a881df040e 0x110c2c684cb00f6) (w 0x23fa005c479018e 0x73c26787c302c2 0x7540058151040a 0x4b623c80c70996)) (q (w 0x4b419f811b10bd 0x75400581d102a2 0x2e23c84cb099e 0x132c2c686a50f25) (w 0x2e00584790886 0x81c23c87e90995 0x133c005815104e6 0x2e06384790996))) (q (q (w 0xb44063c2ab070d 0x178c19380bd06be 0x36406e84db0972 0x2c064822b01aa) (w 0x110c2c68479099e 0x11e408384430a32 0x132c23c8151099e 0x41e17f88aa8017)) (q (w 0x276435f87810221 0xba419c412d829a 0x4140a14133860e 0x12940698500826b) (w 0x652069c0e9098a 0xd443b940e980ce 0x50e39a854a826f 0x53628c80d50b19))))) (q (q (q (q (w 0xca20aac01f0b99 0x1f920b3c5cd132e 0xc1a0c4c1ef066e 0x62619b818905a6) (w 0x9f420f81510cad 0x15ca0c4c29f0312 0x26c09641958356 0x69e24b872d0052)) (q (w 0x116c14f801d0fc5 0x54401041bb82a2 0x74612885868043 0x74406e80bd0bb9) (w 0x12c447d41d18a26 0x88647383788437 0x11ba000c0410001 0x10418c42238082))) (q (q (w 0x28602080a0844b 0x144a020c04100c1 0x17a030c58701ba 0x28c24c42278ff2) (w 0x8ae05483288453 0x122a0dfc199037d 0x1fe402f8781070a 0x144c0e887270966)) (q (w 0x107c130826f0b5e 0x2a4115834b00d6 0x74612685870bba 0x17c158882b0c5d) (w 0x16bc3fc841f0032 0xd140278331072e 0x2f427980cf0696 0xd042c3824d03a2)))) (q (q (q (w 0x2f42798587019e 0x144c035824d03a2 0x17720e8c91f0456 0x56402f422b80c2) (w 0x8ce11c83aa82b3 0xa920f4c1e91049 0x8fc33d425184de 0x9bc36987cc847f)) (q (w 0x9bc15280e1007a 0xd9c3004253807a 0x18e43d6817b0766 0x2a400d826f007a) (w 0x9bc01e82a504a6 0x152c4e684a084a7 0x2b412842618aa6 0x3244d080de84ef))) (q (q (w 0x37c068827681bf 0x9243f8822f04aa 0x20406480390526 0x9dc086825101c2) (w 0x37e1288039019a 0x43619882b5047d 0x37c056826f068e 0x6cc13b40df84a2)) (q (w 0x224421740df81be 0x268401341b389fa 0xe0c33d81b304aa 0x384040846506fe) (w 0xe4014825300be 0xad4198835f01be 0x944335810d06b6 0x19ac19882b50dbe)))))))) (q (q (q (q (q (q (q (w 0xd9c265402784de 0xbf41a380450636 0xaa40c3404584de 0x43625085530aa2) (w 0x61e28989cd0939 0x14ba086c8e70219 0xa40868461092e 0x9c06f82510072)) (q (w 0xd1c1a680450b6e 0x94c02f80e104de 0x37c128802911e2 0x38402285b7004e) (w 0x1f6c197410d926e 0x142c2878187022a 0x155a0c3c05f09fa 0x16dc110846113a2))) (q (q (w 0x116c1b38389030e 0xd34171810d002e 0x11416d834b068e 0x94401c80df004e) (w 0x6ce13780e104a6 0x16dc0d9822104c1 0x116c1b38389030e 0xd34171810d002e)) (q (w 0x11416d834b068e 0x94401c80df004e 0x6ce13780e104a6 0x61c0d982210a95) (w 0x4341b3845b0712 0xd1c16d834d05c6 0x9c02285b70696 0x94401c801701be)))) (q (q (q (w 0x9e12980e104de 0x18d406d820b0849 0x2dc0d2810b0d1a 0xb0c249824d07a2) (w 0xf94202886b0636 0x26c070826f06ce 0x2a400a80a50036 0xeb44ca4039804e)) (q (w 0x9c05480e1115e 0x11e201cc039071e 0x3a022c0270152 0x1160228027014a) (w 0x2de01380a9089d 0x6c05b845b1261 0x9bc01380390152 0x6c02287848037))) (q (q (w 0x5413786d30b6e 0x30a01cc039004e 0x156205bc2b70e1a 0x138405b854b0d02) (w 0xa74022801b0072 0x26c0528015052e 0x9bc0708253004e 0x9e12683448037)) (q (w 0x38a01cc3a30355 0x183401c85f9053e 0x113436e89e308c2 0x15d407d80350346) (w 0xe44b484228073 0x1b7201cc57501f6 0xe42f1846513c6 0x15d407d80350346))))) (q (q (q (q (w 0x1994231841a8073 0x12540a882150426 0x55c24a40458452 0x1140f081e50cca) (w 0x3c26d85e30452 0x1162c680d501ba 0x125201cc03900bd 0x15d40ea858d0d4a)) (q (w 0xe60f88038814b 0x1ac0a583410931 0x29401c81a3039e 0x146201cc51903e2) (w 0xfba01cc039008a 0x10c2022c14f0d3a 0xa7c20e40a586c6 0x146406e858c816f))) (q (q (w 0x7b414a809881b7 0x37e03b81c28133 0xd4085c2a30275 0x4ee0408096821b) (w 0x7020abc14f11fd 0x6240b34187822a 0x5ec097835282cf 0x101c1f6412f82f2)) (q (w 0x36e06d85e282f3 0xc120bdc74f0a31 0x6b436641a585a6 0xc9c1c3817f035b) (w 0x32406980ef019a 0xee01d805e8367 0x2d20e7c3cf0b15 0x1e9402f406780ce)))) (q (q (q (w 0x64e0c9805e83ab 0x195c300835f0821 0xe944d641e1801e 0x784403817908a6) (w 0x24620bcc479001e 0xa3c002843d0032 0x324053802705fa 0x5e407784ed1292)) (q (w 0x26e422380da83c3 0x36a0f0c1e103cb 0x7820f6c9ad088a 0xccc03341e18016) (w 0xaaa033c023063a 0x82e1c380b505ce 0xd7c1b281ad03d1 0x15f20f4c20b02fe))) (q (q (w 0x19c0f480bd088e 0x5e406480a30046 0x20c06580d3029a 0x194155420b83c2) (w 0x12d2079c0f3070e 0x6b402880af002e 0x3cc1c0817f000a 0x7a405e830700f6)) (q (w 0x5e406480a30046 0x3a002c1e1064e 0x82c04f80050016 0x26c402f401783c2) (w 0xc12028c13d0296 0x1dc41038791057e 0x28c19383170042 0xbcc25282a7005a)))))) (q (q (q (q (q (w 0x82c04f84a900a2 0x3340f0850108ca 0x1612010c179002e 0x43c05a83eb0362) (w 0xe042c18065041a 0x6cc08f820f053a 0x28c179858d0042 0xc9c00b80cd08ca)) (q (w 0x5e4064820b013e 0xb044e0401783c2 0x2d400886c702ee 0x34c17980650212) (w 0xe1c14e82b7041e 0x4623180c902fe 0x9fc07c80cf0591 0x6b400880cb019a))) (q (q (w 0x460f08017023e 0x85c06580e901a5 0x44193831d06fe 0x332008c1e10192) (w 0x4405186d7056e 0x12e2008c1e102f2 0x53406c809f000a 0x42010c17b0a32)) (q (w 0x782008c1e108ca 0x12d2010c0170042 0x7aa028c2dd0f8e 0x1440138065888e) (w 0x5e41278791060a 0xe0406983270042 0x440f08465058a 0x7bc135806480a3)))) (q (q (q (w 0x4423282c500a2 0x840bc81e10702 0x2ba028c1790146 0x14406883870016) (w 0x4406480d3064e 0x2f4425401183c2 0x8c04f81e901aa 0x28c008800500ce)) (q (w 0x78400b81790192 0x14221800e800b 0x121413240058042 0xb404740018002) (w 0x63402f4011818a 0x8635f805e802f 0x17a011c8e900bd 0x14ac02f402d834e))) (q (q (w 0x19646f80e280a3 0x80a033c12d00bd 0x17a047c0b3042a 0xb5426b4085810a) (w 0x2d608981c28167 0x2742026c18d0099 0x62c09a40bd867a 0x33607e869e8197)) (q (w 0x1232074c0770a09 0x1692079c38b0446 0x11fc0da40f983f6 0x1e7c122829f0312) (w 0xa7c08e80bb077a 0x42623285e28177 0xd5a087c6610285 0x1324262412d853e))))) (q (q (q (q (w 0x115c1128086826b 0x159c1d182a113a2 0x21e2ba83fb0ae6 0x21a0a1c90b13a1) (w 0x195c12585b70ac2 0x1ae2043c56508f2 0xa8c0728185119a 0x15c2b0837c81cb)) (q (w 0xa8c072805f025a 0x195c2b280870ade 0x31202bc479053e 0x40c06180a100ea) (w 0x30a043c03503ba 0x7cc28e808713aa 0x17c01a825b0892 0x16dc02b89890176))) (q (q (w 0x21e23c86570496 0x28646a81f50e59 0x16dc04389890a0a 0x15c23c86570496) (w 0x230c02f405788ce 0x12ac356842c810f 0xa7c0c481470396 0x6c02b84368177)) (q (w 0x119402bc9990cae 0x40e04888d481cb 0xd6c32781250469 0x3943b48125853e) (w 0xa7c32b80570176 0xb5405b40bb88f2 0x269c0cd8386816f 0x128c15588d50122)))) (q (q (q (w 0x157c2b9853f04ce 0x4b646a850481cb 0x12a048c9890122 0x3944c480910142) (w 0x119411a82cd024a 0xeb42db80e9016e 0x195c23c80bb053e 0x266432b801b00ae)) (q (w 0x201c22480da80af 0xd7c218409180ae 0x15c067827f0143 0x15e4cc80910cae) (w 0x1ac26f8341004d 0x24608f824d0e42 0x16da02bc0570c01 0x6ac08440b78652))) (q (q (w 0x28423340bb8c1a 0x15c05d84f90c02 0x2762ba809d0cae 0x2860358077016d) (w 0x16ca05bc12d0c19 0x2da05dc0770c22 0x2762ba81f5013a 0x22d205bc19f0f15)) (q (w 0x17c23287b901da 0x30c0148335133e 0xe4a067c0e1086e 0x9cc01b81b10e2e) (w 0x13c1c1838100f6 0x13e1268411048e 0x13c2db823b0089 0x119c0618029066a))))))) (q (q (q (q (q (q (w 0x33c30389d700be 0x17e43068601086e 0x11e402b80e10aea 0x60a022c657013a) (w 0x13e1c78935075a 0x178c13487370925 0x10a4186832703fe 0x1dc03685b709b6)) (q (w 0x13c2ac80c100d6 0x15c04e8657008a 0x1a443ae404588f2 0x158449780bf0522) (w 0x157c2b58573069e 0x26c03885b712ba 0x55a027c0e10ada 0xa414088f307f2))) (q (q (w 0x157c23280c50e52 0x15b404d86d501c2 0x1ee070855f044e 0x230414882750001) (w 0x1ec02d80bf00ea 0x1c42db895d009e 0x15ac28d833b0136 0x3842af84450ada)) (q (w 0x1b6c3d783208003 0x9340ca834f0822 0x11432b80010ada 0x1c7a027c05708f2) (w 0xa0402f80b711e6 0x30c38d8029133e 0x13c060806b1162 0x15b4070855f0002)))) (q (q (q (w 0x195c23c804500ae 0xbf2000c0450892 0x195c02b83ad12be 0x13e04d800108f2) (w 0x1584219845911a9 0x257417d405b8ae6 0xd141a382cd04da 0x15b4081807706be)) (q (w 0x26c02785b700b6 0x15c2b98657008a 0x13e000842b0a7e 0xd8c271405b8182) (w 0x1594134873b0926 0x130c186832703fe 0x16c035806d0852 0x11e402b83ad071e))) (q (q (w 0x429f8657008a 0x429f804f0306 0x7ba000c0450892 0x2662022c1ff0d96) (w 0x1b8419540018002 0x37445a404f849a 0x180202bc0570002 0x11e4007835f0862)) (q (w 0x2664000865700ae 0x15e08080f28003 0x70c0e081a90081 0x112020c1150062) (w 0x7bc11e81ff035e 0x16e1f7805e808b 0x17a038c11700bd 0x5cc02f4075829e))))) (q (q (q (q (w 0x2760a5805e80f7 0x17a05bc11d00bd 0x5bc02f40bf82e2 0xf601e805e819f) (w 0x17a01bc03700bd 0x63c02f40e18232 0x3a60c5805e81cb 0x17a076c14100bd)) (q (w 0x19dc02f40f38d82 0x40e1f3805e8203 0x17a084c7bd00bd 0x202402f41179016) (w 0x476411805e8233 0x17a092c49100bd 0x204402f412d8c5e 0x52e329805e8283))) (q (q (w 0x17a0a6c89d00bd 0x594472414f86ae 0x5be47a805e82af 0x17a0b8c7ad00bd) (w 0x14ec02f41738916 0x5e60fe805e82ef 0x17a0bdc3c300bd 0x1d5c02f417f8b8a)) (q (w 0x62e3d3805e8307 0x17a0c6c85900bd 0x60402f418f8ec2 0x65640b805e8303) (w 0x17a0cdc9af00bd 0x225402f419f8562 0x6a61ba805e834f 0x17a0d6c66700bd)))) (q (q (q (w 0x11f402f41af86ee 0x6ce462805e8363 0x17a075c0eb00bd 0x1fc02f41238246) (w 0x136026805e80ff 0x17a09cc1650271 0x1ecc02f408f811e 0x4be097805e82cb)) (q (w 0x16da02fc0cb00bd 0x11b41d340cb800a 0x421241b588e6 0x8e4035830a8003) (w 0x77618880448397 0x4540e081cb0c39 0x4d640e81348397 0x109a000c0530001))) (q (q (w 0x442029c2f90472 0x25c0e686950252 0xc3411c83088253 0x90c13c839e839b) (w 0x47e196811e83c3 0x18603084630bb9 0x20f4c1f10001 0xb42df415982b2)) (q (w 0x42a981d10a26 0x21e18d808683d7 0x20f8c85f0001 0x68400041038206) (w 0x5460a880008343 0x2054c0a90001 0x28c00040a7814e 0x7ce10080008147)))))) (q (q (q (q (q (w 0x20fac2050001 0x68c00041fb840e 0x27604e80008347 0x20fcc1f90001) (w 0x40400041fd842a 0x7fe3bc80008203 0x208bc1170001 0x840004125824a)) (q (w 0x4b609680008043 0x2100c31f0001 0x105400042039102 0x81e20b8000840b) (w 0x2105c4190001 0x534000420d889a 0x5be0b78000829b 0x20bdc17b0001))) (q (q (w 0x1e64000420f892a 0x85624c80008427 0x20c5c18b0001 0xd0c000418f831e) (w 0x6060c08000842f 0x2110c4af0001 0x3ec000405180a2 0x67e0cf800081f7)) (q (w 0x20e4c1c90001 0x3fc00041a98352 0xfe01f800081ff 0x20e9c1d30001) (w 0x136400041b18362 0x6ce0d980008447 0x2112c3610001 0x3ac000415f82be)))) (q (q (q (w 0x48e091800081d7 0x2113c7810001 0x134000407f80fe 0x16602c8000809b) (w 0x2042c0850001 0x8a4000408f811e 0x5960b280008453 0x2033c0670001)) (q (w 0x6ec000402d805a 0xe601c80008377 0x102000c1d10001 0x3cc088404183d2) (w 0x86113802101e7 0x16320e8c1f10995 0x2620f4c44503b2 0x2c41c9811104aa))) (q (q (w 0x12411b81ef03fa 0x9c372807d05de 0x2a412681f50652 0xe3c1dc82ed0166) (w 0x9e04e81d103e2 0x1dc309869105f5 0x6dc49b81970f0a 0x16dc146891d116e)) (q (w 0x7b40f8801b004e 0x68c071402783e2 0x1c40e440498996 0x124013407183ce) (w 0x2ec2fb402783e2 0x25433083130a2e 0x4a426640958b6e 0x2c4313809504ae))))) (q (q (q (q (w 0x7bc1b88175081e 0xb3416a81f712c6 0x16dc04081ff068e 0x8240ac81730032) (w 0x173c0c1812b0246 0x44403d8119022e 0x7440cf81a1035e 0x9c026809d03e2)) (q (w 0x13b40bc80ee809b 0x136013804d1292 0x9e0268461004d 0x2a403a80870429) (w 0x142013c0270092 0xb42db404d83b2 0x21e00a816480a3 0x8243ba80371285))) (q (q (w 0x21c00080670316 0x14401384cf07ee 0x212c2e680270762 0x9c0f24051804e) (w 0x1342be405180a2 0x1834026858c812b 0x2542e9404d8ab2 0x9c02684470a92)) (q (w 0x3ba026c05108c2 0x14403a804d03aa 0x160a026c0270b9a 0x162c2a085790e56) (w 0x25618d805a80a3 0x25410a817708cd 0x9c003804d00ea 0xec0b74007809a)))) (q (q (q (w 0x4440f181c88133 0x2c603880ed017e 0x16e18d805b0995 0x3ec03a8229026d) (w 0x9c2e684610302 0x2ee026800700b6 0x2ec2e384470071 0x2ee026805b004e)) (q (w 0x13b40af80a3011d 0x1c402d80bb000a 0x1e013804d000e 0xd12013c9870ba5) (w 0x652026c35b05aa 0xd7c10c87c5020a 0x89c0108019068e 0x1c096809d03f6))) (q (q (w 0x1732047c4cf00b7 0x2fe03a80bb80b6 0x3b60fc873d04b9 0x1ec08988331289) (w 0x6cc0f583890246 0x3be04780bf00b6 0xc9c07a83b7070d 0x2be057824700fa)) (q (w 0x2bc2db802d02e9 0x33c3e281ad0096 0x19c0d982eb01de 0x8240fd805b000e) (w 0x173404780bf03ea 0xb6003846500b6 0x1ea02dc88f0231 0x442047c1310256))))))))) (q (q (q (q (q (q (q (w 0xb202fc05f01ca 0x21c01640af8152 0x21e0f486a0805b 0xb601680af0b99) (w 0x17c25489611285 0x247c0e1811300f6 0x1d400180cb128a 0x1dc093405f8332)) (q (w 0x564014846500be 0x1c033818f044e 0x1d401680030196 0x28c007405f83e2) (w 0x17c04a802d015f 0x2ea04ac4cb00bf 0x29c2e640bb80be 0x17c04a80bb001e))) (q (q (w 0xb60038463005a 0x17e104813d03e9 0x1ac204ac1350b15 0xb403382150636) (w 0x2ee054806780ea 0x63423b815b0221 0xc6c0d88075040e 0x2fe01680670d5a)) (q (w 0x111c11d873f0ba5 0xe407d85b7128a 0x174c0ef8120819f 0x2fc04f84470afa) (w 0x118c1048039019e 0xe2418d80a3040e 0x1c0c080bb0d5a 0x11940338075005a)))) (q (q (q (w 0x1240164007800e 0x2740fd4007800e 0xa3435e8144805b 0xe0c0498913126e) (w 0xd1c1ae80690102 0x1734233804d05fa 0xb40d080850332 0x8400c81fd0d2a)) (q (w 0x40c04e81f5000e 0x15e4409858c8073 0x12c35985850b0e 0x5f407284670f86) (w 0x4440708109035a 0xb40d080850072 0x40c010807f03ea 0x4ea01cc007013a))) (q (q (w 0x39401780d30dfe 0x42408e808f035a 0x3c0fe811101c2 0x7d401c80c9000a) (w 0xb404e81030342 0x2242be402d800e 0x1522017c585094a 0xbda01cc559021e)) (q (w 0xbbc066846909f6 0xd1c2db8081059a 0x11e02381730696 0x5d41b588d50a6d) (w 0x3c0ea8019008e 0x1fc0b081fd038a 0x82408881af0052 0x66c0fa82270042))))) (q (q (q (q (w 0xb40818465013a 0x54079402d800e 0x19e05484ce808f 0x4640164069805a) (w 0xa14016407f813a 0x2260038069010a 0x16e003829f00b5 0x23e01681410111)) (q (w 0x8240cf821f005d 0x4440d0847503e6 0x1fc0be8193002e 0x22402d84650336) (w 0xb404e8069000e 0xb403480af011e 0xfe436a84ce805b 0x56c00c810108ce))) (q (q (w 0x49403a807b03ea 0xb405b814f05ae 0xb5c0928015000e 0x1c016814f016e) (w 0x68c04e80ea805f 0x1c016814f005e 0x69c0a68314805f 0x27403d81a9002e)) (q (w 0x1c016802f016e 0x152c3b98544802f 0x24cc288402d8aa6 0x144c28c84550a16) (w 0x16e0338102805f 0xee04c803b01e5 0x1bfc11b830f050d 0xf2c08e82df0882)))) (q (q (q (w 0x85c1fa817f0046 0x3400c81f503fa 0xf42318037058e 0x8e003802103f6) (w 0xc140f782eb0f11 0x19e11b8007034a 0xecc120838d03dd 0x1c187828700ce)) (q (w 0x11a4008808c80cf 0x10fc04b813f0ffa 0x1d3400482b3077e 0xd34116802d048a) (w 0x7fc1a386a3059a 0x2042e685b710da 0x4140b0807b00ce 0x8c07e82190f8a))) (q (q (w 0xdc00c800d058e 0x21400b8463007a 0x27401081f503f6 0x5ea004c05b000e) (w 0x540f0400d83fa 0x127c23480c08023 0x210c14584390876 0xbc0b882cb0766)) (q (w 0x6b4054801d0dae 0x41400680fd0022 0x5c231803b008e 0x26c003805b010a) (w 0x98a006c09d0012 0xc04054803f06f6 0x118c023811901d2 0x240038085002e)))))) (q (q (q (q (q (w 0x7b402d800d013a 0x16c042801708c6 0x2741134009800e 0x16c04282850012) (w 0x2600b8461000e 0x63c0c582010f89 0xb5c112814a801b 0x854038807b001a)) (q (w 0x7240f1812f0162 0x240038017016e 0x7240f1812f002a 0x1c00480b7002e) (w 0x5a431d8106800f 0x1382004c1850c92 0x1fe4003400d8f7e 0x2e00584868023))) (q (q (w 0x1e844ba806b0399 0x84a00ac2a30ff2 0x1f40c4401784e2 0x1c14f80528033) (w 0x15e200ec5b70016 0x13142808541081a 0x8e320821a8043 0x3fa016c641000d)) (q (w 0x1fe4061806b0136 0xd400580fb000e 0xbe00580fb000e 0x15fc2bc80d70989) (w 0x8e01185b6806f 0xee26381d70a89 0x1c01b80230022 0x6423485b7101a)))) (q (q (q (w 0x8e23089490016 0x7201bc157000d 0x64234802309f6 0x441b7401d8016) (w 0x2c4068007006e 0xc8c19b80c68047 0x34c053835f00b2 0x7c14f80c9001e)) (q (w 0x119401140378016 0x742318913006e 0x66005801908d2 0x252400386410041) (w 0xfda00ec00b0002 0x26f41a683590086 0x14042bf8579098a 0x1f0201ec00b0002))) (q (q (w 0xfe12684290216 0x104c1e681d7075d 0x2c008806b007e 0x2c0008007006a) (w 0x75c27e403f8076 0xf401f8043897a 0x8200ec949003a 0x1cec25d403d9292)) (q (w 0x10a4194830d014e 0x1b426684db0826 0xf3201fc06b0016 0xfc2ac8055088e) (w 0xfe00387f90016 0x1514455806d0381 0xfe003803f098e 0x6640e58389028d))))) (q (q (q (q (w 0x2c42581bd049a 0x13f42878007022a 0x11843ac403f807e 0xf44a4801d007e) (w 0x1c2a00ec0070032 0x131c2da821d08be 0xfe00387f90b4e 0xfc27e81870a1d)) (q (w 0x44021403f800e 0x16dc234803f0076 0x1c4a4803d003a 0x8400340118032) (w 0x12c34784e0803b 0xd406281530ab2 0x54c0e04021800e 0x1c01085451156))) (q (q (w 0x8600c8011003a 0x1ac234804f1095 0x13f428781150382 0x44003800b0042) (w 0x118c3ac40218032 0x76008801d0042 0x244c04a81870d91 0x32c001846908c6)) (q (w 0x64008801d000a 0x20040884011800e 0x54408d81b904be 0x814106820b041e) (w 0x140200cc00b053e 0x252400ec011005e 0x11840d585168043 0x142c00c802d0a26)))) (q (q (q (w 0x8243bf85128077 0xec073820f08c2 0x2c4a48021005e 0x144a010c011000e) (w 0xbc07b8465005a 0x760088021003a 0x1341a383df01d9 0xfdc051835f0442)) (q (w 0x3c23180110452 0xb600e80210016 0xd406a87e709a9 0x8a409e800701f6) (w 0xbd421a403b8016 0x1b2401d851301ce 0x3c23181cf005a 0x84232801d0196))) (q (q (w 0x4600580110032 0x1c3fc806d0289 0x6600881b7051a 0x6418b80d50289) (w 0x12400889370022 0x93410140118022 0x7600581ba8033 0x2c14f82730425)) (q (w 0xb614f80168043 0x6c008403b8016 0x15641eb84e0807b 0xfda01fc5530096) (w 0x271c2094043807a 0x104a023c3b1000e 0x13e1e683af00da 0x11c25e875f09f9))))))) (q (q (q (q (q (q (w 0x11e003891f030a 0x4414480fb0086 0x14e230803d0016 0x26c2be806f06f1) (w 0x1b418b80c1088e 0x140426285410b1a 0x2c008828901f6 0x2c016801080b3)) (q (w 0x702016c03d0b9a 0xa2407d80070422 0xf41d8805b8016 0x3ec029802d1226) (w 0x19e00580110512 0x9340a981330c59 0x1ac14480fb00aa 0x3ec0298067009e))) (q (q (w 0x13e00580110512 0x13c1c782ed0b99 0x13e0058053005a 0xbec30e806300ad) (w 0xa401882990472 0x250c24b80c10572 0x1c1cc800b128a 0xf5401e80470762)) (q (w 0x13c23485b7005a 0x2c008828901f6 0x194146402d80b2 0x244c02785b7005a) (w 0x4414480fb00a6 0x6c425402d8016 0xb6008802d0063 0x3544a480370289)))) (q (q (q (w 0x1b2201bc02d0086 0x32c003803702c6 0x252423189130006 0x4414480fb005a) (w 0x1b2201bc0430016 0x12f428c889b08d6 0x118c0e78043006e 0xb406589490006)) (q (w 0x4414480fb000e 0x1fe407c40118016 0x660058018805b 0x17a01bc1910bf1) (w 0x1fe4490403d8136 0x1cb2011c0070046 0x1dc00580070082 0x7c2021c16b0083))) (q (q (w 0x5407c40478042 0x22e40058001000e 0x11c1fb404f9096 0x1563fd800680a7) (w 0x1141c682330349 0xa40158943055e 0x1c108894500aa 0x4008832d0016)) (q (w 0x74023804f0016 0x614021402980a6 0x8444a2891f0087 0xa42db83b1000e) (w 0x212c00e804700a6 0x54003401d808e 0x5447085b6802b 0x2c40680070af2))))) (q (q (q (q (w 0x15fc2c3803b0a82 0x8e03b8022802b 0x62409c806b0059 0x9a014c00b000e) (w 0x13e003803b91f2 0xe4023801d002a 0x74005880d0052 0x56023891f008e)) (q (w 0x17d42db8041092d 0x2c28980010aa6 0xec402783f68053 0x11c00e80150052) (w 0x54017884a802b 0x1dc0164015808e 0x118400a401d8b6e 0xf1c05a84aa8053))) (q (q (w 0x940ae81110332 0x62403584270606 0x2c14f81d3000e 0x1dc3fc808a804b) (w 0x11c00380250b6e 0x11c1d88029002a 0x5e005829f002e 0x23540b6803d0185)) (q (w 0x3e40038211006a 0x11c1fb83b1004e 0xab2012c029002e 0x1ac0ee847b0466) (w 0x2c00881d900b6 0x8441d88945004e 0x5402383f7000e 0x560128029002e)))) (q (q (q (w 0x3040a180bd0ba9 0x9c1d8807703b2 0x542db83f71172 0x11c4258029008e) (w 0x56023884b005e 0x1dc471401788c6 0x642db80070a82 0x5c01140258036)) (q (w 0x119400d8025007e 0x5400380190b6e 0x961fb802383e2 0x1c232803b0001) (w 0x1c00e80298016 0x9400b80150046 0x12c426800c803b 0x8c003801d0a92))) (q (q (w 0x23e425b400d802a 0x8c0148024803b 0x25da014c015002e 0xed2016c00b003e) (w 0xb4062802b003a 0x8c012800d000e 0x16dc03b8015002e 0xec400a84650052)) (q (w 0x1194170400d8046 0x5400d84630032 0x2c406850f022a 0x212c003800d09fa) (w 0x2c111400d801a 0x36006802f1096 0x36c01084471371 0x200c4b64015801a)))))) (q (q (q (q (q (w 0x15fc065800712fe 0x29c1bc401787c2 0x661fb800b00de 0x3400a800f002e) (w 0x118411540178016 0x5e0068017003b 0x6400680510195 0x3c2bf8015002e)) (q (w 0x22e200ac00d0016 0x3400a80dd0042 0x1c24d816a802f 0x29c05683788033) (w 0x86006800b001e 0x1fbc0c280191172 0x3400b801501ba 0x66006801d000e))) (q (q (w 0x1fbc00c86630e65 0x1c00a80dd002e 0x5600680cb0006 0x1c0fd813d0011) (w 0x664005880d014e 0x1c28781150386 0x2372004c00b101a 0x24039801780ae)) (q (w 0x18449388c10066 0x143c28080cb07aa 0x3c0038003101a 0x25fc230800b001a) (w 0x54285800d0042 0x1a004c0151096 0x17403c800b002e 0x844bf862b0382)))) (q (q (q (w 0x143c08a850107aa 0x1c001800b101a 0x32c0048421057a 0x544258015001a) (w 0x2c0a882288013 0x542318008802b 0x5e005800d001e 0x12a43f988c10339)) (q (w 0x93c14e82ab06aa 0x9b40f780d104b2 0x294167804d0462 0x324003835f014e) (w 0x4400a80090196 0x66005800d001e 0x4541e081b501e1 0x161c2c1858b1376))) (q (q (w 0x44041800b000e 0x6400f8944803b 0x2c00780150012 0xea448f4021801a) (w 0x3e4065823b004e 0x5c00c80070042 0x54001800908ca 0x86006800b001e)) (q (w 0x364010876f1285 0xf5400c801f003a 0x11941b980030156 0x3400780150012) (w 0xb8200cc0170016 0x203428781150062 0x2423280170032 0x1400780150006))))) (q (q (q (q (w 0x160058007001a 0x4340034009862e 0x47c1268001036e 0x522000c0110016) (w 0x16dc003801b00ee 0x623088b70002 0x1bb40ff827b06e1 0x3600580b3049a)) (q (w 0x45400680df0b6d 0xe3c07180370332 0x522006c001000e 0x4412686e5008a) (w 0x2c1c780b3000e 0x247408a80428023 0x442db8007006e 0x2c00680a70142))) (q (q (w 0x1400484610002 0x264400d86468003 0x1c2a885530ab2 0x42a5854108c2) (w 0x142e64001800a 0x1449b80010013 0x76c47c891c8003 0x1ac0488148801b)) (q (w 0x46005800702ce 0x122400ac08703b5 0x22dc0cc80110b6e 0xa34000800501c6) (w 0x4600285cd000a 0x1dc0718015037d 0x2c17685b7051a 0x40088005071e)))) (q (q (q (w 0x1402481270012 0x400281c68003 0x32000c005126e 0x4003846308ca) (w 0x260028317051a 0x2e2006c4630001 0xc5c14182090026 0xb3c0038015123a)) (q (w 0x324001835f014e 0x2c004800f08ca 0x340aa80050002 0x70a000c0010016) (w 0x38c01b8199022a 0xc03b8005000e 0x24dc00080090196 0x28049000a))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h61 h67 h69 h79 h95 h96 h126 h128 h136
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2563737 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1495 u95 95) u125 125),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4161 u126 126)⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u98 Z1943 98),Z3639,(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2205,(R (R Z3966 u79 79) u96 96),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1187,(R u128 Z2475 128),(R Z4072 u96 96),Z1187⟩⟩,⟨⟨(R u69 Z244 69),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2965,(R u69 Z244 69)⟩,⟨Z630,Z2016,Z3901,Z630⟩,⟨(R (R Z966 u67 67) u81 81),Z2253,Z4018,(R (R Z966 u67 67) u81 81)⟩,⟨Z1268,(R u98 (R u82 Z2587 82) 98),(R Z4101 u126 126),Z1268⟩⟩,⟨⟨Z362,Z1780,(R Z3121 u123 123),Z362⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z2056,Z3923,(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨(R u69 Z1052 69),Z2309,(R Z4035 u96 96),(R u69 Z1052 69)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z2652,Z4121,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z423 1),Z1852,(R u128 (R u127 Z3295 127) 128),(R u1 Z423 1)⟩,⟨Z789,(R u98 Z2145 98),Z3944,Z789⟩,⟨(R u82 Z1120 82),Z2362,Z4054,(R u82 Z1120 82)⟩,⟨Z1423,(R (R Z2747 u119 119) u125 125),Z4139,Z1423⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1500,(R u128 Z2900 128),Z4165⟩,⟨Z596,Z1958,Z3756,Z596⟩,⟨(R u82 Z909 82),(R (R Z2221 u111 111) u123 123),(R Z3971 u79 79),(R u82 Z909 82)⟩,⟨Z1202,Z2488,(R Z4076 u96 96),Z1202⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1669 1) 34),Z3001,Z300⟩,⟨(R u69 Z664 69),Z2031,Z3906,(R u69 Z664 69)⟩,⟨(R u82 Z998 82),Z2257,Z4023,(R u82 Z998 82)⟩,⟨(R u18 Z1290 18),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4107,(R u18 Z1290 18)⟩⟩,⟨⟨Z386,(R (R Z1796 u67 67) u97 97),(R u63 (R u61 Z3128 61) 63),Z386⟩,⟨Z777,Z2062,Z3929,Z777⟩,⟨(R u69 Z1059 69),(R Z2327 u125 125),Z4040,(R u69 Z1059 69)⟩,⟨Z1375,Z2681,Z4126,Z1375⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1886,Z3317,(R (R Z510 u66 66) u73 73)⟩,⟨Z794,(R u98 Z2154 98),Z3949,Z794⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2376 u126 126),Z4058,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1430,Z2753,Z4146,Z1430⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1516,Z2912,(R u69 (R u65 Z226 65) 69)⟩,⟨Z613,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3813,Z613⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2228,(R Z3976 u79 79),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1215,(R (R Z2538 u81 81) u97 97),Z4081,Z1215⟩⟩,⟨⟨Z317,(R u98 Z1737 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z317⟩,⟨Z713,Z2042,Z3913,Z713⟩,⟨(R u82 Z1008 82),Z2265,Z4027,(R u82 Z1008 82)⟩,⟨(R u82 Z1325 82),Z2630,Z4111,(R u82 Z1325 82)⟩⟩,⟨⟨Z401,(R u98 Z1827 98),(R u63 (R u61 Z3138 61) 63),Z401⟩,⟨Z781,Z2091,Z3934,Z781⟩,⟨(R u69 Z1069 69),Z2333,Z4045,(R u69 Z1069 69)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2697,Z4130,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z522,(R u69 Z1894 69),Z3327,Z522⟩,⟨Z803,(R u98 Z2163 98),Z3956,Z803⟩,⟨Z1167,(R Z2381 u126 126),Z4062,Z1167⟩,⟨Z1447,Z2782,(R Z4152 u126 126),Z1447⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1552 u96 96) u126 126),(R (R Z2959 u123 123) u125 125),(R u69 (R u65 Z233 65) 69)⟩,⟨Z617,(R (R Z2009 u111 111) u119 119),Z3895,Z617⟩,⟨Z950,Z2240,(R (R Z3980 u79 79) u126 126),Z950⟩,⟨Z1235,(R u34 (R u18 Z2560 18) 34),Z4093,Z1235⟩⟩,⟨⟨(R u69 Z330 69),Z1746,(R u128 Z3109 128),(R u69 Z330 69)⟩,⟨Z721,Z2047,(R Z3917 u126 126),Z721⟩,⟨(R u82 Z1012 82),Z2275,Z4031,(R u82 Z1012 82)⟩,⟨(R u82 Z1332 82),(R Z2643 u119 119),Z4115,(R u82 Z1332 82)⟩⟩,⟨⟨Z405,(R u98 Z1837 98),(R u61 Z3184 61),Z405⟩,⟨Z785,(R (R Z2112 u73 73) u97 97),Z3938,Z785⟩,⟨(R u82 Z1109 82),Z2345,(R Z4049 u126 126),(R u82 Z1109 82)⟩,⟨Z1401,(R u61 Z2709 61),Z4135,Z1401⟩⟩,⟨⟨Z532,(R u98 Z1932 98),Z3613,Z532⟩,⟨Z821,(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z3960 u126 126),Z821⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z4067 u96 96),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1478,(R Z2805 u126 126),(R Z4157 u126 126),Z1478⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z1496 u95 95) u125 125),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4162⟩,⟨Z565,(R u98 Z1948 98),Z3661,Z565⟩,⟨(R u18 (R Z900 u2 2) 18),Z2211,(R Z3967 u79 79),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,(R u128 Z2477 128),(R Z4073 u96 96),Z1190⟩⟩,⟨⟨(R u69 Z275 69),(R u34 (R u1 Z1663 1) 34),Z2966,(R u69 Z275 69)⟩,⟨(R u69 Z652 69),Z2019,Z3902,(R u69 Z652 69)⟩,⟨(R (R Z967 u67 67) u81 81),Z2254,(R Z4019 u96 96),(R (R Z967 u67 67) u81 81)⟩,⟨Z1274,Z2594,Z4103,Z1274⟩⟩,⟨⟨Z380,Z1789,(R u63 (R u61 Z3125 61) 63),Z380⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z2058,Z3924,(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨Z1053,(R (R Z2323 u111 111) u125 125),Z4036,Z1053⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2670,Z4122,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z424 1),Z1866,(R u128 (R u127 Z3296 127) 128),(R u1 Z424 1)⟩,⟨Z791,(R u98 Z2148 98),Z3945,Z791⟩,⟨(R u82 Z1121 82),Z2364,Z4055,(R u82 Z1121 82)⟩,⟨Z1424,(R (R Z2748 u119 119) u125 125),(R Z4140 u126 126),Z1424⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1503,(R u128 Z2903 128),(R Z4166 u126 126)⟩,⟨Z606,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3765,Z606⟩,⟨(R u82 Z910 82),(R (R Z2222 u111 111) u123 123),(R Z3972 u79 79),(R u82 Z910 82)⟩,⟨Z1211,Z2513,(R Z4077 u96 96),Z1211⟩⟩,⟨⟨Z308,(R u34 (R Z1729 u2 2) 34),(R Z3016 u126 126),Z308⟩,⟨Z671,Z2039,Z3908,Z671⟩,⟨(R u82 Z999 82),Z2258,Z4024,(R u82 Z999 82)⟩,⟨(R u82 Z1316 82),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4108,(R u82 Z1316 82)⟩⟩,⟨⟨Z392,Z1799,(R u63 (R u61 Z3135 61) 63),Z392⟩,⟨Z778,Z2063,Z3930,Z778⟩,⟨(R u69 Z1063 69),(R (R Z2328 u111 111) u125 125),Z4041,(R u69 Z1063 69)⟩,⟨Z1381,Z2682,Z4127,Z1381⟩⟩,⟨⟨Z512,(R u69 Z1887 69),Z3318,Z512⟩,⟨Z795,(R u98 Z2157 98),Z3951,Z795⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2378 u126 126),Z4059,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1436,Z2755,Z4148,Z1436⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1532,Z2946,(R u69 (R u65 Z227 65) 69)⟩,⟨Z614,Z1991,Z3823,Z614⟩,⟨Z917,Z2229,(R Z3977 u79 79),Z917⟩,⟨Z1218,(R (R Z2539 u81 81) u97 97),Z4083,Z1218⟩⟩,⟨⟨Z319,(R u98 Z1739 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z319⟩,⟨Z716,Z2043,Z3914,Z716⟩,⟨(R u82 Z1009 82),Z2267,Z4028,(R u82 Z1009 82)⟩,⟨(R u82 Z1328 82),Z2636,Z4112,(R u82 Z1328 82)⟩⟩,⟨⟨Z402,(R u98 Z1828 98),(R u63 (R u61 Z3139 61) 63),Z402⟩,⟨Z782,Z2093,Z3935,Z782⟩,⟨(R u18 Z1083 18),Z2339,Z4046,(R u18 Z1083 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2699,Z4131,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z528,(R u69 Z1898 69),Z3469,Z528⟩,⟨Z814,Z2170,Z3957,Z814⟩,⟨(R (R Z1177 u95 95) u119 119),Z2435,Z4063,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u61 Z1456 61),Z2783,Z4153,(R u61 Z1456 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2960 u123 123) u125 125),(R u69 (R u65 Z237 65) 69)⟩,⟨Z618,(R (R Z2010 u111 111) u119 119),Z3896,Z618⟩,⟨Z952,Z2242,Z3985,Z952⟩,⟨Z1260,(R u98 (R u82 Z2577 82) 98),Z4095,Z1260⟩⟩,⟨⟨Z336,Z1763,(R u128 Z3110 128),Z336⟩,⟨Z722,Z2052,Z3918,Z722⟩,⟨Z1021,Z2276,Z4032,Z1021⟩,⟨Z1341,(R (R Z2645 u119 119) u123 123),Z4117,Z1341⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1839 98),(R u61 Z3185 61),(R u1 Z417 1)⟩,⟨Z786,(R (R Z2114 u73 73) u97 97),(R Z3939 u126 126),Z786⟩,⟨(R u82 Z1113 82),Z2356,(R Z4050 u96 96),(R u82 Z1113 82)⟩,⟨Z1404,Z2732,Z4136,Z1404⟩⟩,⟨⟨Z548,(R u98 Z1936 98),Z3632,Z548⟩,⟨(R (R Z826 u79 79) u96 96),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3963 u79 79),(R (R Z826 u79 79) u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4068 u96 96),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1479,Z2859,Z4158,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z1497 u95 95) u125 125),(R u128 Z2896 128),Z4163⟩,⟨Z594,(R u98 Z1950 98),Z3665,Z594⟩,⟨(R u82 Z906 82),(R (R Z2217 u111 111) u123 123),(R Z3969 u79 79),(R u82 Z906 82)⟩,⟨Z1191,(R u128 Z2478 128),(R Z4074 u96 96),Z1191⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1666 1) 34),Z2994,Z287⟩,⟨(R u69 Z653 69),Z2020,(R Z3903 u96 96),(R u69 Z653 69)⟩,⟨(R u18 Z985 18),Z2255,Z4020,(R u18 Z985 18)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4104,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z383,(R (R Z1794 u67 67) u97 97),(R u63 (R u61 Z3126 61) 63),Z383⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z2060,(R Z3925 u96 96),(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨(R u69 Z1057 69),(R (R Z2325 u111 111) u125 125),Z4038,(R u69 Z1057 69)⟩,⟨Z1369,Z2679,(R Z4123 u126 126),Z1369⟩⟩,⟨⟨Z498,(R Z1877 u5 5),(R u128 (R u127 Z3298 127) 128),Z498⟩,⟨Z792,(R u98 Z2151 98),(R Z3946 u96 96),Z792⟩,⟨Z1129,Z2368,Z4056,Z1129⟩,⟨Z1428,(R (R Z2750 u119 119) u125 125),Z4142,Z1428⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1504,(R u128 Z2905 128),(R Z4167 u126 126)⟩,⟨Z607,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3774,Z607⟩,⟨(R u82 Z912 82),Z2223,(R Z3974 u79 79),(R u82 Z912 82)⟩,⟨Z1212,Z2525,(R (R Z4078 u96 96) u126 126),Z1212⟩⟩,⟨⟨Z309,(R u98 Z1735 98),(R Z3017 u126 126),Z309⟩,⟨Z703,Z2040,Z3909,Z703⟩,⟨(R u82 Z1000 82),Z2259,Z4025,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z2623,Z4109,(R u82 Z1319 82)⟩⟩,⟨⟨Z398,(R u34 Z1813 34),(R u63 (R u61 Z3136 61) 63),Z398⟩,⟨Z779,Z2064,Z3931,Z779⟩,⟨Z1064,Z2329,Z4043,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),Z2693,Z4128,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z518,Z1892,Z3321,Z518⟩,⟨Z796,(R u98 Z2160 98),Z3952,Z796⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2379 u126 126),Z4060,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1440,Z2767,Z4150,Z1440⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1534,Z2947,(R u69 (R u65 Z231 65) 69)⟩,⟨Z615,(R (R Z2005 u111 111) u119 119),Z3854,Z615⟩,⟨Z935,Z2230,(R Z3978 u79 79),Z935⟩,⟨Z1227,(R u34 (R u18 Z2551 18) 34),Z4085,Z1227⟩⟩,⟨⟨Z320,(R u98 Z1740 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z320⟩,⟨Z719,Z2044,Z3915,Z719⟩,⟨(R u82 Z1010 82),Z2269,Z4029,(R u82 Z1010 82)⟩,⟨(R u82 Z1329 82),(R (R Z2641 u119 119) u123 123),(R Z4113 u126 126),(R u82 Z1329 82)⟩⟩,⟨⟨Z403,(R u98 Z1829 98),(R u63 (R u61 Z3140 61) 63),Z403⟩,⟨Z783,Z2096,Z3936,Z783⟩,⟨(R u82 Z1103 82),Z2341,Z4047,(R u82 Z1103 82)⟩,⟨Z1394,Z2700,(R Z4132 u126 126),Z1394⟩⟩,⟨⟨Z530,(R u34 Z1906 34),Z3488,Z530⟩,⟨Z816,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3958,Z816⟩,⟨(R Z1178 u119 119),Z2446,(R Z4064 u126 126),(R Z1178 u119 119)⟩,⟨(R u61 Z1457 61),(R Z2801 u126 126),Z4154,(R u61 Z1457 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2961 u123 123) u125 125),(R u69 (R u65 Z238 65) 69)⟩,⟨Z621,Z2011,(R Z3897 u79 79),Z621⟩,⟨Z961,Z2250,(R Z4015 u126 126),Z961⟩,⟨Z1262,(R u98 (R u82 Z2583 82) 98),Z4097,Z1262⟩⟩,⟨⟨(R u69 Z342 69),Z1777,(R u128 Z3114 128),(R u69 Z342 69)⟩,⟨Z723,Z2053,(R Z3919 u79 79),Z723⟩,⟨Z1023,(R u61 Z2286 61),(R Z4033 u126 126),Z1023⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2646 u119 119) u123 123),Z4119,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1840 98),(R u61 Z3186 61),(R u1 Z420 1)⟩,⟨Z787,(R (R Z2115 u73 73) u97 97),(R Z3940 u79 79),Z787⟩,⟨(R u82 Z1115 82),Z2357,Z4051,(R u82 Z1115 82)⟩,⟨Z1407,Z2736,Z4137,Z1407⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u98 Z1937 98),Z3635,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),Z2198,(R Z3964 u79 79),(R (R Z827 u79 79) u96 96)⟩,⟨Z1182,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z4069 u96 96),Z1182⟩,⟨Z1481,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4159,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z1499 u95 95) u125 125),(R u128 Z2899 128),(R Z4164 u126 126)⟩,⟨Z595,Z1955,Z3703,Z595⟩,⟨(R u82 Z907 82),(R (R Z2219 u111 111) u123 123),(R Z3970 u79 79),(R u82 Z907 82)⟩,⟨Z1192,(R Z2483 u111 111),(R Z4075 u96 96),Z1192⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1668 1) 34),Z2995,Z288⟩,⟨Z654,Z2021,Z3904,Z654⟩,⟨(R u82 Z997 82),Z2256,Z4022,(R u82 Z997 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4105,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z385,(R (R Z1795 u67 67) u97 97),(R u63 (R u61 Z3127 61) 63),Z385⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z2061,Z3928,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1058,(R (R Z2326 u111 111) u125 125),Z4039,Z1058⟩,⟨Z1370,Z2680,Z4124,Z1370⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1881,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R (R Z509 u66 66) u73 73)⟩,⟨Z793,(R u98 Z2152 98),Z3947,Z793⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2370,Z4057,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨Z1429,(R (R Z2752 u119 119) u125 125),Z4144,Z1429⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1510,(R Z2908 u119 119),(R u69 (R u65 Z225 65) 69)⟩,⟨Z612,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3799,Z612⟩,⟨(R u82 Z914 82),Z2224,(R Z3975 u79 79),(R u82 Z914 82)⟩,⟨Z1214,(R (R Z2537 u81 81) u97 97),Z4079,Z1214⟩⟩,⟨⟨Z310,(R u98 Z1736 98),Z3071,Z310⟩,⟨Z707,Z2041,Z3912,Z707⟩,⟨(R u82 Z1007 82),Z2262,Z4026,(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),Z2624,Z4110,(R u82 Z1323 82)⟩⟩,⟨⟨Z400,(R u98 Z1826 98),(R u63 (R u61 Z3137 61) 63),Z400⟩,⟨Z780,Z2089,Z3933,Z780⟩,⟨(R u69 Z1065 69),Z2332,Z4044,(R u69 Z1065 69)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2696,Z4129,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z519,(R u69 Z1893 69),Z3325,Z519⟩,⟨Z797,(R u98 Z2161 98),Z3954,Z797⟩,⟨Z1161,(R Z2380 u126 126),Z4061,Z1161⟩,⟨(R Z1442 u96 96),Z2778,(R Z4151 u126 126),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1548 u96 96) u126 126),Z2958,(R u69 (R u65 Z232 65) 69)⟩,⟨Z616,(R (R Z2008 u111 111) u119 119),Z3866,Z616⟩,⟨Z948,Z2233,(R Z3979 u79 79),Z948⟩,⟨(R Z1234 u96 96),(R u34 (R u18 Z2557 18) 34),Z4091,(R Z1234 u96 96)⟩⟩,⟨⟨(R u69 Z329 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z3108 128),(R u69 Z329 69)⟩,⟨Z720,Z2046,Z3916,Z720⟩,⟨(R u82 Z1011 82),Z2271,Z4030,(R u82 Z1011 82)⟩,⟨(R u82 Z1331 82),(R (R Z2642 u119 119) u123 123),Z4114,(R u82 Z1331 82)⟩⟩,⟨⟨Z404,(R u98 Z1836 98),(R u61 Z3183 61),Z404⟩,⟨Z784,Z2102,Z3937,Z784⟩,⟨(R u82 Z1107 82),Z2343,Z4048,(R u82 Z1107 82)⟩,⟨Z1400,(R u61 Z2708 61),Z4134,Z1400⟩⟩,⟨⟨Z531,(R u34 Z1922 34),Z3560,Z531⟩,⟨Z818,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3959,Z818⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4065 u96 96),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u61 Z1467 61),(R Z2804 u126 126),Z4156,(R u61 Z1467 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2964 u123 123) u125 125),(R u69 (R u65 Z239 65) 69)⟩,⟨Z622,Z2014,Z3900,Z622⟩,⟨(R (R Z964 u67 67) u81 81),Z2252,Z4017,(R (R Z964 u67 67) u81 81)⟩,⟨Z1265,(R u98 (R u82 Z2586 82) 98),Z4099,Z1265⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1778,(R u128 Z3115 128),(R (R Z351 u67 67) u79 79)⟩,⟨Z735,Z2055,Z3922,Z735⟩,⟨Z1051,Z2307,Z4034,Z1051⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2647,Z4120,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1841 98),(R u61 Z3187 61),(R u1 Z421 1)⟩,⟨Z788,(R u34 Z2128 34),Z3943,Z788⟩,⟨(R u82 Z1119 82),Z2359,Z4053,(R u82 Z1119 82)⟩,⟨Z1413,Z2745,Z4138,Z1413⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u98 Z1942 98),Z3637,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2200,(R Z3965 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1184,(R u128 Z2473 128),(R Z4070 u96 96),Z1184⟩,⟨Z1490,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4160,Z1490⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
