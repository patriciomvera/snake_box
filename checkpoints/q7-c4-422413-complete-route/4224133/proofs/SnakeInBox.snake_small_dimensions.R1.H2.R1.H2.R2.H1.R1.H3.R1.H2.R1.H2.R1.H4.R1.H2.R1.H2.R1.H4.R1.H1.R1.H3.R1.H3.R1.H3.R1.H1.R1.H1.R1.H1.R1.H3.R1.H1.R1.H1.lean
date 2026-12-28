import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2014634 : Store4 := (node (node (node (node (node (lf 90119) (lf 30239724199943) (lf 12470512453668838203410) (lf 1056881)) (node (lf 17043571204103) (lf 16174686383) (lf 51133398212635) (lf 3342663)) (node (lf 954862087519273109) (lf 102816283967642) (lf 56631493189671) (lf 3539327)) (node (lf 120407060603019) (lf 50033081278475) (lf 134156727894194) (lf 113261912113206))) (node (node (lf 11208302727) (lf 11879653543) (lf 6241853525) (lf 3244301)) (node (lf 113811198713999) (lf 133602945179827) (lf 120410617757850) (lf 3440987)) (node (lf 118208171548823) (lf 178126521466952) (lf 66527500755017) (lf 85772107743256)) (node (lf 33537051025429) (lf 7315496973) (lf 139104664576181) (lf 136351925076026))) (node (node (lf 92919001391241) (lf 1417261) (lf 12617996333166656798742) (lf 3490079)) (node (lf 7674566190327676371080) (lf 2007221) (lf 139103053766813) (lf 3424615)) (node (lf 48929945346057) (lf 127008023109831) (lf 1639371844329504812) (lf 100066027552796)) (node (lf 10551960965571011592206) (lf 114912858300559) (lf 136905574121688) (lf 138552827412566))) (node (node (lf 10403045515) (lf 11142112670088899674126) (lf 5973385241) (lf 3424567)) (node (lf 12013723795) (lf 2039989) (lf 6376054815) (lf 3375481)) (node (lf 50029725442067) (lf 5973286921) (lf 62129454063665) (lf 119857371365406)) (node (lf 88521357598865) (lf 7583965201) (lf 139104597410012) (lf 133057014022256)))) (node (node (node (lf 1204363) (lf 100617059377319) (lf 133605361377491) (lf 3227907)) (node (lf 43433863553039) (lf 16174686377) (lf 104576584825608357357961242) (lf 3359055)) (node (lf 47830433718291) (lf 68723570860061) (lf 1612345298024710182) (lf 95667175669776)) (node (lf 102815008776331) (lf 113813212455051) (lf 2007157) (lf 1490998))) (node (node (lf 13355835527) (lf 1908905) (lf 14564368595) (lf 3277077)) (node (lf 113810124955783) (lf 133602945163411) (lf 8389369947) (lf 3318163)) (node (lf 118208171532435) (lf 14228750536) (lf 62129453998121) (lf 102264782405656)) (node (lf 88521223397517) (lf 13758980237) (lf 1117027414004367540) (lf 126457662455886))) (node (node (lf 900812294652559497) (lf 7315234829) (lf 119311441649815) (lf 3326245)) (node (lf 7674638256168252833928) (lf 1396149973036613654) (lf 995415378645057692) (lf 3244397)) (node (lf 1261056275853246472) (lf 963883583378350214) (lf 139104127393965) (lf 119857237147676)) (node (lf 86441664369572064459407374) (lf 13893197967) (lf 8255332443) (lf 133055537627226))) (node (node (lf 13624369291) (lf 11879702699) (lf 136903762043093) (lf 3391803)) (node (lf 14161436819) (lf 1116992775226982552) (lf 1585318752055656528) (lf 3539321)) (node (lf 50029859659795) (lf 14564270279) (lf 13577380161131920359472) (lf 136350046027806)) (node (lf 10805813401) (lf 132505178546321) (lf 139104597410012) (lf 138554706460786)))) (node (node (node (lf 2617319431) (lf 127005875298439) (lf 981902380739747986) (lf 3326211)) (node (lf 43433863667727) (lf 32439284441139) (lf 121510733439131) (lf 3277139)) (node (lf 30238247673863) (lf 4228341807) (lf 15504007335) (lf 117657408552976)) (node (lf 120409073868939) (lf 113263389532298) (lf 68727597867093) (lf 138550679928886))) (node (node (lf 7305658333200028598407) (lf 32438747488267) (lf 14832836821) (lf 3490073)) (node (lf 7600842271574581174406) (lf 1089973376486105234) (lf 8389369933) (lf 3473761)) (node (lf 118209782210711) (lf 47834057990151) (lf 136904835670185) (lf 126454038577176)) (node (lf 720662262378037388) (lf 14832738445) (lf 66528306077785) (lf 136353267253326))) (node (node (lf 1812062219) (lf 11879686285) (lf 118761685926038) (lf 3440943)) (node (lf 5570224147) (lf 12282290327) (lf 778331) (lf 3457393)) (node (lf 14563942553) (lf 1646665) (lf 1974479) (lf 133051376877596)) (node (lf 720663361889681550) (lf 5436465229) (lf 68727732084845) (lf 131956831289446))) (node (node (lf 86321394720907) (lf 11745419407) (lf 136903761928345) (lf 3178821)) (node (lf 29139004497941) (lf 94905178124558541550600218) (lf 1585337443753328720) (lf 3391869)) (node (lf 85232590957988797898440714) (lf 15638077641) (lf 67627817787443) (lf 113261375242286)) (node (lf 160532187676712) (lf 1080978823225868432) (lf 1007679) (lf 160532187676712)))) (node (node (node (lf 4764852231) (lf 1035927981128999046) (lf 5973385299) (lf 3514795)) (node (lf 87420906365063) (lf 63225878470707) (lf 990912328639266970) (lf 3490135)) (node (lf 47832447049751) (lf 4228243487) (lf 1908841) (lf 131951059927056)) (node (lf 8043618172539944263818) (lf 7315497035) (lf 13724936101522781667380) (lf 126456320278586))) (node (node (lf 40133852274697) (lf 102816082649227) (lf 14832803989) (lf 3359007)) (node (lf 10035389090457605750796) (lf 1482931) (lf 139103053766869) (lf 3162467)) (node (lf 7896026202252887867526) (lf 118211393167559) (lf 1117024664621220008) (lf 136349643374616)) (node (lf 990878240020267148) (lf 12322848423588720623686) (lf 1693423836756508760) (lf 1753174))) (node (node (lf 9597722763) (lf 1433647) (lf 8120901719) (lf 3309875)) (node (lf 10403094675) (lf 1499289) (lf 6376087639) (lf 3424627)) (node (lf 17044376608787) (lf 4899528713) (lf 1695919) (lf 100066161770526)) (node (lf 87421510402190) (lf 7583965261) (lf 114852675792889672658419804) (lf 1966192))) (node (node (lf 918820095555379338) (lf 62125695639569) (lf 1117012018828214424) (lf 3293509)) (node (lf 99516339658901) (lf 102816283967642) (lf 1884387) (lf 3408255)) (node (lf 120407194837147) (lf 15638012041) (lf 134706483716275) (lf 131953073193006)) (node (lf 12081004712) (lf 63228026216531) (lf 8658067569) (lf 12081004712))))) (node (node (node (node (lf 141838208024582) (lf 56628540203047) (lf 120410953392339) (lf 3162371)) (node (lf 43431850270727) (lf 11879686289) (lf 67626206978075) (lf 3424585)) (node (lf 1237015) (lf 33539064504349) (lf 1612345848116297798) (lf 83572547584016)) (node (lf 120409073885339) (lf 1486230763086635018) (lf 134156727763122) (lf 117659958689846))) (node (node (lf 13355786375) (lf 1384615) (lf 7852499029) (lf 3457297)) (node (lf 96217938911371) (lf 133603213615283) (lf 1810525) (lf 3473755)) (node (lf 118207768879239) (lf 1679561) (lf 66527500754985) (lf 86871619387416)) (node (lf 10478164998020038606868) (lf 14027432139) (lf 139104933028053) (lf 138550948364346))) (node (node (lf 110511187435657) (lf 7315234859) (lf 12617996332616565440534) (lf 3522847)) (node (lf 7674638247921714299016) (lf 1499191) (lf 139103053717661) (lf 3457383)) (node (lf 10330573011789929414664) (lf 118211393151111) (lf 1639378441399271468) (lf 102265050841116)) (node (lf 10551960982613777399830) (lf 14027448519) (lf 8389615731) (lf 126458467762266))) (node (node (lf 11476787339) (lf 11142112670088899641358) (lf 8120901705) (lf 3473719)) (node (lf 14161207443) (lf 1384601) (lf 6375989279) (lf 3424633)) (node (lf 50029725442059) (lf 7047028745) (lf 13577380161132188991568) (lf 126454441230366)) (node (lf 10805829785) (lf 132505178595533) (lf 16980541676) (lf 136355548954736)))) (node (node (node (lf 9799024774) (lf 96218610196615) (lf 120410953375891) (lf 3260675)) (node (lf 43432789794827) (lf 16174686353) (lf 104576584825608357357895706) (lf 3490127)) (node (lf 17044108140551) (lf 68723570810909) (lf 15638257891) (lf 100065222246416)) (node (lf 120407194820747) (lf 120410282221707) (lf 68727597867123) (lf 131953610063926))) (node (node (lf 11208417415) (lf 15637749897) (lf 14832804051) (lf 3293461)) (node (lf 113811198828687) (lf 133603213598867) (lf 6241869853) (lf 3375457)) (node (lf 118209782145171) (lf 1630279) (lf 13282196222757367775272) (lf 113259898847256)) (node (lf 121506840682651) (lf 14832771277) (lf 1135041812513849524) (lf 1687630))) (node (node (lf 1138699) (lf 11879686315) (lf 118211661586583) (lf 3211559)) (node (lf 1204243) (lf 11437260579116744491030) (lf 1135028616763703452) (lf 3309933)) (node (lf 10268893333) (lf 1035941177416278150) (lf 138554573168844) (lf 126454307012636)) (node (lf 88521357615255) (lf 13893165199) (lf 8255332411) (lf 136354072559706))) (node (node (lf 13624500363) (lf 97318524477583) (lf 119311441764505) (lf 3522875)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1585337443887579224) (lf 3187075)) (node (lf 32437673615371) (lf 15638012103) (lf 16175177905) (lf 138549069316126)) (node (lf 10805813393) (lf 941365585509941392) (lf 1056891) (lf 138555109113976)))) (node (node (node (lf 4764803079) (lf 819750800968704134) (lf 1089988771796639890) (lf 3350935)) (node (lf 87420906365067) (lf 63225610018867) (lf 121510733373595) (lf 3359063)) (node (lf 47832447000599) (lf 4228341791) (lf 127008828350631) (lf 119856431841296)) (node (lf 6862900449933387776138) (lf 119860459298954) (lf 68727597867061) (lf 113262180548666))) (node (node (lf 1122313) (lf 1342097980676988938) (lf 16443449557) (lf 3522841)) (node (lf 7600842271574514024582) (lf 1482805) (lf 6241755165) (lf 3490145)) (node (lf 118209782145159) (lf 12027664488512367419398) (lf 1117024664621465768) (lf 1245208)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 13872528070710125199448) (lf 138552290541646))) (node (node (lf 2885804043) (lf 15906250925) (lf 118761685827734) (lf 3457327)) (node (lf 3422773267) (lf 100617260679318) (lf 778327) (lf 3482023)) (node (lf 14563877001) (lf 5436416071) (lf 1974447) (lf 136349911810076)) (node (lf 87971601793174) (lf 5436465225) (lf 68727732084829) (lf 133056342933606))) (node (node (lf 95117487743115) (lf 792729753094504590) (lf 1117012018962530504) (lf 3195205)) (node (lf 46731190542357) (lf 94905178115550791936065562) (lf 1859683) (lf 3416479)) (node (lf 87421711769747) (lf 14027399305) (lf 64329148424243) (lf 119858445107246)) (node (lf 1417385) (lf 1728595) (lf 778303) (lf 1417385)))) (node (node (node (lf 4765048839) (lf 2751782921) (lf 6241820755) (lf 3547567)) (node (lf 96216999387271) (lf 63225610002451) (lf 120960977617050) (lf 3539287)) (node (lf 87421443301523) (lf 1450145) (lf 66528037642343) (lf 133050571571216)) (node (lf 8043618171440365453450) (lf 6241787981) (lf 139104933028083) (lf 1523770))) (node (node (lf 9740205152083657170950) (lf 102266259734699) (lf 1761367) (lf 3408159)) (node (lf 10035389090457605750792) (lf 12148170901) (lf 121510733455517) (lf 3309923)) (node (lf 7896026205551489900678) (lf 113812943986823) (lf 1941613) (lf 138548666662936)) (node (lf 990879889489035404) (lf 12322848423588720623630) (lf 16712114409) (lf 131955757547606))) (node (node (lf 10403029131) (lf 25841409253391) (lf 5973401625) (lf 3326259)) (node (lf 12013707411) (lf 2039991) (lf 6376087631) (lf 3309941)) (node (lf 17044376608779) (lf 5973352521) (lf 131956832059566) (lf 102265185058846)) (node (lf 88521357631641) (lf 5436448785) (lf 114852675792889672658288700) (lf 1982578))) (node (node (lf 918828892453707914) (lf 11879702701) (lf 1794139) (lf 3342661)) (node (lf 117108525703317) (lf 12550815914) (lf 1982691) (lf 3441023)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 134706483585203) (lf 136351119769646)) (node (lf 1368103) (lf 50033618214931) (lf 1056893) (lf 1368103))))) (node (node (node (node (lf 1138823) (lf 56628003266567) (lf 133605092925651) (lf 3187075)) (node (lf 25840603766799) (lf 16174686381) (lf 67626072694811) (lf 3162443)) (node (lf 17044108140563) (lf 33539064438813) (lf 1612345848116297766) (lf 85771570872336)) (node (lf 102815008776339) (lf 1486237360156401674) (lf 1099011914909499570) (lf 119858981978166))) (node (node (lf 10134610055) (lf 1450153) (lf 6241820693) (lf 3522833)) (node (lf 113810124955787) (lf 102816619585683) (lf 6241869909) (lf 3490139)) (node (lf 118209782161559) (lf 1745097) (lf 66528037642313) (lf 95667712540696)) (node (lf 10478164998020038606860) (lf 14832738507) (lf 139104933028021) (lf 117661569302606))) (node (node (lf 756688309946753158) (lf 7315267629) (lf 119311441748167) (lf 3178789)) (node (lf 7674638256168252850316) (lf 1396149973036711974) (lf 139103053652125) (lf 3211625)) (node (lf 1261056275853262868) (lf 127008023044231) (lf 139104396091565) (lf 113260167282716)) (node (lf 10551960982613777399822) (lf 13893198023) (lf 8389615707) (lf 1785946))) (node (node (lf 13624270987) (lf 11142112669538808283150) (lf 5973286937) (lf 3506487)) (node (lf 12013756563) (lf 2039977) (lf 6241853521) (lf 3449251)) (node (lf 50031738724379) (lf 99135754527527676485877768) (lf 13577380161132188991536) (lf 1294366)) (node (lf 10805829777) (lf 114912858316945) (lf 16980541660) (lf 138554572243056)))) (node (node (node (lf 1105927) (lf 100617059360903) (lf 133605092909203) (lf 3285391)) (node (lf 25840603750407) (lf 8855234388183685070992) (lf 104576584825607806998102042) (lf 3539279)) (node (lf 30238650343447) (lf 68723570745373) (lf 128108608643271) (lf 102264245534736)) (node (lf 120409073901723) (lf 120410416439435) (lf 66528306159701) (lf 133053121708086))) (node (node (lf 13355901063) (lf 1400875) (lf 16443416787) (lf 3375385)) (node (lf 7600842263877932630150) (lf 837769598330101906) (lf 8389369941) (lf 3408225)) (node (lf 100615985488007) (lf 47834058006599) (lf 136904835915977) (lf 117657945423896)) (node (lf 121506572230805) (lf 15906513101) (lf 1135043461982617780) (lf 131955220676686))) (node (node (lf 1812045835) (lf 11611234445) (lf 118761685926086) (lf 3309867)) (node (lf 1812111379) (lf 12282388647) (lf 1135028616763637916) (lf 3285391)) (node (lf 10805780631) (lf 1035945575462789254) (lf 131957301805228) (lf 1277980)) (node (lf 88521357615247) (lf 936862535504150670) (lf 8255135803) (lf 138553095848026))) (node (node (lf 7453250302387237781643) (lf 11879702671) (lf 136903762043081) (lf 3350935)) (node (lf 1220629) (lf 67623924949019) (lf 1585337443887579216) (lf 3219847)) (node (lf 50029859659787) (lf 13490512009) (lf 1085497268139327664) (lf 100067235512366)) (node (lf 10805780625) (lf 1080978823360118928) (lf 1056831) (lf 10805780625)))) (node (node (node (lf 1543626759) (lf 1035927981531660455) (lf 1089990970819895442) (lf 3449251)) (node (lf 96216999387275) (lf 63225878454323) (lf 120410684874907) (lf 3408215)) (node (lf 30238650327059) (lf 4228309039) (lf 15503777959) (lf 126453501706256)) (node (lf 8043492070650799079562) (lf 5436448843) (lf 68727329169461) (lf 117660227125306))) (node (node (lf 13745036271623) (lf 102816082665643) (lf 14564368533) (lf 3244315)) (node (lf 1187857) (lf 3557187605) (lf 8389369885) (lf 3514795)) (node (lf 6715326495144419672198) (lf 12027736546106405347334) (lf 1080992019110232232) (lf 131951596797976)) (node (lf 990879889489084564) (lf 1695823) (lf 1693423836756607080) (lf 119861129461846))) (node (node (lf 5033287691) (lf 15906218125) (lf 118211594469526) (lf 3522863)) (node (lf 5570256915) (lf 1499317) (lf 778319) (lf 3506545)) (node (lf 7969714099905612644488) (lf 5973286983) (lf 1892559) (lf 138548935098396)) (node (lf 87971601793166) (lf 7583965263) (lf 68727329366109) (lf 136354877866086))) (node (node (lf 95118293049483) (lf 1450033) (lf 1117012018962530456) (lf 3227973)) (node (lf 10182981059645553156114) (lf 94905178124557991190806554) (lf 23757373539) (lf 3359103)) (node (lf 87421711769739) (lf 15638143177) (lf 13651140117478999998514) (lf 126455514972206)) (node (lf 1482921) (lf 50033618231379) (lf 1720445434587758654) (lf 1482921)))) (node (node (node (lf 9597689991) (lf 7046832169) (lf 7852433491) (lf 3383707)) (node (lf 113809185431687) (lf 11289920815357093109778) (lf 120960977551514) (lf 3359067)) (node (lf 118207768879251) (lf 1441952) (lf 62129454243913) (lf 136349106503696)) (node (lf 8043618172539877081226) (lf 7315529805) (lf 136905641320629) (lf 131953878499386))) (node (node (lf 92918464454791) (lf 95669055742090) (lf 12617996333166656897094) (lf 3440927)) (node (lf 88520417992845) (lf 16443154611) (lf 139103053766861) (lf 3342691)) (node (lf 7896026205551422750854) (lf 127008023060679) (lf 68727060930637) (lf 86871887822876)) (node (lf 1302559) (lf 12322848423588720590862) (lf 16712114393) (lf 133055269191766))) (node (node (lf 11476770955) (lf 34637770711055) (lf 66526426882073) (lf 3359031)) (node (lf 14161191059) (lf 16711606425) (lf 6376087583) (lf 3342709)) (node (lf 32437673631771) (lf 7047094345) (lf 1974385) (lf 113260301500446)) (node (lf 88521357631633) (lf 7583965257) (lf 114852675792889672121417788) (lf 2031736))) (node (node (lf 1171471) (lf 11879702697) (lf 67626206978131) (lf 3162439)) (node (lf 954862087250813074) (lf 12550815898) (lf 1892455) (lf 3473791)) (node (lf 120407060603027) (lf 1663051) (lf 133605898215603) (lf 138550143057966)) (node (lf 30239724216359) (lf 63228026183699) (lf 8658034801) (lf 30239724216359))))) (node (node (node (node (lf 1204359) (lf 10847144912192706764806) (lf 133605361361107) (lf 3195139)) (node (lf 43432789811215) (lf 11879653521) (lf 104576584825608357357961290) (lf 3195211)) (node (lf 30238247673875) (lf 68723570860077) (lf 1612345848116068390) (lf 86871082516496)) (node (lf 120407194820755) (lf 120410416455883) (lf 133605831098546) (lf 126456051843126))) (node (node (lf 11208351879) (lf 1384585) (lf 7852433429) (lf 3178773)) (node (lf 96217938911367) (lf 133603213631667) (lf 6241869901) (lf 3244381)) (node (lf 100615985488019) (lf 1745101) (lf 66528037642281) (lf 100065759117336)) (node (lf 10478164998020038557708) (lf 15906480331) (lf 1135043461982863540) (lf 119860592590926))) (node (node (lf 900812294652502150) (lf 7315365933) (lf 119311441748119) (lf 3309861)) (node (lf 7674638256168252850312) (lf 1396149973036711958) (lf 1135028616763703500) (lf 3342697)) (node (lf 1261056275853262856) (lf 1035945575865450695) (lf 132507057627309) (lf 117658213859356)) (node (lf 10551960982613777367054) (lf 113813078204559) (lf 8389615675) (lf 131956025983066))) (node (node (lf 11476885643) (lf 97318524510351) (lf 8120901657) (lf 3522871)) (node (lf 14161240211) (lf 2039961) (lf 12987084340327049003088) (lf 3506553)) (node (lf 32437673615379) (lf 14027399367) (lf 13577380161132188794928) (lf 131951999451166)) (node (lf 88521223381137) (lf 114912858284177) (lf 16980476124) (lf 136355683172466)))) (node (node (node (lf 1006706695) (lf 127005875364007) (lf 133605361344659) (lf 3293443)) (node (lf 43432789794823) (lf 1466419) (lf 121510733439179) (lf 3162451)) (node (lf 47830836387863) (lf 4228341815) (lf 15504007367) (lf 113259361976336)) (node (lf 120409073868947) (lf 119860593524939) (lf 66528306159669) (lf 136351656640566))) (node (node (lf 13356032135) (lf 32438747504683) (lf 14295916693) (lf 3424537)) (node (lf 7600842271574581174410) (lf 1089971177462849682) (lf 6241820701) (lf 3440993)) (node (lf 118208171532423) (lf 56630687948871) (lf 136905372803273) (lf 119856968712216)) (node (lf 121506840682637) (lf 15906611405) (lf 2039929) (lf 133054732320846))) (node (node (lf 2885787659) (lf 15906218155) (lf 972895731106496662) (lf 3326251)) (node (lf 3422724115) (lf 12282388631) (lf 1135028616360984732) (lf 3375473)) (node (lf 14563877015) (lf 1035945575865442438) (lf 1974503) (lf 131951865233436)) (node (lf 88521357582479) (lf 1712209) (lf 2072701) (lf 1884262))) (node (node (lf 9887797121270329483274) (lf 11745452175) (lf 119311441666201) (lf 3547567)) (node (lf 15944596496403) (lf 94905178124558541550665754) (lf 1585337443887546448) (lf 3375485)) (node (lf 50031738740763) (lf 14564335817) (lf 1990771) (lf 102266258800686)) (node (lf 725166411895472272) (lf 1080978823360086160) (lf 1007711) (lf 725166411895472272)))) (node (node (node (lf 2617368583) (lf 1035923583082487942) (lf 1089990970954113170) (lf 3482023)) (node (lf 113809185431691) (lf 32439284424723) (lf 120960977617098) (lf 3424599)) (node (lf 30238650327047) (lf 4228309023) (lf 1044962122311188646) (lf 1179664)) (node (lf 8043618172539944263826) (lf 6241755211) (lf 13724918087124272185396) (lf 119859250413626))) (node (node (lf 22541666230281) (lf 102815948431499) (lf 16443482325) (lf 3522845)) (node (lf 26939175837705) (lf 7852171315) (lf 105181121517887267174711324) (lf 3539297)) (node (lf 7896026205551489900690) (lf 12027736550504451858438) (lf 1117020816129196200) (lf 133051108442136)) (node (lf 990879889489084556) (lf 44535523139599) (lf 1693423836756607064) (lf 126458199326806))) (node (node (lf 2885902347) (lf 1062946280693907596) (lf 1777753) (lf 3162419)) (node (lf 5570453523) (lf 1499305) (lf 778271) (lf 3391859)) (node (lf 1269787) (lf 7047028807) (lf 1892527) (lf 95668115193886)) (node (lf 87971601760398) (lf 5436465169) (lf 68727329235005) (lf 138553901154406))) (node (node (lf 112711552966797) (lf 62125695688721) (lf 1117012018962432152) (lf 3260741)) (node (lf 86321931657363) (lf 102816351084699) (lf 23757471843) (lf 3383707)) (node (lf 102815008792731) (lf 14564270217) (lf 13651140116928103333938) (lf 1425454)) (node (lf 1482925) (lf 50033483997203) (lf 8658067577) (lf 1482925)))) (node (node (node (lf 10134560903) (lf 7046766601) (lf 5704933397) (lf 3178761)) (node (lf 113810124972175) (lf 102816619602099) (lf 990912328639266970) (lf 3391835)) (node (lf 87421443301511) (lf 696393) (lf 62129454243881) (lf 138548129792016)) (node (lf 1286173) (lf 7315628109) (lf 139104664576213) (lf 133053390143546))) (node (node (lf 110510650499207) (lf 102266259726474) (lf 12617996333166656897046) (lf 3473695)) (node (lf 6493974569610265067656) (lf 1482901) (lf 121510733389981) (lf 3359079)) (node (lf 1253401) (lf 118210990497927) (lf 68727060930605) (lf 95667980976156)) (node (lf 17044242358287) (lf 14027448523) (lf 16712016089) (lf 136353804124246))) (node (node (lf 13624254603) (lf 11142112670088899674150) (lf 8120901717) (lf 3408183)) (node (lf 10403111059) (lf 1482905) (lf 6376054863) (lf 3252619)) (node (lf 50029859676187) (lf 5436416009) (lf 62129722695729) (lf 117658348077086)) (node (lf 10805829789) (lf 5436416017) (lf 139104664527069) (lf 2064508))) (node (node (lf 43431850270731) (lf 11879702673) (lf 51133398278171) (lf 3211591)) (node (lf 954862087519248530) (lf 12550750362) (lf 57731273252903) (lf 3506559)) (node (lf 102814874558603) (lf 50033081294923) (lf 134156727894226) (lf 102266795671606)) (node (lf 56628003282983) (lf 12470512451469814947858) (lf 1056889) (lf 56628003282983))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf543f6c4d50771 0x1fc61b783288fdf 0x1afa3f9c08504c1 0x1bdc31c46bf8dee) (w 0x194637286508c73 0x1cd23fac4670e61 0x1f523fbc7e308ce 0x55c17e47f58fea)) (q (w 0x1fee37286e28ff3 0xca23fec36f08f1 0x18e437047ff88de 0x200e37286ae9003) (w 0x201e27788058dc6 0x146c2d948098b6e 0x203631c86aa9017 0x1bd42fa480f838e))) (q (q (w 0x1bdc37048118c3a 0x205637b86aa9027 0x1aac40bc6f70de9 0x206e27788198bea) (w 0x20763e883e10e29 0x207e3b383e10e0d 0x1b82361c6170d85 0x204c32e4817902e)) (q (w 0xf941f383289027 0x208e30d86429043 0x150c33a86df0d91 0x80c12f45438642) (w 0x1f1c255874e84bf 0x209637f85f48d93 0x190c2fa861b0e01 0x194c369863e8c87)))) (q (q (q (w 0x20a61f084ee904f 0x712415c12308a5 0xaac005482d82de 0x195e3758656905f) (w 0x16b2418c13103b1 0xdbc22948338582 0xf8c194483586ce 0x114a1f1c3670696)) (q (w 0x4340e348378a2a 0xae41564839862e 0x20f612785e29077 0xc8241fc59b0b05) (w 0x7e2306c60d0cee 0x8e4005467785be 0x1bc437986ac9083 0x211609081d69087))) (q (q (w 0x1a2a423c6b50d65 0x1854330468b8d6a 0x212e40684ec9093 0x2a426c30f0eb5) (w 0x21460bd884f82fe 0x1aac429c6f70d39 0x1e5c2e287a290ab 0x18ec379866890af)) (q (w 0x187435584ec8cd3 0x184c33d461d8d3a 0x17d234ec6490642 0x94c18e46fb8df6) (w 0x19da42dc5e710b3 0xe1c24e485d85c6 0x11ac3ff485f897a 0x1814342838288d7))))) (q (q (q (q (w 0x11321c1c3210ce2 0x185c32947ff8812 0x218e052800a90c3 0x65e0cc8009032d) (w 0x61c0ccc18b0015 0x219e37b865c90cb 0x1992434c28f05dd 0x1904164886b8c32)) (q (w 0x21be372869690db 0x21ce22088718c7a 0x1b84349c6f70d25 0x21de424863c90eb) (w 0x17d432986d30df9 0x195243cc2630ca7 0x9ec18e46558c36 0x21f625e832890f7))) (q (q (w 0x21fe3c184590f1d 0x1bc2440c6930d55 0x186432048838de6 0x186435984ec8c83) (w 0x221613e81f88c33 0x221e0c480a503a9 0x702444c27b03f1 0x170c2ed41c190e6)) (q (w 0x223633883209117 0x1922447c2e303f1 0x752309c1f10c26 0x46c0e946498146) (w 0x13c2448c1850237 0x185637186150d5e 0x2a371c27d1111 0x762449c189030a)))) (q (q (q (w 0x225e0c488958146 0x2a44cc55509f1 0x166c2c0489b871a 0x227e0c381d2913b) (w 0x1a22450c1870015 0x1bde35586898dee 0x1bcc34f48a3877a 0x1a562448695114b)) (q (w 0x1da2453c59b0b81 0x17fc3c748a98bfe 0x22b6371831c9157 0xc72328c6510cc1) (w 0x21cc0e34661850a 0x1e6c2e687c4915f 0x1d5c189876e9163 0xc64188875a8edf))) (q (q (w 0xe3424b476f8ede 0x1f4c1fc87c29167 0x22de28d8506916b 0x36421c81ad01fd) (w 0x22e626b876481b3 0x71a45dc5ff0fa9 0x22f618c8263104e 0x1e643b1815d0e95)) (q (w 0x1bfe35a86fe917f 0x1f8a460c643038d 0xbea461c6010bfe 0x185c36848c5853e) (w 0x1b462c585b68c2f 0x231e0f981f705d1 0xbec17f80e5055d 0x1b6637286d89193)))))) (q (q (q (q (q (w 0x126c25083a50721 0xc2466c0ab1197 0x80c3e148cf8686 0x11ac22748d18f0a) (w 0xdec2018328889f 0x1b5c379865e91a7 0x8b414782fa91ab 0x23661d584ce91af)) (q (w 0x16e246dc0a910c5 0x134c3dc48dd8dc2 0x238626a87aa91bf 0x238e09781290015) (w 0xbf20ccc12f0331 0x194413248e58572 0x239e37586028ca3 0x23a60f880030c8a))) (q (q (w 0x16da475c58d0b6d 0x1bcc36b48ed88ce 0x181430180028daf 0x18162c585748c07) (w 0x204e16488130b71 0x122477c42b099d 0x85610a88cf06e6 0x19aa478c4d10f89)) (q (w 0x1854476461b8c36 0x40c0ec461588ce 0x23ce05481d68cd7 0x15d247ac4b50bb1) (w 0x20142dc48d591aa 0x146c2dc44f189e2 0x21f625c887c91ef 0x10cc2d448f9892e)))) (q (q (q (w 0x23f611e82fe91f7 0x179247fc2bd0bc9 0x240e25189018b12 0x179a482c3430015) (w 0x1bac3474907886e 0x146c278468f8ce2 0x1bac34244f187c2 0x24262c587b28d0b)) (q (w 0x2a450c8a10f95 0x10d4080490b814e 0x1282075c0eb057e 0x1b9436041018812) (w 0xac0178454886b 0x243621883288d83 0x243e013802f0799 0x244621983770651))) (q (q (w 0x16aa489c34308a9 0x16da48ac5c10582 0x8a429a491788ba 0x88c10b49198b82) (w 0xc7248ec2d31237 0x247e0fa81f7051a 0xc8400188e70ce1 0x3bc01c80350ce3)) (q (w 0x239e0a2814701e6 0x23a2490c55709f1 0x6c2148c291052e 0x24842c0429780ea) (w 0x9b6136831c9247 0x249618e822505d1 0xb4a493c09303a9 0x1a740f84929854e))))) (q (q (q (q (w 0x132c19384cc8d3b 0x133635a86d48997 0x20aa495c40908a1 0x10dc2bf482b88d6) (w 0x17ac22d84ea925b 0x11b42e0492f8bde 0xda422845318a62 0x214385493188aa)) (q (w 0xec406149338eda 0x21c421f49358756 0x13aa49bc5ef0386 0x24ee0e18939901a) (w 0x24f624b81570946 0x24fe25083a50935 0x2506270810f0385 0x1b8a4a1c2a70b0d))) (q (q (w 0x1bcc31d494585aa 0x17d440b85b68c77 0x13aa4a3c58b102f 0x229437c49499032) (w 0x12a42fa84871297 0xe424a6c4d10bf6 0x253e24d849700d2 0x25461638877038d)) (q (w 0x254e15e857b0b51 0x139a4aac18d05f9 0x255e1ea83bb0dee 0x8e011836d008d) (w 0x22042774959844e 0xc4c0e1495b8882 0x18ec34f495d82de 0xfec1fa86708c77)))) (q (q (q (w 0x1a7e40684ee87eb 0x257e04383d7038a 0x2586189815d0385 0x119c403c8070b71) (w 0x7402349638a36 0x11524b2c0c9018a 0x215427549678682 0x133435949698912)) (q (w 0x1ace1538580899b 0x25ae27786f70771 0xb1a435c86b0d31 0x200c275496d90ee) (w 0x21c40e346978d2e 0x1a7c0e14803887e 0x25c61ea856292df 0xc5c08c88730385))) (q (q (w 0x25ce23384ea90e7 0x11042fa86ff0d31 0x25d637c85f48dff 0x25224bbc4b51291) (w 0x1bcc37c49798952 0xc82378c5f50de2 0xc5c3b6467b8cf6 0x1be62e289788de7)) (q (w 0x139a32ec8150cb9 0x1a6237ac6f5102a 0xc5c37f46998d6a 0x186c38046ff8232) (w 0xbd62fa82f5102b 0x199a4bcc80d0385 0xb1c38086678cde 0xb4228497b8bea))))))) (q (q (q (q (q (q (w 0x740aa497d889a 0x30a00ec11f03ae 0x199c165403d807a 0x25f41a5844c92ff) (w 0xc5c153876c9303 0x4640e1476f8ede 0x19e435486da9307 0x10fa4c2c3210b32)) (q (w 0xc824c3c6af10de 0x166c2f046758cea 0x26260b7848a8bc3 0x262e220888109cd) (w 0x16b233cc6790641 0x26362bf8587057a 0x16ca122c2450a85 0x1bd42fa498f900a))) (q (q (w 0x1a3e34783208deb 0x228c27749918802 0x1a9635a86a49327 0x17d24cac431092d) (w 0x4641634815902a 0x1dbe3b78756932f 0x1d5a40ac81505dd 0x252c24446f38de6)) (q (w 0xd0422647578bea 0x266619583bc9297 0x20e2405c5fd1015 0x17fc476483989ae) (w 0x257626e895c91db 0x260a414c6011051 0x18044ab4983862e 0x25362e2894c92af)))) (q (q (q (w 0x254230ac5ff0c29 0x134c4ad4951862e 0x25ae26a896a92b7 0x1be24afc4e312bd) (w 0x134c4c546f989a2 0x25be26b896e9317 0x258a4b4c4d112d1 0x180427849638bfe)) (q (w 0x183e307800289e3 0xa308c6110005 0x182400146078c0e 0xe30580028c13) (w 0x7c2305c64503e1 0x19cc19041f18c8e 0xd9634183648643 0x17d2322c7010be9))) (q (q (w 0x1b9431745f58dfa 0xd9637283648c5f 0x18c2311c6d30c45 0x19bc31246318d6a) (w 0x18ce33786328c4b 0x1ae231bc66f0c6d 0x1bac33e46478dd6 0x19ce37686868cdf)) (q (w 0xc82303c6ed0c0d 0x1b7c30443218dda 0x19d636f86748c13 0x18aa001c6cd0005) (w 0x1aa4307462b8d52 0x19e635486788c1f 0x196a327c66d0c9d 0x19b4308465b8cda))))) (q (q (q (q (w 0x19b621689528c23 0x255a33ec4e11305 0x17ec37c468389aa 0x1aa627086fe8d0f) (w 0x3a400583450821 0x1ae6167883a8d6b 0x148e29085230d39 0x2472366c0670479)) (q (w 0xbf2369c00701c6 0x183c32c46df81ce 0x1bae1c5849c8dcb 0x1bb62db8875087d) (w 0x161a37cc42b1259 0x25d237ec581085a 0x185c2b346ff914a 0x21d607184108e03))) (q (q (w 0x7e2496c0630479 0xfcc2c14953850a 0x260e003819a92af 0x2a4cdc3f3087d) (w 0x126a4cec12b0266 0x267e21f815707e6 0x24dc32149a19282 0x11524d1c10f1282)) (q (w 0x19040e149a5868a 0x44c37649a7904a 0x26a617281f88ddb 0x49c00549ab85c2) (w 0x17924d7c12d135b 0x44c21f49b1885a 0x117408788029367 0x150433c86ca936b)))) (q (q (q (w 0x2640eb4247848e 0xcbc04381c08a83 0x1b2e06f800a8383 0x26de29f853d0d39) (w 0xa324dcc3f308a1 0x3a436949bb85ae 0x55c14782fc8da7 0x26fe0148454937b)) (q (w 0x1bd21ffc68f07fd 0x484228468f87aa 0x130c26283288deb 0x113407184149383) (w 0xa2c18e49c388a6 0x271e0908452938b 0x27262cf84050afd 0x18424e5c5a10b01))) (q (q (w 0xef41dc8055002a 0x273e071800a939b 0x12de33a86a7096d 0xef41dc80550709) (w 0xee609989a480ab 0x158c2b4839f0489 0xcac22942458a36 0x1a9e30986c68ceb)) (q (w 0x13aa363c33d0899 0x27462ed89a59086 0x13aa4e9c0250015 0x1ac11e4987930e) (w 0x275e1a2845293ab 0xb1a4ecc84b0385 0x2a4edc667051e 0x15b24eec123023a)))))) (q (q (q (q (q (w 0xcbc21e49df8a76 0x1b7e07486de93c3 0x14f42b149e38826 0xc941b389c293cb) (w 0x26e608189b893cf 0x20424f4c3910939 0x12ec19449eb8b96 0x4bc4eb44bb897e)) (q (w 0x154342888c897f 0x186630c882480ab 0x13b4342c8430bb9 0xac2421c4b50612) (w 0x8444f6c2d30572 0x1f44cc49ef825a 0x27ce0ec89f188a6 0x11a623684690651))) (q (q (w 0x1fc24fac13313ad 0x71a3f8c4310756 0x126a0a0c0bb0282 0xb44109417d82fa) (w 0x114c28b802b0446 0x27e603e80c293ef 0xb4a4fdc10f12b5 0x7d42d549fd854a)) (q (w 0x44c3b641f58a6a 0xfe44f045358e4a 0xebc1d384968b57 0x178625e85e08edb) (w 0x2786204876d08d1 0xbf24ffc3ab0651 0x27842f04a01854e 0x166c2f145e188d2)))) (q (q (q (w 0x280e2a285e293c3 0x13b24d9c45b1365 0x38417e4a0587c2 0x28262668566940f) (w 0x270a505c4bb0939 0x222a506c3250672 0x2014275488b8b16 0xc86190867e941f)) (q (w 0x71a508c3250991 0x12140e14a138232 0xa0c42e4485887e 0x40c4cd4a15863a) (w 0x103409584509337 0xa2614481f8942f 0x257250cc40d08a1 0x77c18e4a1b8232))) (q (q (w 0x287e31d81c8943b 0x28862b184cd09dd 0x5f2511c45909dd 0x10a420a417d881e) (w 0x39c06f8966944b 0x263e4c784ee944f 0x84a514c0350285 0xc9c2a642218442)) (q (w 0x200640088ec9457 0x20a4516c4cd0ad1 0xfe421f4a2f87c2 0x271e23589c69463) (w 0x10f2519c6670589 0x20bc17e4a3587f2 0x43c1fc8802946f 0x28e609381d29007))))) (q (q (q (q (w 0x179251dc10d12a1 0xa141444a3d8b42 0x290630d82f0947f 0x178a521c5451355) (w 0x1a142754a4584a6 0x28244144685896a 0x12d44e84a0987c2 0x27e04f81d693a3)) (q (w 0x291e2c98591136d 0x1abc3fd85ed0da1 0x2926125823c8da3 0x292e2f685270b71) (w 0x1bca526c1650911 0x273a527c1e305b2 0xf1c2504a518056 0x139a529c40b08aa))) (q (q (w 0x48439348a39146 0x1a244cc845294ab 0x21fc2338a549333 0xc242ee4a558f1e) (w 0x149429389b694af 0x59c0b5861094b3 0x26262e6898894b7 0xbfa52ec3d70e15)) (q (w 0x9ac1104a5f8306 0x12ac4b44221804e 0x10cc214857e84d7 0x1042531c32914c3) (w 0xfe434a4a658852 0x43c4574695946a 0x21d62148874915f 0x121a51ac69311b9)))) (q (q (q (w 0xeea42ac4eb10aa 0xc9423b4a678dee 0x18c005447588ea 0xbf417f80e1004a) (w 0x1aba23bc1d303aa 0xd9601c84ef06ca 0xbf2534c2830639 0xde44b24a6b8556)) (q (w 0x1602064c0c90456 0xbea115c2a30b3a 0xdea1bcc2ff01ca 0x12841c883c70782) (w 0xf0624d887d097a 0xf1e0af84dd0389 0x1b6c14e85c70b31 0x1222cec2b70cb2))) (q (q (w 0xf320a9c153044e 0x126a32cc343013a 0x7d448c46db90fa 0xaf415741f5922a) (w 0x11345288452922b 0x4a40c381d894a3 0x29be512845294db 0x27fa538c0e10015)) (q (w 0x27fe250849d0856 0x161c2bf82bd0559 0x29d616d847894e7 0x75253bc24f03f1) (w 0x227a0ccc1d70332 0xda41a5489f8252 0x29ee22a845114f3 0x161a53ec4090b0d)))))))) (q (q (q (q (q (q (q (w 0x29fe204857f057a 0x102453f82ad0b0d 0x2a0e23384f09503 0x29d2542c55911c1) (w 0x10a42294a7582a2 0x74a543c3431226 0x62c0ea4a898252 0x2a3619e83289517)) (q (w 0x23c446f889f11b5 0x227c0cc88e11172 0x66645c88f111be 0x23c246fc91b13d9) (w 0x23a248dc8b910ca 0x13220ffc20503fe 0x8162f285e3075e 0x23a641a8a750331))) (q (q (w 0x11e447482e50429 0x20d42aa81e503c6 0x244c4788495079a 0x246c543834308a6) (w 0x2a140cc88b90396 0xc861908332842b 0xf32199c1e50e2d 0x1284225840311b2)) (q (w 0x2c1c6849d03be 0x76409781290332 0x236647888b9042a 0x22e410a88310f11) (w 0x246e36b857491d3 0xb243cd865f0532 0x16242d282af05fa 0x1f6c54187dd0b82)))) (q (q (q (w 0x7941f883710e2e 0x66445c85ef0be6 0x1ccc10184a30aba 0x40c542877710be) (w 0xf3445c81210252 0x12841f984470896 0x20c41c68101093a 0x22e447488d9042a)) (q (w 0x4a4097800b11e2 0xa6416243f19172 0x8541f881d88bdf 0x15543e742159172) (w 0x1f6210ac21507e3 0x114a10ac2150aa2 0x1ba46cc37506d6 0x2382037c6090c42))) (q (q (w 0x9540364215842a 0xa453c4621849e 0x27b2474c45508a2 0x19d253ac8df004e) (w 0x18c11f467588ae 0x2a0e42f832894f3 0x7344788a530015 0x2a40528199039e)) (q (w 0x66645c821511c2 0x1ee20e7c47908a1 0x4e20ccc4d30332 0x2409c421583c6) (w 0x10ac20948b9800a 0xca420386da91c3 0x12e44d886da91e3 0x47c00549b1864a))))) (q (q (q (q (w 0x2a161b5834c94a7 0xd32547c25703f1 0x3bc0d14a9186d2 0x24438341a382c2) (w 0x2143874a938112 0x2302549ca930eba 0xcbc1de4a95821a 0x2a661ea870e952f)) (q (w 0x288630083d51441 0x2a6e18c83150eb1 0x13ba54ec0911181 0x299e30083d514ce) (w 0x1d1254fc119087d 0x2a863c9875d02ba 0x1e743b3815d0e9d 0x2a9625a84ea9547))) (q (q (w 0x25c2553c11912a1 0x187424549718c02 0x17cc2f885ed0956 0x14ec25185e69553) (w 0x213642687589557 0x86208dc1870235 0x1e2210cc2730aae 0x11644b44aad85b2)) (q (w 0x15242ac894e955f 0x1e442f285e70cda 0x128c25584b50f0a 0x1aaa558c23505f6) (w 0x13c4276887f1332 0xf543c785f30bda 0x1e1c3c580871562 0x15642ab85530f02)))) (q (q (q (w 0xfe44b44999862e 0x1d044cc870a9563 0x7a40a88765062e 0xc740f1814d03da) (w 0xb9c16f82d903f2 0x2a6c527414d85c6 0x53418e82d903c6 0xc5c189877e829b)) (q (w 0x293e051890a9333 0x534556830f0f35 0xb8c16f8888829b 0x1bca0a6c14d1113) (w 0xc543c446f39536 0x534556c7771537 0x8d40fc414d85b2 0x210642082fe9567))) (q (q (w 0x2ad611b818905fd 0x1052426c9991099 0x20ca4ccc4910856 0x16da55bc5810dfa) (w 0x2ac10b4ab9941e 0x3a42504abb804e 0x7860f08540957b 0x2aba55fc6f709dd)) (q (w 0x2abe2f885ed07f2 0x16a2560c42b0821 0x154c2a64907920e 0x17942f1823d075e) (w 0x154c11e4ac3907a 0x10dc2f3824f0a9a 0xb4a562cac3064e 0x8d417f4ac781ca)))))) (q (q (q (q (q (w 0x2b2e15c82fa9593 0x2b36112822304e5 0x1eb22d3c9070b4d 0x1d52483c3d707c2) (w 0x1e6a567c4a90956 0x6143cd4ad18312 0x23a2568cad10016 0x10240cd4ad38772)) (q (w 0x2b5e2ac834a95ab 0xda407282d3041e 0x2c073845508a2 0x2a642774ad98262) (w 0x2a662f985ed1052 0x17cc2f682771411 0x2b7628a891c95b7 0x115407282d315b2))) (q (q (w 0x2b66098800b01ce 0x2b7e474820f0159 0x9aa55dc9671575 0x85a135c5f10bda) (w 0x20d4229883715ae 0x2b5c214847895af 0x146c5104ad7906a 0x1d2c3a7874515c3)) (q (w 0x2b843e14ae38ea6 0x9ac3e587a70f8e 0x83c2a985f315c6 0x9ac39f4ae182ae) (w 0x2b8456883110ee6 0xf340fc82570a76 0x5d40ab8457088a 0x2b5c1f9818b00b6)))) (q (q (q (w 0x18403380690446 0x9aa56bc14d0262 0x1e5c3d08ae388ce 0x1ddc18887290e86) (w 0xf543d84ae582ae 0x1aac28384ed0a36 0x122435188530d86 0x2b9e2f985f10bda)) (q (w 0x2ba63a984670e41 0x1cba573c4ab15cd 0x2b9c575c7cb08ce 0x2b843fa87f715d2) (w 0x154c0fc82570a76 0xcac572820f0ab2 0x5341f98ad708a6 0x16c0ba806702ae))) (q (q (w 0xb6c11181fb0316 0x1840eb831b05aa 0x29ea56bc13115b2 0x2b86098820f0ab2) (w 0xb3456b845515ba 0xc443bb4ad78262 0x1c92568cad115bb 0x1dec3b9873f15c6)) (q (w 0x2b4418d827295c7 0x18403381d715ae 0x14da568c13115b2 0xf5c4c94ad791b2) (w 0xcac4c9c5f30bda 0x2b66228845508ae 0x9c6074827105a5 0x29ea572c16504d5))))) (q (q (q (q (w 0x9c44744ae78aae 0x20c405581310aae 0x2b4441880a30016 0x1c942338ae484e3) (w 0xc443bd87730e7e 0x2b96233899295a3 0x1e6a576c3e112c5 0x14e2138c27115ba)) (q (w 0x145c11488d90a9e 0xee41a282d30afa 0x1c09889ef0422 0x2bc6044899295df) (w 0x1154219833f08f1 0x2484204857f08a2 0x1405381d90336 0x10245684af3800e))) (q (q (w 0xdf44ca4af587e6 0xf5c4b584790336 0x1dc4195833f03b2 0x1144489845515a6) (w 0x1c94384846715ea 0x7941888af30ef6 0x5342f6879b03be 0x1c09889ed000a)) (q (w 0x2bb43bc4af384e2 0x1dec39287090eea 0x1c34576879c95ef 0x2be639487a10f32) (w 0xc740fc82850ab5 0x2bcc47981d7014e 0x9c416b82d515de 0xf5c4214af38262)))) (q (q (q (w 0x179429d87710efa 0x124447d856d0aa2 0x2bd439f870915ee 0x7943fe831115a2) (w 0x10a43cd81df0636 0x29440ec81d707e6 0x83401780270d82 0x2bbc56b82d515e6)) (q (w 0x5342f985f10bda 0x9c416b80050262 0xc3c3c4427185b6 0x1dc6138879b061f) (w 0x2a223bec11111cd 0x2b3410c484382e6 0x754097889295a3 0x2a22577c77103ae))) (q (q (w 0x293c5774a89830a 0x862527c7711512 0x29ba577cacd0636 0x293a579c6c1005e) (w 0x3ac22843338666 0x4bc05381d881d7 0x102c4668a6c95eb 0x8e40c68af50016)) (q (w 0x1ccc57687d8919b 0x54a536c7cf0fba 0x26ac536415386ee 0x5342f985570aa6) (w 0x29b63b88333046a 0x2bba485c90b03ad 0x140c480a31062 0x29c106827295df))))))) (q (q (q (q (q (q (w 0x12a44b44af78016 0x9ac2f885ed0eaa 0xba42de82050f8a 0x2b2c1f984570852) (w 0x634360802f14a2 0x2bd4566827302ae 0xc6c57b81df014e 0x5343b88a4f15de)) (q (w 0x73417f4acd94da 0xc6c57b8acd15a2 0x1dc45368a4f15de 0x2ac56c87aa949f) (w 0x3a419981d900fa 0x29b40c282f90252 0x2a199ca4f0ee2 0x2b4a527c0930132))) (q (q (w 0x2c054802914de 0xbfa536c189031a 0xa40054acd831a 0x1b041694ad180c6) (w 0x20c40c482f70016 0x2b46098845515a2 0x88c55d81dd15bd 0xa944fe80eb03b2)) (q (w 0x1c00481851512 0x2ab2075c13115a2 0x1dda4fec33305b6 0xa40ec4abb862a) (w 0x2b4e15782fc95a3 0x2b6653880ad03b1 0x73a568c12f15a1 0x73e1918327082a)))) (q (q (q (w 0x1c5c3998ae50fb9 0x2a56fc14d0f56 0x2b4a55ac771156a 0xc543c24ad391ca) (w 0xb540fc47738ee6 0x2ab2577c2d715cb 0x2ad655a8aef0666 0x2ab40c282a505f9)) (q (w 0x2ad61998771156a 0x13e257bc3330eed 0xa9c4948ab70422 0xbc0c68a6e95f7) (w 0x1c16982fd0d82 0x12d43e64a6f825e 0x2bc2567cacf0e92 0x1c4c3e587a708ce))) (q (q (w 0x15d439b4afd8e5e 0x16c62f884670b62 0x16c43d883d70e39 0x1b64355850709da) (w 0x1a84429825d0d86 0x122456f87f50d46 0x55c5678afd12d2 0x275c229832b15a2)) (q (w 0x17c42f684150852 0x1c0f2814d0be6 0x4bc57d8a6f051e 0x27f40ef8af71536) (w 0x9761f98771156a 0x11e419184cf13d1 0x6342018ad108a6 0x4bc002814d04ba))))) (q (q (q (q (w 0x1dc44fe81df156a 0x16c6578871684bb 0x16c4350c9090f5d 0x1fec2f687dd0b6e) (w 0xcac56784eb0d5e 0x3ac22a8457159a 0x17cc2f6825d12fa 0x2a6c57d81e5029a)) (q (w 0x2ad409781df15ee 0x1c6a075c77113fa 0x2ae212ec71f0b16 0x10522d8c5f30bda) (w 0x2a45438831031a 0x2a6c57d80eb1226 0x1c4fe877115ee 0x1792075cab5025e))) (q (q (w 0x23ec23c86a38862 0x25f422a892906d2 0x93c2f346d98d82 0xbec26481f91213) (w 0x105423c82a70646 0x17924f4c0070852 0x24a416989990cda 0x27a42298ad1005e)) (q (w 0x1c16b82d50db2 0x55c47e46d9825e 0x132247ec3f315c6 0x17944be83af0862) (w 0x16c42c488fd0bc6 0x1cfc3bd84670956 0x231c3b98a9b0e4a 0x27f4199814d0db2)))) (q (q (q (w 0x3ac55a800503be 0x19b456146d98ee2 0x2b3456882fd08aa 0x4bc07586d9031a) (w 0x27f43b88ab5000a 0xb042b585e281d7 0x24a446382e9051a 0x11542298429082a)) (q (w 0x2640148027031a 0x2a2409781d703a6 0x18c17f46d9844a 0x2a392c18903aa) (w 0x53418e87250db2 0x3ac54489fd0666 0x2bec51246d98ee2 0x2b2c492845508a6))) (q (q (w 0x1b6454489fd029a 0x74c0c681d70052 0x1b663b880eb025e 0xccc36c8a490639) (w 0x13e236cc0eb000a 0xabc180473f8a9e 0x74c0988aac8ef7 0x1b64544800b0312)) (q (w 0x3ae3b880eb0666 0x1b663c583150ef1 0x8943b8c24b03f1 0x1a5e34b8a308ef3) (w 0x23f62f985ed130d 0x1c2638483150e15 0xfd61c0837f07e9 0x15324f4c14d0e65)))))) (q (q (q (q (q (w 0x27f62f285e3075e 0x1e24512c3170ec9 0x61450381d094df 0x2b24472888483a3) (w 0x264a442caad063a 0x2b2c3714a9b865e 0xc7255ac0a704e6 0x16244ab4ac984d2)) (q (w 0xac5648ab492af 0x2ab400580a703ae 0x744015c8850312 0xbfc133831c83a3) (w 0x2ab401581d1030a 0xc5c3b3402b94de 0x25f409a41d18f16 0x254005426788a2))) (q (q (w 0x21f426448858136 0x10dc4e083ab156b 0xd84008803a9593 0xfb419183ee8077) (w 0xfb619383ea86c3 0x15921f7c3d509d9 0x2b242f345658a36 0x1a40c94ac98bc6)) (q (w 0x29362e68a4c95bf 0x14de2b6854f0a6d 0x14e2571c6cd11c9 0x16fe2df822906ea) (w 0x1bb2578c5c70be9 0x171c3b546ed88ba 0x17403d4af78eb6 0xdb406380c303d6)))) (q (q (q (w 0x17fc3f5405d8646 0x1174393407b8bf6 0x116c39c4afb8f1e 0x9c43df4afd88b2) (w 0x119c3964aff8ed2 0x9c423387229603 0xb6c57e8aff1602 0x9c6187831305d6)) (q (w 0x2b1e0938ac71471 0xaf42bd80e90561 0x2bf458087be95ff 0xf8430e8a4c9603) (w 0x17cc2f687530956 0xccc16d87be8c3b 0x11341b589808667 0x1ee422d87329607))) (q (q (w 0x9c60a68270960b 0x1dda583c8931061 0xcbc4ad4b098632 0xbfc11c8a709617) (w 0xf542774b0d85fa 0x21d62238874961f 0xea4ccc0e71331 0x13744c4403b8436)) (q (w 0x15c62b8859c8437 0x2a7a2cec5f71115 0x1364518488b89c2 0x78608f81e09313) (w 0x20b24f3c36f13cd 0x136c2d5482d89ba 0x16ae2708a1289b7 0xfba509c4d51441))))) (q (q (q (q (w 0x17c449b43ef8c02 0x27be00389ee926f 0x251a4fdc45b13f5 0x180434749478bee) (w 0x26d627089b48d1f 0x282234ac5c90d29 0x17ec4e84a098c02 0x137626e880293a3)) (q (w 0x22ba1b2c3df06c9 0x17fc4c7480389c2 0x70626f81c0915f 0x232a4c7c4e11345) (w 0x1405849a392ce 0x1c09d40af815e 0x134c4d940b1826e 0x4ee189882c826f))) (q (q (w 0x2b9a2d5c3170b55 0x13541f7482d8ab2 0x26ce26a8a6687df 0x1a3a4a3c5c3128d) (w 0x136434a468f89aa 0xd9623283648d2b 0x1532122c5fd0489 0x2241de4a21849e)) (q (w 0x28c6269832f07ae 0x124e03484930725 0x299e37e85ad0b01 0x9aa4dfc025137d) (w 0xcc41de4a9f87f2 0x19aa573c5f30106 0x17b44c9895b00fa 0x2c46251849a8cd7)))) (q (q (q (w 0x9ca1fac3f50915 0x5945584b138d82 0x2ac613885f10bda 0x1c2a4c1c0051305) (w 0x13aa58ac1e507c2 0x2c5e37384b5108e 0x17cc2f885ed0d09 0x1ecc1eb871e8d0b)) (q (w 0x1c141eb87449633 0x9c418486849637 0x142435e84f6963b 0x1a4c35f89cd09b6) (w 0x139c4c586ab0d12 0x76235ec5f30bda 0x12ac1fa49cd90ca 0xfd62f985f102ca))) (q (q (w 0x2c7e3d9832f0fad 0xc44590c5530eed 0x2c9616d830e9647 0x19aa0b9c1731471) (w 0x12ac5584b27865e 0x2a6448387189563 0x2ca62f985ed09de 0x1ec43df8a9b0e39)) (q (w 0x1abc3fd88f71537 0x2c8c13885ed1652 0x1f5a595c07d164a 0x162c596c49d10fa) (w 0x2ac4404837d0f86 0x1edc3a583e11366 0x1f5438a87d30f52 0x9c42f985ed1656))))))))) (q (q (q (q (q (q (q (q (w 0x7340ef807d164a 0x4c459387ba9657 0xf5c18782710396 0x2cbe59187d8964f) (w 0x28c0ea806704e5 0x146c51a84409663 0x28d62f985ed065e 0x242c4d7c9af061d)) (q (w 0x242e1878ac71662 0x16e437388471531 0x1f7454cc5ed0a36 0x1f5a598cb2504e2) (w 0x186c56182f30612 0x2ca440486b70b12 0x1f5438a874b07c2 0x9cc0ab822d1662))) (q (q (w 0x17b400580a703b2 0x2c8c13885f30be2 0x2cbc2ac8557164a 0xa3c48581e503be) (w 0x2caa179c30f05a6 0xd3c02281d906f6 0xbcc00382a901ca 0x15641b08b2f05a6)) (q (w 0xc3c16b853303ca 0x3ac23a85571646 0x26bc592890b03c6 0x26be2f68b0a85e7) (w 0x2a6654c83d50f7e 0x1fec54c88f70f61 0x1f3c2f68b290d5e 0x19c0ec88310206)))) (q (q (q (w 0x79417980a304e6 0xc3c1388b2f1216 0x15642ab8b251646 0x1faa179c3130eca) (w 0x752485c7d70a36 0x83c3e74a9982ea 0x1eea585c30f05e6 0x2a5e2f987ad152e)) (q (w 0x1c3a594c4ab0e25 0x7941ea83e10ab2 0x15644834b2b863a 0x7945918b2b0e32) (w 0xcbc35e4b2b863a 0x12ac1f98ae10f76 0x7ec138816504d6 0xc3c10787d1041a))) (q (q (w 0x3ac03e8a968d7b 0x1af43e3818703b2 0x32c09385590f5a 0xc3c179820f0fa2) (w 0x1aac34481df0e9e 0x17b41388b2309de 0x32e59585f3063a 0x2a5e4328b2703b1)) (q (w 0xfcc1fd8ae10f75 0x1f1c0b2826b0d7a 0x83413887ad152e 0x1c64187820f0fa2) (w 0x32c00580a30ab2 0xbcc1068b230e9e 0xc740f281df061e 0x19ac3d440cb9656))))) (q (q (q (q (w 0x22dc38a88b5030e 0x1aac35f8693087a 0xfee2f985ed09de 0x17c4184858b13a1) (w 0x2cb435ec2710be6 0x76403e83bb06fa 0x1f4c55887c3030e 0x1a2418781270f52)) (q (w 0x17b413884ef0d56 0xcbc3d541278be6 0x49e13883fb024e 0xcbc26d88a10cd5) (w 0x1f543d8871d0fce 0xd3c1bd8009024e 0x114591853306c2 0x1a4c23a820903ca))) (q (q (w 0x83407584ef0d56 0x83c0f180cb0ab2 0x2c9417981fb061e 0x17cc18e85ed04e2) (w 0x13cc2c341279656 0xcbc21e850907e6 0x9c42f987d50f62 0x20242c4892287f7)) (q (w 0x1a4c09382a907f6 0x156427786ab0d7e 0xbcc0fd830f041e 0x17cc2f68271164a) (w 0x258c3df41279656 0x3ac093872d0f6e 0xbcc1078b250be6 0x2cac18e81e3061e)))) (q (q (q (w 0x1fec2dc41278196 0x17cc2f6880687f7 0x1f2a26dc51b04e2 0xcca279c3f30c3a) (w 0x2cac1878b0b09b6 0x27343e543338196 0x28c4d78ab10206 0x1f5400587b10fce)) (q (w 0xc3c107820d04e2 0x19ae2f688f68c3b 0x1b6a403c6af0ff6 0x1f5c43281d91336) (w 0x28c55886bd0f86 0x1a4c403800b0fa6 0x17cc2f684ef0d56 0xc3c107820d04e2))) (q (q (w 0xd3c23a837b0c3a 0x83c29983330876 0x78c1068045164a 0x2cac18782f30412) (w 0x7942ac83610196 0xcce093831d1646 0x17cc25583f51499 0x23c443e86ea87eb)) (q (w 0x27445238b1c8c3b 0x219430e87d70612 0x17cc2f883f50f86 0xcb41b243f584e2) (w 0x292c57383f50a4a 0x2c39887a90e2a 0x1a2442987fb0cd6 0x17b427786ab0d5e)))))) (q (q (q (q (q (w 0x32c59582710be6 0x11d41bd8333024e 0x2c94591853306c2 0xc740f181e5008a) (w 0x83c21d834f0412 0xc3c179820d0ab2 0x1aec27b85088413 0x424355860f0d7e)) (q (w 0xcbc4d784ef002a 0x1ce43d88a9b0096 0x10ec10487d50016 0x2c9413885f30bda) (w 0xbcc107820d03f6 0xc740f281e3061e 0x15bc09385591656 0x102427940158666))) (q (q (w 0x1efc38e813114f6 0x9ac3e24109861e 0x102441883f302ae 0x834138813114f6) (w 0xccc2ac82f3041e 0x1cb2104c0a3061e 0x78c2f9820912c6 0x156419981091656)) (q (w 0x83c18e81df03ca 0x2c9418782f3041a 0x2c06580151616 0xc3c179820d024e) (w 0x1c844b1874a802b 0x2cac06580150ea6 0x2c942f981df03c6 0xc7418782f3041e)))) (q (q (q (w 0x2c9426d8768802b 0xc3c179820f0ec6 0x54591876707aa 0xc4c00a875d0626) (w 0x5618887770ab2 0x2de0a480b7034d 0x14aa065c0830175 0x146c3f341098d4e)) (q (w 0x146c3ee41278fa6 0x251418741a78f9e 0x1f0200acadd002a 0x1142104c7bd0b16) (w 0x1984577420d885a 0x9c606f8134841f 0xbea179c17b0015 0x543cd430f859a))) (q (q (w 0xc4e36682fc8623 0x2ada196c1f7118a 0x15142f34333854e 0x154c5848764869f) (w 0xd9618c876486c3 0xfd62a285a71405 0x136e23384b50b61 0x152c03cc07904ad)) (q (w 0xc3e187827289e7 0x1f82284c29f03f1 0x7d230ec7e50b16 0x146c2da41f5886e) (w 0x63c55e82fc8cd7 0x1aee204857e8d4f 0x184235ec40912f9 0x184235fc15b02b2))))) (q (q (q (q (w 0x142419646cd8216 0x17b450246eb83f2 0xa9c17d45f38be6 0x5ee0bd82f88e43) (w 0x1d9a403c2d703f1 0x169c2f1486587aa 0xff61fe86028b4f 0x228633689990bc9)) (q (w 0x114422a83691219 0x23de02d8256916b 0x1042486c36908f1 0x28ac2d4499b8922) (w 0xb044e6c9fd0b4e 0x273412985a693a3 0x28ae13b8706940b 0x1672523c3f31621))) (q (q (w 0x16762fb85c30de2 0x1bc624489570bb5 0x204e22e81131025 0x8f24abc299058d) (w 0x402525c24f0aae 0xde254bc06700d6 0x80c3c04a9b846a 0x5743a44ab18f52)) (q (w 0x1dfa55ec1c50276 0x13a256ec015062a 0x44c22d89891102 0x1cb451d87829313) (w 0x1c9c22d84dc95c3 0x664553878509bb 0x2b9c553878c95cf 0x1d944f3828f15c2)))) (q (q (q (w 0xfac17e83611526 0x13240f581ab03be 0x27840cc82e705b6 0x154433085a31642) (w 0x178c2dd856d0756 0x279e52189ab050a 0xb9c0f783e910f9 0x178c2dd856d0cc2)) (q (w 0x13044d582851486 0x3a44654ae193ce 0x63411b82fd15a6 0x15444f38ae1159a) (w 0x290c4d589e105b6 0x1e611f807893cf 0x15d4570c2990f35 0x2c2e2e5879a9613))) (q (q (w 0x197c36b87db1612 0x235232fc2030592 0x1f4c4ab82990b96 0xfcc3c4865f0f32) (w 0x197e0ec84a10206 0x235656e805900be 0x95c53c806b0cbd 0x153c56e825911aa)) (q (w 0x77c26480790316 0x15b41d5825903ca 0x1e0a03cc285063a 0x13763c6878509ba) (w 0x21243cc81ff0591 0x18f414c829b0526 0x1cb20ffc1c712a2 0x1f6a32fc119021a))))))) (q (q (q (q (q (q (w 0x12c26e865f03fe 0x6bc4e18257047e 0x7bc54983670982 0x2784120819907d6) (w 0x12e1d58add04b2 0x12c0f583e91569 0xeac18e80790eca 0x168c2b6854f0aa2)) (q (w 0x178c2c485bb0b7a 0x278414282e705b6 0x279c5908a431356 0x1e60cc89888097) (w 0x12e521804b0bcd 0x25220d7c5ff0c31 0x1ca40ffc5ff08ce 0x7fc39b43e98332))) (q (q (w 0x17fc40d41ff8332 0x137623387dc87d7 0x1cf22d1c0150bdd 0x1d0a0b2c16502de) (w 0x43c3c145ef82be 0x1cc232fc65f0e4e 0x139a396c203021a 0x168a39bc4670bfe)) (q (w 0x80c3ea45a38406 0x22d424d47838f1e 0x1ffa3c6c409127e 0x1ffa46ac36b06ea) (w 0x203a1b7c36706de 0x2bc24c4c3ef0122 0xb224f3c0150bf2 0x79418e4a438232)))) (q (q (q (w 0x205600a881494f3 0x1b7255ac2a31395 0x164547465b8cb6 0xcbc3e74a8f80c6) (w 0x1c82584c3bd15e3 0x3842284b11846e 0x2c8e490823c963b 0x2c960b780850389)) (q (w 0x2792593c4ad0cf1 0x12c429149e587b2 0x12c4256867a9657 0x2c9e2588b26895b) (w 0x13b21cfc39f0a85 0x5d449345438952 0x2cb60b58602924f 0x1042520ca410c89))) (q (q (w 0x1862597c5870dfa 0x1d1c25a8b3187ae 0x220c45286f09667 0x2c9e59381f08de3) (w 0x150e2fc83e10a85 0x6641f084b50c31 0x45c3014b358bf2 0x5bc25489d8966f)) (q (w 0x2ce62fd84d7002a 0x293259dc2510361 0x166c2f24b3d8956 0x2d060cc8a08967f) (w 0x542e684ab0c31 0x2d160fe82c49687 0x6fe13281bf0595 0x2cda596c1671659))))) (q (q (q (q (w 0x7f41484b37822a 0x7f611782310402 0x13d2100c46309cd 0x31a148c60b0c8e) (w 0x197c3af44e783da 0x1d7e27d851689eb 0x1bc25a3c82704c1 0x21a42e384a902de)) (q (w 0x1bc62e3801502de 0x272a434c2c10bc5 0x128c2f242a18542 0x4ee048813a9693) (w 0x5425489391649 0x9240374b4b8bf6 0x41408583a1009e 0x25840d282f10bba))) (q (q (w 0x208c31b861b1106 0x171c00a86b70d5a 0x1d52027c15d0612 0x1f12037c7510b16) (w 0x170c3e441a58b8a 0xe86372829c8493 0x1ec22eec80f09dd 0x13ac276845907ae)) (q (w 0x182431a81708dcb 0x71c413826482e3 0x18d612782fe8c13 0xf321d0c0d30741) (w 0x25b433e47518656 0x11f449b480f8232 0x25b61f087e4904f 0x2d3625485c50bb5)))) (q (q (q (w 0x1f6a124c5c50491 0x4643c44b4f8b86 0x2d4e042870496a3 0x1c725aacab305fd) (w 0x1b9637284eb08b2 0x2d5e3a98b1b1445 0x12d43f58b191445 0x1c5a372c6e516ae)) (q (w 0x11643ee4a23920e 0x6960d287de96af 0x9243e685c90fd1 0x25e60ab89788493) (w 0x18620afc15f1275 0x11643f1493b87c2 0x2d6627684eb07c2 0x2d6e25a86d10be5))) (q (q (w 0x12a45aec3d70f4d 0x1c8a5afc4eb09de 0x2d8621d865f0226 0x43c5b1c091038d) (w 0x2d9e2e487da96cb 0x57a43cc20310f1 0x11fc21f415f8956 0x20944a489a70d32)) (q (w 0x16242518ab888ff 0x1eaa5b4c5e30bce 0xc4c17d4b6b87aa 0x18d44ea849e8627) (w 0x179417e85e70cda 0x127e52f84c10306 0x25c231ac7010c7d 0xfba266c3ef099a)))))) (q (q (q (q (q (w 0x1f1a380c3d5145a 0x1c4a4eac7e50952 0x19ea516c71f0952 0x269a5b6c4b3095e) (w 0x1f325b7c16f0b9a 0xe741234b718b8e 0x209a123c5d90bb6 0x1a4c242439d8906)) (q (w 0x120e35b86ab1046 0xe76241839d09d5 0x186445283950915 0x1f121cac4a712ea) (w 0x1c0ca448396ce 0x171c3ce4195800a 0x3e40da44858fca 0x209e2e68b708bb7))) (q (q (w 0x302328c6510595 0xa6440a4b6780e2 0x2dce51887d496e3 0x2dd60c282110015) (w 0x1f12100c3d30401 0x2de63ef8b778952 0x2dee17d828f0595 0x1f6a5bec2a90015)) (q (w 0xa244e64b7f9616 0x2e062ff87dc8513 0x7e25c1c5fb0fbd 0x5740e24b858506) (w 0x1c4459987c0970f 0x1f6402587dc9667 0x17fc2fd8b898fbe 0x254c18e4b8b8c02)))) (q (q (q (w 0x1c5a4a9c2e305be 0x2c963cd8765164a 0x1d943a68091170d 0x2af25c3c79b0f56) (w 0x1e5c3d387610122 0x1f3c51887168ec3 0x1e64518870c971b 0x1f6433587dc971f)) (q (w 0x2e462c4866b8f9e 0x254a5c9c85b03f1 0x212c1e3495383c6 0xb9c3ee484b8956) (w 0x2e1a5cbc459172b 0x7dc4fe4b878d3e 0x2e6e2ff8b889733 0x714515ca2b0ecd))) (q (q (w 0x2e7632a882304c6 0x1d825cfc5c70f35 0x17ec3f243c7878e 0x2d5c3dc4ba18c02) (w 0x1e4c048875a9747 0x1eb413b870e974b 0xac56e8776974f 0x2dc256ec6f303c6)) (q (w 0x209c42b4b718b96 0xf1e1e38742904f 0x171c3f44857957a 0x170c3cf47e98b96) (w 0xbfa3f4c7e90f46 0x2eae1168ba982ae 0x2da2592cb250f89 0x27f25b4c1f90a8a))))) (q (q (q (q (w 0x17343cf4bad8b42 0x172c3e44baf8b92 0x1c8a2e5cbaf0f2e 0x1cac39787290276) (w 0x11fc22d839c975f 0x206a1cec45b021e 0x57c3a9447f87c2 0xf5434f4bb18f96)) (q (w 0xd943d5869f96ca 0x2ed619787d09767 0x1f625d9cbb30f59 0x2ece5d9869f8d3e) (w 0x2ede39584670f61 0xd943ec83d5170d 0x215e1b28856970f 0x29a25dcc2770acd))) (q (q (w 0x119c3d04bbb83d6 0x2edc5d7813b177b 0x119c3814baf95d6 0x13b45db83d70e3a) (w 0x18940a04bbf89d6 0xa0c53c41419046 0x2f0e5dd81f89783 0x1faa5e2c0850e19)) (q (w 0xf1a5e3c73b08ce 0x1ca21e3c75b174a 0x12d43a94bbd977a 0x1d1425a87b29793) (w 0x13ac2548b189797 0x12d43a74bcd89de 0x12a45e34bcf8fca 0x2f243f54bd1977e)))) (q (q (q (w 0x2f465e88bcc9793 0x1fda5e9c9470f91 0x13ac2768bb707aa 0x1e9c044871297ab) (w 0x2f5c13b826297af 0x1f625ebc7c70e26 0x2a7c3d74bd987aa 0x2f6e3d287450f4e)) (q (w 0x1f2c3e686d10f91 0x1eb457687a88da3 0x1f2639587b10e1e 0x2dce38e8b730f7d) (w 0x6c40db843901f9 0xa0c1428a228363 0x269c437899e8873 0x2e7c4cfc10f0df6))) (q (q (w 0x2f763b283650946 0x2f741b28b9f1291 0x7ac4e24bdd8fbe 0x2f865ee8b7697bf) (w 0xd945498a230bb9 0x2a7455089a697c7 0x2f843e64be586ca 0x267a5f0c39d1292)) (q (w 0x2f824cfc9490946 0x116c5ee882706ca 0xd942a78bb297bb 0x116c4cf4bb388b6) (w 0x245c2518a0e933f 0x280c2a285890bce 0x156c22d87dd03f2 0xb6c12c82d51766)))))))) (q (q (q (q (q (q (q (w 0x1a4c4d04a0f97ba 0x245c37486e11046 0x245e08785e50b12 0x16e4551851b117d) (w 0x1abc41187fb1282 0x128c26084eb0d6e 0x22fe22d87dd122e 0xfee37d851b07f5)) (q (w 0x1f2c45887c70f86 0x283c2a88555117e 0x116c1b28bdd073a 0x7dc1fa48bf85b6) (w 0x245e39f833287eb 0x1a7e22d869f0f55 0x226453349a1922e 0xd944d0832d1133))) (q (q (w 0x96445f82db054e 0x283e5a787de9343 0x267e1b289a1133e 0x1f143ed8b790d2d) (w 0x43c22d89a1133e 0x2c8c2518908933f 0xfcc355894309d6 0x19c4a0898f0c72)) (q (w 0xa9c39082fd02ae 0xfd4572490988b6 0x1a7c551c04b1343 0x22fc4cf83651212) (w 0x30c1e484968d3f 0x51c27580330946 0x18e41e7862f0d56 0x22844a0896f0c7a)))) (q (q (q (w 0x297c17d81ef02ae 0x1524510831d05fe 0x169c4e68a0504aa 0x43c22d82db05aa) (w 0x242434f813f1546 0xf261b288bf133e 0x1a7e02583f50dd5 0x179c28485491441)) (q (w 0x55c25182ff05fa 0x1a7c24189a71292 0x22fc4cf89090792 0x43c22d836504b2) (w 0x1a7e5cf87de8793 0x2f521e4c2d70791 0x55c25181c3101a 0x2a82375c4a1092e))) (q (q (w 0x20360e381c30122 0x22fe19284331301 0xcf42878a6108f1 0x2426167845508a2) (w 0x253a45fc8bf1065 0x267e4198327086e 0x1ee420488bf0d75 0x297e16d854f09f2)) (q (w 0x171c550c3d51035 0x1e543d287bb1602 0x265423c4aa38f82 0x1144005833d00d2) (w 0xb3c1dc878d08aa 0x15fc2c184f90552 0x297c5518409133e 0xf2409f836505b6))))) (q (q (q (q (w 0x1ffc1e28496932b 0x297e2048a610df2 0x13e452f82db1319 0x26543dc84090aaa) (w 0x2f4457549958792 0x71431c86ab09de 0x55c0f58a931446 0x297e1b281b90376)) (q (w 0x2f3458c8b5f0e25 0x71431c86ab09de 0x2c1c7862102ae 0x1ff401883230ada) (w 0x115c0a9844508f2 0x1f345758b5e82a7 0xe3e5df8bd1145a 0x1d419184c70371))) (q (q (w 0x95a310c00b0696 0x8fc194854700ee 0x55c3108005067e 0xe3c35b8823038a) (w 0x2a4c057815308a6 0xd9412c831d03d6 0x208c42b40af850a 0x13ac06186b700fa)) (q (w 0x1f720a9c45706ee 0x2b3c31c86ab12e6 0x1d840b78968847f 0x2b3c11f8baf078e) (w 0x8fe413813f06ca 0x2f8c03e82831269 0x11c4118baf038e 0x131c5ea83230d6e)))) (q (q (q (w 0x2c03a8a5f0946 0x144416981030266 0x153c1b28ab7100e 0x2cea1e3c2d501fa) (w 0xef45d346218636 0x145c116832b04c2 0xc8c1d7853904ae 0x2a4c1b28a5f098e)) (q (w 0x1a2435b86551446 0x145a42bc38f0d56 0xca435a88d991b2 0x188203bc07700ea) (w 0x2a4c42b81c502ae 0x2f5435b882306ca 0x2592310ca5f0946 0xc8c310828303d6))) (q (q (w 0x1dc52f84c70756 0x15f416682cf03f2 0x153c16a80fd078e 0x8fc202840d027e) (w 0xf243dc82db07e6 0x2b5c0574077932a 0xb3416781f901fa 0x156c27c8ab705aa)) (q (w 0x1034202823f00ee 0x1ee416d813f07e6 0x1de12c89950792 0x143c2d684330899) (w 0xb544848ab70b06 0xf243dc82db027e 0x29844c040af80ee 0x2bc27c898d064a)))))) (q (q (q (q (q (w 0xf243dc82db00ee 0x2be27c8ab680ef 0x1da11fc4330b09 0x2ddc4b6407785ae) (w 0xf1e27784eb145a 0x10ce3d1816f0f99 0x2bac3fb85430e39 0x16b609f8bc708ce)) (q (w 0x6e2310c55500ed 0x1884057407580ea 0x1d1a0dcc2db059e 0x13ac388804f1776) (w 0x7e458084a91696 0x4fc3da87c10f2a 0x18862a88076809f 0x2c921e3c5ad078d))) (q (q (w 0x1adc41185ad86ca 0xf1e4ca83c70d6b 0x11c4ac837708a5 0xf9453184528f6b) (w 0x30a1f2c3c307ce 0x2c3da809700e6 0x233c1bb84788f6b 0xd0c543809d08a6)) (q (w 0x7e414183e50f6a 0xf1c05782a9059a 0x13c310855509f2 0x26541e4813f0372) (w 0x13e16d82d500ee 0x214389816f0e19 0x13a03bc1c70386 0x2c04587404f85ae)))) (q (q (q (w 0x4cc35587a50f76 0x37c0e1800b0c72 0x7e458882fd02ae 0xcb408182db122e) (w 0x144427c41b9854e 0xdde49482db0666 0xddc16d88990371 0x13c16b82a7065a)) (q (w 0xf2409f836504b2 0x6e62518938809f 0xf1e49f838b1279 0x2eec1f2cacf1291) (w 0xd94406462183f2 0x1f365bf8be48f6b 0x1c6c38e89470e3d 0x137432181c7010a))) (q (q (w 0x20365bf810306ca 0x30a3e6cbc30f99 0x206c1e783cd0046 0x2c1c6809700e6) (w 0xd940fc86210506 0x4cc3e684dd16fe 0xb5440687b90256 0x40c02783c9027e)) (q (w 0x60424c402385b6 0x1ebc1eb871a8933 0x153c2a88a7a8c43 0x27b4169800701d2) (w 0x1c744af87b08f9b 0x188424e894702ae 0x2efc27784a31632 0xe4412a80c31032))))) (q (q (q (q (w 0x1ff42a883230ada 0x115c214841508f2 0x9c360828508a6 0x140038021005e) (w 0x153c10b8ad703f2 0xb545bf87b90f9a 0x8c16d836504b2 0x8609f83c9009e)) (q (w 0x1efc58089470f79 0x251c3f040238f82 0xf545e546218fca 0x2f223dec4eb09de) (w 0x1ef627587bd0c42 0x1eca3e6c0911365 0x268a3d7c7af128e 0x27b4169800901d2))) (q (q (w 0x2036511881a8f67 0xb6c0108b7f09ba 0x1eca42bc365009e 0x1ece4f682d301ca) (w 0x2f543de84671791 0xb540fc8bbb1032 0x2dfc09f82db06ca 0x155442b8021009e)) (q (w 0x205c1f0825c90af 0x13743ee86211036 0x13c5bf82db06ca 0x12d448548998042) (w 0x1fec40b85b900de 0x13ac5e486210df6 0x2eec40c84dd00df 0x215c44c82d503f2)))) (q (q (q (w 0xd9416d802116fe 0xd4419b4021809e 0x12743a986810976 0x1f2c0ab815d14b6) (w 0x4ec0e283bd0216 0x1aac4118689038e 0x1f34277837d0d6e 0x1f8c3d8809107aa)) (q (w 0xbc46f43378f42 0x1f62340c6d313da 0x209442387171052 0x8616b80208f9b) (w 0x1f9c3d885c31539 0x1a8440b48198fd6 0x6440054857953a 0x4ac42b824905fa))) (q (q (w 0x206416780230266 0x206616d813f0206 0xf5c5e48bbb0e39 0x215e3d8881b1292) (w 0x2445498bbb1795 0x93c17f8157038a 0x20941e786410ada 0xd9442b83eb1292)) (q (w 0x8c0fc8ad7050a 0x4fc1b2881905aa 0x842a782db0792 0xfae2a8804f141e) (w 0x1e9404883d50bb9 0xa7c19645dd8f76 0xbf44bc87bc853f 0xb5416781f91776))))))) (q (q (q (q (q (q (w 0xb6c1b2810317c6 0xcb6027802107d6 0x275c40cc5bf0a2d 0xb3411b800b068a) (w 0x215e17e82ff054a 0x208c44cc1c502ae 0x2a4c51184ef0d6e 0x233e1b2802309f6)) (q (w 0x22623d7c7af0f61 0x1adc41187af0122 0x7e44678bbb0f7a 0x13ec19682d50046) (w 0x13c01082db06ca 0x861f5813f0792 0x1f8a011c1cf0a95 0x1554010432d8c42))) (q (q (w 0x1c6412e880a8043 0x1ba3dec71d103a 0x211c16a81f91776 0xcb244cc2db104a) (w 0x1b8444c87bd1052 0x206c4128811108e 0xfac0108a0f05b6 0xcb2010c04f06ca)) (q (w 0x156a027c7af07aa 0xb5c010432d84b2 0xfae16d84dc8043 0xd0422940218042) (w 0x71c0dc85e68683 0x1ec40fc80910a8a 0x162440b41b98096 0x40c0dc82cf0b02)))) (q (q (q (w 0x6e62a8873f0542 0x22c41678a7d0f71 0x2b220dcc73f0372 0x1514142856d106a) (w 0x1efc0fc8ad7106b 0x20d40fc48998096 0x12c56b873f0542 0x2da444c48358a9e)) (q (w 0x1cfc150854f0372 0x6520dcc36505ae 0x179c150c1ab0922 0x2c11e86610a8a) (w 0xbec17e86d300ce 0x1cfc0dc82a71286 0x23720dcc2590a9e 0xfd40fc48999022))) (q (q (w 0x233e16a82d70096 0x13741e480210372 0x30a0dcc0210096 0x194478891106de) (w 0x160c141807300d2 0x7e437583c7089a 0x29f4204850f133a 0x1b22141c1030aaa)) (q (w 0x1aac27584ef16d6 0x7e45dd87b50c72 0x5bc3d343c797c6 0x71c0e18091174a) (w 0x40c1e347b586ca 0xb3c2ee8be30506 0xb542aa83650206 0x11e2141c2d705b6))))) (q (q (q (q (w 0x11541b4850f1392 0x55c5ce436988a2 0x2a4c27780750d6e 0x1d61b28a2303de) (w 0x2e1c3d384ab0e89 0x95403a8bbb02a6 0x1d642d85e70636 0x13242758bbb0d69)) (q (w 0xc8c0fc80750946 0x2c41b84790ffa 0x155416981fb0422 0x101407e840905ae) (w 0xb6c1b4840d05aa 0xca419e88d880eb 0x2bfc2f285e3075e 0x101403a82cd0afa))) (q (q (w 0xb6c14187b906d2 0x840dc83c9027e 0x54e52289fc80eb 0x1f0a141c64300ed) (w 0x2ec2166c74b02be 0xa0c0fc8bbb102e 0x16243dc8a7d1162 0xb5c16784f90b02)) (q (w 0xd9408182d505b6 0xcb21e3c0750792 0x1ad603a832d8372 0x2366228890d08a9) (w 0x1ff41918393121d 0x141a18a5108f2 0x2376169891d0687 0x27f45dd86430b59)))) (q (q (q (w 0x2bfc10288b106ca 0x272446c840911ba 0xb6c35a84f90f72 0x4fc12c8075078e) (w 0xfac01081b90792 0x27dc28c889880eb 0xf1e12c844b088e 0x1b6a224c4491031)) (q (w 0x113419e800b00d2 0x2dfc1e386eb0892 0x13f409f833709f6 0x1ed219bc1030bba) (w 0xb4419b85cb0c86 0x1774099812b05b6 0x6e401083c906ca 0x4ae2aa810300ea))) (q (q (w 0x7dc2a6842b0bd1 0x2bfc15881cf082a 0x128c4a442d181d2 0x16a41e3c5e5066f) (w 0x1eca224cb7f0806 0x112622484550a2a 0xb4c41b88fb078d 0x1a8a168cb7f05a2)) (q (w 0xb4422888d911f6 0x1ee416a82db0892 0x6e41e4813f06ca 0xfac095802100ea) (w 0x234a168c32d0257 0x217c24d844b088e 0x269c0a381570066 0xcb641286310206)))))) (q (q (q (q (q (w 0x83647d820d0b51 0x6d2196c32d0bca 0xfec16643c783d6 0xf1c4a48bb10d92) (w 0x514141815701da 0x128c4128631134e 0x8345a440ed9292 0x128c19680ed0206)) (q (w 0x1ee440d8949079e 0xb5c29982d516fe 0xb4416d84dd05b6 0xf241b280750256) (w 0x236203ac1b90042 0x1e94108800b0dbe 0x71408180911252 0x13ac35b88230386))) (q (q (w 0x2b142f389e10946 0xbf403381571496 0x2a076c721054e 0x115c5808a1713ea) (w 0x156c52580ed13c2 0xbf4033813f04b2 0x2a076c721054e 0x1b4c2f3831d0542)) (q (w 0x8f44a1824f0496 0x19c076855509f2 0x964153872105fa 0x1d40dc83c906ca) (w 0x22d42f240ed8042 0xb3c45087b9041a 0x152412782fb05fe 0xa7c16d89cd0b4e)))) (q (q (q (w 0x1d40dc83c904b2 0x863b280ed0042 0xa3203ac4f90665 0x24ec38e40ed84a6) (w 0x15a2095c7e31792 0x4fe28d83e104ee 0x2afa0dcc2d90e65 0x28ba141cb8d08b2)) (q (w 0x25743a442a184ee 0x2ccc3d242cd92c2 0xb4640886ab0dca 0x206c3de83e1179d) (w 0xcb640886e11292 0x1eec3a38b350f81 0x16bc19684590e22 0x8601081b88793))) (q (q (w 0x2b3c34f8b011291 0x2c6425a8b1a87d7 0x13764a4881b0893 0x2efc5e384b515d1) (w 0x137640886ab09ba 0x145638283e10e9d 0x14ce3ca8b8f0f25 0x16b640d89770a29)) (q (w 0x11fe38f847f0fc9 0x2c0434f85ad8b5a 0x119c09f87028b97 0x4ac3fa87f70c2e) (w 0x1fa42d6412b8bea 0xfae18883ea8bbb 0x15022f4c0931515 0x249c00546a3825a))))) (q (q (q (q (w 0x1ad60f281730d46 0x1b4e527813103ad 0x840ef81730015 0x75402c81b08dd7) (w 0xb5438fc17500b3 0x1d1e0ef817305b2 0x209c40886ab071d 0x23cc16d82d90622)) (q (w 0x4b40ef81d302f2 0x1bae01087470dd6 0x2be16d854f015d 0x1e6c3a3c0150b59) (w 0xb6458086eb0d3e 0xb3c057874985b6 0x8fa057c0210262 0x8fe22a88d90a26))) (q (q (w 0x153c10b8b7d05a5 0x144e05782d704b2 0x285c169823f1239 0x1d2400582a9081a) (w 0xb6c16c82590a26 0x15441684513815e 0x154429947b38d3e 0x12d427586ab0d12)) (q (w 0x1ecc00a87a30e86 0x1bac16d8b010a9e 0x295c3ef47b385b2 0x1ed635688830e9a) (w 0x1aec2048551117d 0x1ff422947c189f2 0x101429d856d07c6 0x2b5c53d838f0f6a)))) (q (q (q (w 0xc6c16c8551159e 0x1f0405782d70d3e 0x1bac16d87b30a9e 0xf8c1f487a087c7) (w 0x3ac2a787c1159e 0xb6c010869f0f66 0x1e321f1c2d90dd6 0x19c47b43e98316)) (q (w 0x14ec0fc8a8f1062 0xfa4567838f0f6a 0x1d2434f879b0aaa 0xb5c16d82d50042) (w 0x2bc18d82d90dd6 0x1d1a3d9c3e30a26 0xc2440a4747904e 0x55c3a38bc715d2))) (q (q (w 0x209c2ad80a51062 0x2be400a85cb07d2 0x1ecc10b82d3051e 0x964057851307c6) (w 0x1bac16b82db0042 0x15f428b40af85b2 0xd141dc85bf0613 0xb4c2a7874913ea)) (w 0x84057812d0422 0x14cc37b86e487c7 0xb4616880150f2a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(10,516155),(14,7969714103204348854407),(16,824245601818099759),(17,41875712504042078918774585983604277394),(21,102816552321087),(29,1188999232510689289),(30,62870636635062723996123271),(37,16980582641),(39,5111781311528573947084709135261758),(42,6774557567550973927755008600244294),(44,445706777042293249384404631691),(46,515043812207750698914360205454),(55,3925274200778222785618671109422068906238607422),(58,9298276039463301243063),(59,5801308944721869864794707848323094),(60,34760011924705551545983001),(61,16913465473),(79,932333094467453073),(87,41875610953327546263291956884797112367),(88,963870386419859607),(91,47193273152861101766175329465078546449),(100,70427603630808318149271692),(101,82209907568657337390530567),(108,121508115734677),(117,14429708351),(118,8855504605810728960144),(128,1094495120404332698),(132,36271648864101102147436584),(141,986376289995923603),(147,9150675058121249792105),(149,23021416407075629472389603268188637383586249949231),(155,1540278906819895321),(157,10551947481162623344671),(159,111225898316026437949579281),(160,71946372038738822674740844661039046670),(166,1253439),(169,139104597442737),(175,316941063171522066429069467670),(178,711654509138894875),(184,27202970889757340920266758),(185,824246703410618515),(189,842270998262947987),(190,1094495670428213395),(202,981871590655615111),(203,981886983952629915),(204,95),(209,85837127803408787347546131),(210,16913219707),(211,136354877808745),(215,4501550541223263600702),(216,54407565547911714012545164),(220,1499160),(223,51513710277886982325783510540131491867),(224,255042247670909128711262617617),(231,614091407541384104182428123282),(232,1080963976731164735),(240,87421443252359),(248,222104838832168),(250,5111783788315420822729688700616904),(254,2176963526717933445159),(255,73145620446389155417260094),(256,106390195037557475152355401),(258,1139544860774793372),(260,9298249001915302977622),(262,9150688575523980214422),(263,16174735520),(266,64684246689392452439261318),(268,55012618834602977764950150),(269,12765561280205473407007),(272,100067437764751),(277,1121529913046163637),(287,41210997066859969724536624171474682006),(290,7464233779847732961745848897241160),(291,63140926257734657715737494368144728136),(292,138554707230843),(302,9298248963432396005392),(303,91277699689437103546294314),(307,65289927304997658451706002),(309,3357703783266551832602),(310,11745362063),(312,6715326496793754263686),(321,4665310774261289150147209143640111),(324,9335169527057609007276),(328,459421591307386920),(331,6383294111765882896523),(335,102816619602094),(336,38689795660254836148264977),(358,86446239585475346231975958),(360,2810231493342489911348285965640936794371113007),(377,842259452384067718),(378,316949525762822738037245820954),(388,73450803871286449283686566),(391,6899906539067949793422),(392,1523775),(393,102816284000428),(400,25995004526041467670028294),(406,2810231495336859307087409217684894826191585342),(409,9298276039463032807607),(411,8154037408408443486270),(416,1040450275608486038),(417,614084153875772442266758742151),(423,139104395952301),(432,16174530623),(434,10603716655),(436,626472622245376595656147402902),(439,1094495120404390089),(443,1135040709310996630),(444,12550750355),(449,3099404326940615180298),(455,7140032177226632345236223594332254),(458,38690127656610516640972826),(462,38689094625429389993828377),(463,4575283473772280610860),(464,34456525915544701768908806),(476,1040449725516931207),(480,5132024100098759596887591351304328),(483,990878240020267153),(484,2810223328227543341907939354631956431211577406),(497,41875611064743057305074198532043030575),(498,623987672012961334665381871678),(501,5111781304274059708667197798744158),(502,959381633421082768),(503,193521630543951),(504,1695846),(506,1139547061408899245),(509,316949526759176625790766481470),(510,14352084853336527945734),(511,34457559077345613054541842),(537,9298140900131283918875),(538,3449191),(540,113261577347153),(548,9298086840444423741521),(551,7933045819780329840790),(564,136903762043084),(565,119311441690777),(570,136354006220952),(571,102815075917978),(575,5111761474865130360489609150529598),(577,16242131067),(578,1135039059975954544),(585,121509726740635),(588,8117553796212875042955),(591,9335169514413695025309),(598,224308761436232),(603,37480131907821365445066780),(605,121510733349021),(607,1040450275608092807),(613,138553297944732),(614,508966138500841551),(621,4612231017758202241049),(622,41875712414885005511735492244379779134),(627,7674638252319962153096),(632,4464621029226627923985),(633,5111761493000788762842897069506698),(634,7896026205551489368087),(644,842273747646120104),(650,1080949682140225564),(657,36573880323514957748928556),(664,1121530462063894697),(666,6715398552734161813527),(667,74962293209714411527602344),(672,720663361621205127),(673,12987070839973661597713),(690,111225898316026438285582384),(696,14905523218638552064018),(718,37783396492988639789695036),(721,11437499296285878313007),(723,1139547061408858292),(725,1288077325875011598),(726,5111761478492498133158253889781822),(728,544999332760977471),(741,343045836792483502997163347672658973802558),(749,8117382631936224346265),(750,41875590804616373364339869560620122174),(752,9335174031209609765079),(756,986376289995858059),(759,6862891406993494630427),(761,1585329197415915537),(762,1909596618937319486),(769,213856219643910),(770,111830250549877308759097394),(771,216055242899462),(772,232751467470038633439092195342),(773,213308745809960),(774,220457719136328),(775,222652312666118),(776,224851335921670),(777,224853617901608),(778,544999332760911897),(779,3481969),(780,4722915973707405590590),(781,3547451),(782,9298249016208954138736),(784,623994928666900496128685047870),(785,3481873),(786,3547409),(789,3318037),(791,3449113),(792,3514649),(793,3547417),(794,10589007621191241433136),(795,3547421),(796,3383583),(797,2842911),(800,3514655),(801,1292603469987561534),(802,1945625415956283454),(803,3187043),(804,788217906391629963),(807,3350827),(808,153521189446292954884379688974),(809,1364661064025489470),(810,3547439),(811,3186995),(812,7933036814230610911367),(813,3055923),(814,2892087),(815,963870386016215063),(816,16174653600),(819,3547447),(820,2580767),(821,13873068568094002118772),(822,136355885244595),(823,3187015),(824,3099395317538511470598),(825,3219787),(826,118207567044679),(827,11544101017),(828,222656742391880),(829,224306009833544),(830,1288077325875011610),(832,599232500034174211926862971030),(833,4169378540207890579470),(834,4612172455569883889693),(835,68725584363582),(836,3383631),(837,3514703),(839,4501514511326464565310),(841,3383639),(842,34760011924706101771681818),(843,316947410142773538019747749910),(844,3514711),(846,3099395317540793450536),(847,16912957563),(848,9298248997517256466510),(849,824246703410520199),(850,3514715),(851,120410080764051),(852,38690127629586719383674911),(857,1099011914909311159),(858,100615985537169),(860,102266595106962),(861,1099011914909573335),(862,1094495120471548039),(863,1841989291971141638),(864,118211594215559),(865,3481959),(867,1040450275608510665),(868,1080983767806247005),(869,85222285721734),(870,15089576277628300705802),(872,874061839212789247239357399103),(873,7932924198398517723281),(875,3416435),(876,1080963977804906559),(877,1139531116342476954),(879,14161502355),(881,12081045679),(885,623978001602659214098403409967),(886,316949224343168704206558650393),(888,69292378558581835830655951012748550175),(889,100067236364351),(890,972895731106177177),(891,2892111),(892,133605831188693),(893,1891582220427837502),(894,133605831123122),(895,1562819447629791294),(896,4722875446808317386800),(900,819750799357239312),(911,54407565556920562534727819),(912,133603213631658),(914,102815075917963),(918,69518842685763405895426071),(923,12987052815129657344025),(927,1974499),(932,5111761496023472291782644940390447),(936,936862535503691847),(939,316949525762957863620400627738),(943,1089998668676251814),(944,47524322924691855586526016938040606767),(950,130306826453197),(951,8965923859824256737326),(952,98967926169768),(953,981884786002575423),(956,12081045675),(957,73146911988722732079726738),(958,5679292589441001790777809206067207),(961,9150620988537844391975),(966,1094495120403939478),(983,623996742129799690439604420670),(986,874061835818074874543929524283),(990,62478827583202574600534130421159043088),(992,76171477315289413983101143),(996,614090803521155593102628208718),(998,72540862415698807654907966),(1012,138554706968699),(1014,1504246261309063238),(1015,1504264403250921542),(1016,14832836817),(1017,91276186993368266130579473),(1018,1117019161626460249),(1019,1117024659184681049),(1020,12550815771),(1021,3449209),(1022,1117012018828288152),(1023,1094495120471548102),(1024,157788039708697),(1025,26599578080276728162492430),(1026,3088737),(1027,12282396844),(1028,4722911482202540408912),(1029,13872496542763753201752),(1030,594273483849931506411249532990),(1031,3210012722242284412954),(1032,1860057023036244030),(1033,316949223900415307494430392345),(1035,38690127778221451616387134),(1037,4722915973707137155134),(1038,1080990364070625361),(1039,1080950781651853342),(1040,116562259992721),(1041,3547423),(1042,1927611017446801470),(1043,138553096355963),(1044,1585329197550338065),(1045,968386083359498375),(1046,968389380350853254),(1047,1094477525801844870),(1048,968374535870169230),(1049,138555110105300),(1050,76473524293730838120824982),(1051,1040450275608158358),(1052,1288059732078305294),(1053,102266796662930),(1054,139104596893867),(1055,1139547611231568050),(1056,842269347921674374),(1057,968361891486474387),(1058,968361891486441614),(1059,3514721),(1060,3449143),(1061,316941063171486037632050503694),(1062,102266796490815),(1063,842259452384133254),(1064,102814874558598),(1065,3383643),(1066,316949525762957863620803444810),(1067,4868350301486792497886334425448598),(1068,15906218144),(1069,139102986281120),(1070,1409177),(1072,3481903),(1073,932332543839166598),(1074,1080950777423978526),(1075,3383607),(1076,16980476085),(1077,2810167),(1078,1292567181607092246),(1079,3449175),(1080,2810143),(1081,28413003779752412666126362),(1082,119861331779735),(1083,2547999),(1084,2596450517770307569268298883653646),(1085,11745468576),(1086,139103053766856),(1087,1117010367546597430),(1088,2892119),(1089,3416445),(1090,96217066512527),(1091,932347937941610635),(1092,11879702681),(1093,12617969311018801094687),(1094,213310893555784),(1095,12081004697),(1096,842261101920067731),(1097,102815008776326),(1098,788217356300238987),(1099,842269348257251467),(1100,38690127778214854546620478),(1101,986402131471908998),(1102,1139547611231699122),(1103,986406526632845459),(1104,9335169527059689398427),(1105,316941063208415564475314782222),(1106,3416411),(1107,1139547611231748312),(1108,136350046101534),(1109,136351656714294),(1110,12081029280),(1111,4464634540575400067152),(1112,14631256187),(1113,990912328639307915),(1114,995413729243398294),(1115,13208413754460270542886),(1116,963870386017198219),(1117,136354877939814),(1118,28411527860064937010446350),(1120,38690127656594570635034638),(1121,16644964481),(1122,102816619602090),(1123,136351657074840),(1124,1089973926376145066),(1125,986403780940742794),(1126,8080642281020750913695),(1127,139104463233207),(1128,8486484158686758821927),(1130,1094502817254269129),(1131,12549775403),(1132,9150553451042148909206),(1133,113810124980367),(1134,337598327712547443980676676842466565095574),(1136,1089992620221554834),(1137,118208171532426),(1138,12550840474),(1139,693273021171880193123770572810),(1140,8486470663288824971407),(1141,13872528070710057959509),(1142,206716307144729),(1143,1135028616293875868),(1145,932333094467453063),(1146,114852675792889672658419741),(1148,1139531116342493384),(1150,3394597274164025352214),(1151,139102986346675),(1152,16980344949),(1153,16979501149),(1154,968387732693991562),(1155,131955220422673),(1157,9298276032309361516649),(1161,968389382498336903),(1162,1103514961828012178),(1164,9187577558973267247304),(1165,15385134060407697850418),(1167,1080963428049485968),(1168,1859759),(1169,134156727500975),(1170,1116992775226917016),(1171,720663362090967179),(1172,1094477526070509718),(1173,1094495120471548054),(1174,95669055742095),(1175,1585334694974251033),(1176,118211594494102),(1177,6715398548333900587023),(1178,8154384215269987958920),(1179,37177715971965069641859094),(1184,10551929457416385806361),(1186,12282372271),(1187,4612231017210527285310),(1188,4722915973707405656126),(1189,1040450275608510671),(1190,562999986703908926),(1191,990912328639299788),(1192,3468235611326772330510),(1193,16174538905),(1194,120409074057375),(1195,11437499273745889943574),(1196,13355909257),(1197,4722762847470978908182),(1198,1288079525166702614),(1199,38688873210443563975000081),(1200,10551960980964509982742),(1201,4464621029226762076185),(1203,1040449725517127830),(1204,38690127647603318124593178),(1205,4722762843622621134918),(1207,38688873214947163602370582),(1208,1657386792527921231),(1209,12987084355170590228505),(1210,1873567821918355518),(1211,38690238463177398470295581),(1213,38690127656594572245876758),(1214,118761685926023),(1215,15975159621249294188566),(1216,8486475169637500305608),(1217,981886983818403975),(1218,37481017459623294560436276),(1219,38689094629933541055152150),(1220,279802862029813613933942267926),(1221,38689020824942297481789462),(1222,9298276039463033012434),(1223,316939249635191670297866747929),(1224,34457706651298202730954770),(1225,3246982779830578323470),(1227,11437373172956055093279),(1228,133055739748507),(1229,8154424767462272884882),(1231,9298276040562074861774),(1232,9335169527061702697128),(1234,1715941833081323608),(1235,38690127656594570635067414),(1236,16711581868),(1237,2039980),(1238,824246153117778054),(1239,31133086873890827478229014),(1240,139102919499930),(1242,36573216146140614382264334),(1243,37783101318056363772248104),(1244,118761684885527),(1245,8855261411430850986128),(1246,12549775387),(1247,118211594018951),(1248,139103053611165),(1249,8929206035155875692742),(1250,16174547089),(1251,968386083359547545),(1252,1139544311555875029),(1253,1139544311555596466),(1254,9335169527061635563692),(1255,116008611299462),(1256,9335169528711037714604),(1257,83022926962826),(1258,1135039062123348061),(1259,1040450275608019079),(1260,316941063208379525779469582358),(1261,1950157049103310870),(1262,118207768879242),(1263,1085495067505197165),(1264,139104933011692),(1265,1089988771796639931),(1266,13577380167729594302541),(1267,1909594969065898043),(1268,516120),(1269,15237587128864620396603),(1271,8929264565456209174663),(1272,827009236169668783868652159055),(1273,6774859662702258768415708425093199),(1276,7674638247921580048399),(1277,4722758340022389432345),(1278,139104597442732),(1279,986403230916870298),(1280,133603213631642),(1281,139104597450925),(1282,9335169527061635563697),(1283,102814673199251),(1284,4169450601101067157521),(1285,986399382491603098),(1286,8929206035155875651785),(1287,16913416315),(1288,995415378108162204),(1289,508966138500808783),(1290,10738671761),(1291,1094493471136735379),(1292,1094493471136465043),(1293,10551947485560669921311),(1294,11812462749),(1295,104877783118695159373676558),(1296,131957301805227),(1297,131955220938833),(1298,10603716663),(1299,1040449725315375251),(1300,84628054112583101765001223),(1301,8855148803289835233310),(1302,1135026962529230864),(1303,38689795660254836148273169),(1304,12322888959833657434129),(1305,1950092727203282982),(1306,299615645461891783585207672854),(1307,1094477524124123270),(1308,824246703410593939),(1309,3468235611326772355086),(1310,139104530170037),(1311,16174710961),(1312,316949525762822738587605614618),(1313,11437373172956054994975),(1315,120406858768467),(1316,97318457401482),(1317,130307631440010),(1318,104575551798932480008347677),(1319,87420973490319),(1320,972895730300936330),(1321,716156463526068362),(1322,9150404803113427607606),(1324,37783396483989687744757812),(1325,1842004685268148230),(1326,819734302455095350),(1330,981904030141407378),(1331,9298276039463032750258),(1332,11611144337),(1333,133603213394067),(1334,4908875494824631247585896018624655),(1335,12215107647),(1336,98416425255046),(1337,8966135548799832473746),(1338,599232499111764944048062873743),(1339,130304208887976),(1340,11812462737),(1342,1094498968963571890),(1343,1094498968963571893),(1344,73450582456316567458594962),(1345,9335038906177552973978),(1346,1049465171377447046),(1348,968376734960574611),(1350,1040449725651321031),(1352,1035947225669755014),(1353,927828394320977935),(1354,316949525762822735836947357710),(1355,1094495120404078731),(1356,720663362090942603),(1357,102816082665619),(1358,316949525762899300879977144342),(1359,34759975017706604103704602),(1360,38690127742180559566790718),(1362,12987084357369613451293),(1363,3468379729264902397966),(1364,3357667750071486357530),(1365,16979435613),(1366,12215238719),(1367,36574249208860685067870234),(1368,8486430115490425069607),(1369,842272098110234792),(1370,1139544311555645621),(1372,4722911482202540441688),(1373,11677458487),(1374,708167594684214037983493611534),(1376,995415378779332754),(1377,139104596877450),(1378,139102516502666),(1379,824250002012627091),(1380,139104060317896),(1381,12550840490),(1382,120409073991839),(1383,138553096110173),(1384,968383331963191431),(1385,1089973926375932050),(1386,601703846640862854327546560650),(1387,9150634525731381903510),(1388,510085402036187522577743298694),(1389,4169450597800854544401),(1390,100067236323391),(1391,7490215850328657715346),(1392,102262299353139),(1393,842272647798948011),(1394,12282331304),(1395,4422015949713788319180681694666766),(1396,1116978479696125980),(1397,1117012564556595289),(1398,4464621029226761625617),(1399,1499308),(1400,126449676312647),(1401,73148055835466941607329927),(1402,968370137823658119),(1403,1135009371282956318),(1404,614090803521065521110080798778),(1405,9150404799260976144438),(1406,136349643120727),(1408,136353804386393),(1409,8597218685024632193230),(1410,14362542169),(1411,7932942225441410891910),(1412,100953791863481641579700238),(1413,12483256435),(1414,842269347921715334),(1416,1094477526070567051),(1417,64987511229527029246443655),(1418,6715340009789041811510),(1419,13909421561055091032093),(1421,927827294809628700),(1422,972895731106341011),(1423,9298194954321929101383),(1424,1974318),(1427,4612104892778641981480),(1428,981863889845329936),(1429,309521583701668588630869180460),(1430,1751932692720738310),(1431,8966135553199758000274),(1432,38690127656611066531004433),(1434,4612235519708495061009),(1435,1751930493697449994),(1436,4612095889977903407126),(1438,12765570287405265018909),(1439,139104933011676),(1440,508966137426739217),(1441,4722789871267766296605),(1442,11437260579116744564777),(1443,10588710347877613125646),(1446,14020102025498824761404),(1448,100061396852759),(1449,5756032695184325312527),(1450,842272098110210202),(1451,16643727447),(1452,871584749912737488353924669457),(1453,309521584070648503351145373713),(1454,981897974504890385),(1456,6715326495140123959319),(1457,86441664446150301964296214),(1458,708130115438087748311943733273),(1459,62870046285209169762017416),(1462,224306613780509),(1463,38689094625415645897154582),(1464,38689869402176441069002778),(1465,827018908129916254040988704815),(1466,69822365989278953912885386),(1468,16913219677),(1469,93698650868063353616777238),(1471,16241868923),(1472,2031745),(1473,2064513),(1474,98967926145169),(1476,8322482288),(1477,129),(1478,12323460948322952011823),(1480,13873068570843453112448),(1481,1139531664084762784),(1482,1253496),(1483,10268385367),(1484,139104597442741),(1485,8658059376),(1488,16913399937),(1489,16644751449),(1492,12550750235),(1493,12549709851),(1494,1139544312495120556),(1498,8855473044873370263623),(1499,1117005967486820430),(1500,111225898279994890608042001),(1501,11611119761),(1502,1116994972370542650),(1503,871584748658467005222938722396),(1504,11611136145),(1506,6862837345655286128655),(1508,1135043456009175133),(1513,599228870083524056006584369214),(1514,871584749913088801013112750172),(1515,6125881977415719326687508350492710),(1516,16106790991),(1517,4908882930625964778946045627850778),(1519,16174522513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014634,get4 s2014634 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014634 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c3fe89df0f69 0x2b442298455080a 0x2b5c567819b071e 0x1a7c2a882d10f82) (w 0x267a1c7c007000a 0xfa620486bb1226 0x764289c0a90ab5 0x172c27c83e90336)) (q (w 0xf8c1c78af9002a 0x2bc0028007025a 0xb6401082590636 0x2be37582d705b6) (w 0x2a1c7c54f0e91 0xf8e03080ad144e 0xf8c0038ad50771 0x4c40e981d700c2))) (q (q (w 0x1bac0108259071e 0x1544168438f815e 0x85c56342d18d3e 0x1840cd4217800e) (w 0x1f041dcc1d303ae 0x1bac16d82d10262 0xb5c057838f042e 0x26fa168c2590042)) (q (w 0x66c00583e98812 0x4c40e981d700c2 0xb4457c80150b96 0x1bac057838f042e) (w 0xb6c16c802104b2 0x61c51c40af85ae 0x79435185e90016 0x3141b980468337)))) (q (q (q (w 0x66c1f540bf817e 0xb6401080af0d6a 0x8fc563419b85b6 0x1b4c154840d142e) (w 0xb6c16c819b0262 0x66e01080af03ca 0x75402d8b85017d 0x85c11fc00b0126)) (q (w 0x2bc0f286a30336 0xb6416a802104b2 0x162c26d40af85ae 0x1e8c3cf87a10e86) (w 0x13720cdc0150e52 0x77c0cd87e90aaa 0x8416c82db015e 0xdce2a884dc85a3))) (q (q (w 0x1fa401081df0336 0xe3e16c82db015e 0xb441c7812b0bb9 0xb6401081df0336) (w 0x4ae05787e905b6 0x4c40e983e303ad 0xe3e095820e85a3 0xfae0b9871f0015)) (q (w 0xe3c1f5819b0bb9 0x9644f782d11602 0xb6c16c82d50042 0x75a168c12b015e) (w 0x136e098821714ea 0xfac09688f31019 0xe3c57c80150b96 0x4ac16884db1602))))) (q (q (q (q (w 0xb6416a802104b2 0x2bc3f482d705b6 0x4b60f289c48257 0xfaa168c0210256) (w 0xf921c7c1e50d46 0x7943f48a39030e 0xb54095838f0336 0xb6c16c8b010042)) (q (w 0x794351823f015e 0x8416a82d70256 0x13c451418785b2 0x114419584570f5e) (w 0x136c0738a2708aa 0x75c44f807d159e 0x61c09886d303a6 0x794168838f0336))) (q (q (w 0xb6c16b80af0256 0x8412c82d505b2 0x1cfc16d8a66809f 0x7e2057c2a7053e) (w 0x2940ec412b846e 0x8fe1d28492830f 0x2d82168c3650edd 0x54177438f8586)) (q (w 0xbc600a82f085df 0x25821d2c4d11679 0x12c1fa43e589ae 0x7760ee892687d7) (w 0x27921fac01513d5 0x17ec47a44938bf2 0x15962fe85648a67 0x8022a1c4d10a85)))) (q (q (q (w 0x17f409f42018bfe 0x1761b3805c827f 0x2a9a2dfc0151579 0xc5c40745cb89c2) (w 0x137e26f8b648bbb 0x21e2270c4e110e5 0x5417a46b5862a 0x1b962ff880885eb)) (q (w 0x28ba26bc4d713b1 0x136458446eb8c02 0x1c7e26a898889b3 0x2a720afc4d102bd) (w 0x5452044e389c6 0x134e2698b588e7f 0x194234bc4d10d2d 0x13444254651862a))) (q (q (w 0x6fe18c81be8e8f 0x2112268c4d10de1 0xc5c52146f183c6 0x1dbe00a89568e93) (w 0x8023cac3151689 0xc5c4cb420189aa 0x1e7e2fd8b4c89ab 0x137a380c6010e01)) (q (w 0xc6438f44df8632 0x138e18c84e28e3f 0xbf2268c5fb09a1 0x8402781cb059e) (w 0x1ece5b987b08f5f 0x1126277844909d5 0x1f0a1f6c32507d9 0x232c35084d91462)))))) (q (q (q (q (q (w 0x15b41e783ed0826 0x16e4104825d0a32 0x1a243fd87b30b6e 0x112412786ab0d5e) (w 0xa940318551125a 0x76417e82ff00fa 0x2c040f281df0a9e 0x96402780af05b6)) (q (w 0xc6c3d7802103c6 0x16c45c6820887db 0x15445678bdb0f66 0x13ac35586891292) (w 0x55c0c68249159e 0x7940ef854f07da 0x13c05782db1602 0x92601081e304b2))) (q (q (w 0x77c16d80eb06e5 0x2bc50781e303ca 0x13c12482590042 0x29b40eb40af841e) (w 0xdda124ca8903a6 0xdce15382fd0396 0x1c5a1bbc3e10f79 0x2d6c3ed43ed87c2)) (q (w 0x1f643ee874d0fbe 0x2c0450785ad0e2e 0x78c0f281df0827 0x8402780af06e6) (w 0x24c4d6437385b6 0x224c35181d503a6 0x94414644498d46 0x5dc0b981b1063a)))) (q (q (q (w 0x104c16c82d505ae 0xb6416d80af04b2 0x1124010804f06e6 0x5ce1b9804f0042) (w 0x2bbc390824b0639 0x5ce027837302e6 0x7340c68af3160d 0x144c005428d8262)) (q (w 0x24b403182a510ae 0x20c409882ff05fa 0xdce12c84fb00c7 0xb4c17b84f303f1) (w 0x6240c2828d039e 0x77c0988373031a 0xb5416b81e303ca 0x13c01082db0636))) (q (q (w 0x13c1248173015e 0x2be01081730262 0x2c4403a8b7505f9 0xa9c4948aef05b6) (w 0x13c0b98131015e 0x94c144404f8042 0x1c1203ac29f0b4e 0x1c72057c7130956)) (q (w 0x1c6c3888713155e 0x1eec54f874e82e7 0x5ca0e7c7e10f8e 0x2b6c38987050956) (w 0xf845944173839e 0x252440d86c90a2a 0x55c2a2848302e6 0xbec56682ff0a12))))) (q (q (q (q (w 0x169c580853b14ee 0x78c16b82d505b6 0x13c01081df03ca 0xc7416d807482e7) (w 0x1d6027825902e6 0x1c3413b851b0dd5 0x5ce3ce87990f42 0x288c2aa8b910bc9)) (q (w 0x1bec40d84a30ff6 0x13c5bf83111292 0x78c58081e500ea 0xb5c4d042498042) (w 0x2e4a124c04f0492 0x2dfc18889490946 0xb5c16a82d91602 0x1d61248075009e))) (q (q (w 0x92640d85551445 0xa8203ac2db00e9 0x1c5c3ec87cf0a36 0x543e642898fba) (w 0x2bb43e7417382e6 0x1f7438b87d90e66 0x1c5c5dc87d8851b 0x1b942c485e30a76)) (q (w 0x13bc35886170fba 0x79414685551446 0x840f18b01009e 0x1eac1eb8282853f) (w 0x15443ee87b90e2e 0xa7c01081e50a9e 0x1c94524428385b6 0x192a14fc721063a)))) (q (q (q (w 0x81c11883850ce6 0x98c13083990662 0x282404483bb077a 0x1eac15082770a4e) (w 0x11ec3cd87170fb2 0x206c45887dd0f72 0x1aac32a86890622 0x155451184ef0d6e)) (q (w 0xa7c161828909fa 0x96401080750506 0x1d416c8b0080eb 0x81e2b5831c80eb) (w 0xb5403a8661100d 0x2f0440340758506 0xb5401080750463 0x266445a407585b6))) (q (q (w 0x13ec2f283af00c6 0xb54098820d0b4e 0x8441a1855a80c7 0x2b140c681850016) (w 0x24a439082fd00ce 0x78c0988063054e 0x2dfc0f2817280c7 0x84027807500c6)) (q (w 0x259c56c417384b2 0xac400480e501d2 0x5cc0758248841b 0x1d40318b7f03ca) (w 0x5ce12c8021009e 0x27bc106883705a5 0x115c22984510d02 0x79416a813102e6))))))) (q (q (q (q (q (q (w 0x84027807500c6 0x15ec102417384b2 0x272446c840911ba 0x77c09884f90ab6) (w 0x5cc12c802103c6 0x1d32106c04f00ea 0xb4c0fd8bd7074a 0x195442982050cda)) (q (w 0x13bc00a86b70d56 0x10242028a230f36 0x8341b4855507e6 0x78c0f281df0262) (w 0x5cc12c802100c6 0xe92106c04f00ea 0x10244588aeb0dfe 0x2ef4228801507e6))) (q (q (w 0x5cc106845715d2 0x4c4027825900c6 0x840f181df00ea 0x233c16b883480c7) (w 0x1d4010813100c6 0x26ea031c2db009e 0x2a2418e8253149e 0x136a0b9c2d50b4e)) (q (w 0x8c41f1420d85ae 0xb540b9820d13de 0x5ce09881d303ae 0x15ec2f180ed0639) (w 0x2c4df802705a6 0x74c0eb8061149e 0x85a013c2d70262 0x5cc013840d06d2)))) (q (q (q (w 0x83c16c82d70262 0x13c03a806305b6 0x29da010c2590042 0x9e2d382ff05ae) (w 0x126c24b82a915bd 0xde4427404f8b0e 0xa940bd406385fe 0x22644a3890a80eb)) (q (w 0x1c843b8831c81db 0xa94005417385aa 0x28c0e680a705f2 0xcb2051c235061e) (w 0xc6c57280a30622 0x283c010877705ae 0x78c58081df03ca 0x82434484d882f7))) (q (q (w 0x73c1ea86ab0da2 0x25245ed84eb0b62 0x2c15282f902ae 0x1f405080950136) (w 0x2b3c5078235061e 0x7fc0768620812b 0x2c0450780950622 0x43c34b4095959e)) (q (w 0x1efc3b487390f96 0x7bc57280950fce 0x25616c8b01159e 0x13c43eb858b0fa5) (w 0x3b62d8825d0c3a 0x16e4485858b024d 0xf8435786e50ff6 0x3b451689d51052))))) (q (q (q (q (w 0x11fc3438bd281db 0x23f2076ca0f01da 0xfe408786870952 0x1fac3b487390f96) (w 0x7ac07687e70f7e 0xc6c16c8b01012a 0x843bb82d702f6 0x28e05181f8812b)) (q (w 0x283c0f783c90336 0x2be40c18b5481db 0x1b841bb417b802a 0x5ec408881b0c42) (w 0x3b65808a0f01da 0x8d454d8885061d 0x5ee16c819b15ca 0x5ec40886ab00dd))) (q (q (w 0xb5450780ed03d6 0x1be16c8b010636 0x60c005809b03dd 0x2b3418782ff0322) (w 0xdda076c2351536 0x206c3708bc903d6 0x1e8400a83f51292 0x1f9c3f181f901da)) (q (w 0xc6c16c8b0100de 0x1ddc16b809505aa 0x1ddc2ab8a0f0042 0x84590406f8042) (w 0xc72037c06f012b 0x1bc3bb817b928a 0x2484199406f8042 0x2c5c3a1419b8eee)))) (q (q (q (w 0x2be428d81eb0b72 0x1e843d1879d0f32 0x20740f5874a839f 0x146c485881b12ee) (w 0x25220ffcb011132 0x164c2c882411656 0x7fc3f287d103f2 0x7fe5808899102e)) (q (w 0x20a45e481eb0e39 0x1aac0ff87e31292 0x2c040e780151022 0x1a7c16a82d905ae) (w 0x155c03780210336 0x1ec2037c0210eee 0x66e40d83d50ab2 0x843bb806f02f5))) (q (q (w 0x843bb406f812a 0x141400d8320839f 0x1f4413b87148037 0xb5c18d80a283ff) (w 0x5dc26e40a385aa 0x75c0e986d30156 0x4c407580a31512 0x28e50781cf00de)) (q (w 0x60c167802304ad 0x1d417f82fb0352 0x8e11a831d03de 0xd2c23c80ed1385) (w 0x95c2a58323064e 0x8c05080bd0136 0xc740fc8235061e 0x1bc4a282d705aa)))))) (q (q (q (q (q (w 0x13e419980a3039e 0x119c1fd402385b2 0x1a7c3cd8733002a 0x1f643e782d90046) (w 0x102424b40238fba 0x1d6363832880df 0x8c050c557039d 0xb545024023812a)) (q (w 0x9a446240a3863a 0x73418740ab940a 0xb5c2d3802714ee 0x1f2a05ec31b05aa) (w 0x1b9434487bf09b2 0x179427785890d56 0x7bc0d587c91446 0x2c04005809b01da))) (q (q (w 0x1564030807d1536 0x7e40138a77061e 0xb5416c82d70b4e 0x73c01180bd0636) (w 0xb3c45088e8817b 0x9c53b82fb061e 0x2ac16a82d70b4e 0x2f405140278ab2)) (q (w 0x9e01181cf004e 0x13e44e58235100d 0x154c01382a70e42 0xa32011c023039e) (w 0xb5445682d903ca 0x11643dd4027839e 0xf544ad40a38fc6 0x6e2055c7ab065e)))) (q (q (q (w 0x1d943e780ab021e 0x15645d187d90f72 0x1e4a013c027039e 0x1e644b183d50ab2) (w 0x5416c87290f42 0x1a72055c1cf0046 0x149c093858f0b1a 0x7e41208899102e)) (q (w 0x252440d839b07ba 0xb5c055819b05aa 0x163c29140ab839e 0x90444c881711d6) (w 0x206c370839b15ca 0x1e741fa80151292 0x2ac3f187d10fc2 0x2ae01182d716fe))) (q (q (w 0x66c55083fb0f51 0x8c0e785590622 0x7ac0f2804e817b 0x13bc2758a230946) (w 0x16242d986e7108e 0x1f3c20486bb0a36 0x8c05e87dd1162 0x2ac2ac802709f2)) (q (w 0x73c0bd87d9039e 0x8c23381b88047 0x8e05080950fba 0x1e7a013c3cf0ea1) (w 0x282a027c4a9134a 0xce454140958302 0x2ae0bb84768143 0x12741f984a3130d))))) (q (q (q (q (w 0x10142c140bd8942 0x43e260849a81db 0x1c4a093c4ab0e95 0x39c2c3417b96ba) (w 0x62c0c3419b81ca 0x3b62cf80ec830f 0x6a64a7838b092d 0x24620dcc38f09e9)) (q (w 0x43be41cf83ea 0x7d609785408003 0x762104c1291431 0x47c479420d9172) (w 0x85e54687fe841f 0x8c621584370b09 0x3f2124c3670899 0xafc07f40dd81ba))) (q (q (w 0x17dc3f240fd82aa 0x9422940ff8bfa 0x17e43f140298052 0x5bc24442578bee) (w 0x97631d82598332 0x9a60cc8bb71291 0xa0e0cc8b310e2d 0x26a2134c01504d2)) (q (w 0x21c41c42899776 0xc8c19284c6851b 0x5d401480ac853f 0x76c09081d303ae) (w 0x209c03d8268815b 0x198405689ab05d6 0x128c096855303be 0x194c13240ad8996)))) (q (q (q (w 0x1d92096c1990406 0x97409d40ad815a 0x154c4c0877707e6 0xbac41384a30f56) (w 0x2b6056854f053e 0x7ac2b682e70191 0xec41d783ab0516 0x2b605687c48193)) (q (w 0x27c209dc2590ec9 0x1cdc39986f10242 0x1a2c3ec87dd07aa 0x5412b8825108e) (w 0x24411941db8332 0x34432782f50392 0xc1c1ff867b01ae 0x134422f838106fe))) (q (q (w 0x8040b7821b04b2 0x1f643ee87650d1e 0x229442387ab03b6 0x25d441288230c36) (w 0x542b7843b0c8a 0x66412b82eb104e 0x76e3e280ad0946 0x1ae2100c40d0559)) (q (w 0x142c2e0421b81c2 0x26aa12cc4370df2 0x9a62ad825d90f6 0x6c40ba84bf0015) (w 0x96426383b105ce 0x132c17081df0412 0x2b426581df04d2 0x14342bf41b183b6)))))))) (q (q (q (q (q (q (q (w 0x43459c42598b82 0x1f64399878907aa 0x9a617387ab0eca 0x9a2150c10d0e3d) (w 0x6c40ed80ad05b6 0x16041708200815b 0x11320d8c2db0afe 0x2b43e241db84b2)) (q (w 0x3fc3f540ad8fbe 0x96600a833681ff 0x2b42fd8457104e 0xa22056c19905d6) (w 0xa843b2426985c2 0xa263ec87330f12 0x1f7a150c87b111d 0x29343a640ad815a))) (q (q (w 0x4c453942a58332 0xa92154c20908a2 0x66400a8975114a 0xac619f882a854b) (w 0xbac45880151021 0x25cc39942bf8332 0x66441288470fba 0x66457589488587)) (q (w 0x1e9c1d28744859f 0x29cc070858685a7 0x22c409d42d588a2 0x13e416a42d985d6) (w 0xfcc2288075024a 0x22944238bd505b2 0x22c400a8975104a 0x1314251819905d6)))) (q (q (q (w 0x2582092c0ad0986 0x1d143ae83ff01a2 0x16fc3b240d18332 0xd6c20c80d1076e) (w 0x122c27684eb072a 0x2294320884705b2 0x22c400a8975104a 0x3460cc816505d6)) (q (w 0x5960cc886d0385 0x1d7217cc3231421 0x17fc321430790ca 0xbac00a87cb0ec2) (w 0x15bc068430f8332 0x34617588b1061e 0xc3e27c89c90409 0xaa218dc0ad0a9e))) (q (q (w 0x812154c44d0a1e 0xc3c17582a90856 0x128c21d80d08553 0x2604100892281a3) (w 0xaa406887770aae 0x2e6417588c30046 0x3460cc80ad0636 0x15fc03ac07509f1)) (q (w 0x342100c3250646 0x77c10340d185f2 0x1a9416c87c4840f 0xbac4588015104a) (w 0x81c5cd82a98332 0xfcc2e784a30aba 0x2b42f189c10402 0x2874092420181a2))))) (q (q (q (q (w 0x80406888c302a6 0x1ec2068c7c5015a 0x8a42b641258bfe 0x81e51f82018a6e) (w 0x3442d085df1592 0xb4a16cc2f9015a 0xb4e0cc80150dfe 0xc3e1dc81211249)) (q (w 0x8c18781e30585 0x22c400a84a31186 0xb6406885a105d6 0x8260cc80ad0412) (w 0x19043b283e50e99 0x230c0cc8015104a 0xbac45884510206 0xa9646182a4861f))) (q (q (w 0x1aac15283ef0f8d 0xc3c1f982d3057e 0xbac45884a31186 0xb52104c20905b2) (w 0x17f43b3407580ea 0x6b40aa42a58ed2 0x4844e381d306da 0x270426281df124a)) (q (w 0x6b62ff87ca82ab 0xfcc0aa8b810551 0x167c17584a300ea 0x2b410484c50b42) (w 0xa142b6407581a2 0x2c0c1b381f902ab 0x287a154c54f089a 0x66400a813b02de)))) (q (q (q (w 0x24415483f3035a 0x20d408181311152 0x4942a982d70eee 0x270403a80231186) (w 0x3442ef85a10412 0x2b417584a31162 0x7a415040758332 0xca4215844c81a3)) (q (w 0x13e41d7852d0a1a 0x166c2e081b113c2 0x1d605682eb00ea 0x962098c54502a9) (w 0x66403a85cd08ae 0x81209dc7c51702 0x4ec2cd80750862 0x11b405689c1015a))) (q (q (w 0x1aca03ac0750276 0x95c07f40ad9066 0x1c54101870a81ff 0x5561518ab28277) (w 0xbf20d6cb1d04cd 0x24a20aac2ff02aa 0xbca099c2110266 0x6c63908a0100ce)) (q (w 0x2aa104c0750f35 0x2eac13040ab83be 0x17d445288610912 0xd843bb8a9312ea) (w 0x80413a828b0156 0x1ec26383ab075e 0x1be44c683f3053e 0x128c104854f09f2)))))) (q (q (q (q (q (w 0x6642658553034a 0x1e0454a872a80f7 0x2a4c14181990eba 0x2ac1b087771706) (w 0x32417381a50946 0x13e437c879b098e 0x1ec03a85530a9e 0x1f1403d82db0996)) (q (w 0x694271876480f7 0xbfc0bf882e8193 0x2f641de420185f6 0x4cc0d842118332) (w 0x1cd40868b6284af 0x9660cc878b0ece 0x28dc17f88e50255 0x4ae18e822510a2))) (q (q (w 0x128c09581e90585 0x6c405586f301fe 0x69403d85570f36 0x322095c4cb00ea) (w 0x32607f89d70206 0x48c22a83f30ead 0x55c064843108f2 0x1eac1a2829f01fe)) (q (w 0x3260cc84a3034a 0xc740d8c1e905d1 0x8f415181f30496 0x1406482ff05fa) (w 0x1e6c09986f30eee 0x155c3cd80ab00ea 0x4ac03a807b0996 0x6ac12e40c98f8a)))) (q (q (q (w 0x1eaa095c2e502aa 0x1ddc17384a30512 0x4ac12b81338156 0x132c03a80c90f36) (w 0x5dc57a40c980f6 0x55417182c28257 0x25d4452848902ae 0x3fc27c833314de)) (q (w 0x6fc3c042578332 0x4b43c4425d9562 0xa3c12e80910f9e 0x55c17f82fd045a) (w 0x229442488610912 0x1ddc4ba86fb0bea 0x95c0568a6f0eca 0x1d4251879b0156))) (q (q (w 0x1ec07f81a50996 0x13e437c898d07e6 0x2b63e281990192 0x55407fc1ab0639) (w 0x4ca0aac2e50dc6 0x1e6c115815505b6 0x13e403d84cb00ea 0x260203ac0ad0192)) (q (w 0x1e2a03dc42b0862 0x2d8a056c7d10406 0x161a064c19910da 0x4340644133835a) (w 0x1f3c4b1873282ab 0x1f641ea822b8332 0x1ccc101815484af 0x1f220aac7650f9e))))) (q (q (q (q (w 0x95c3ee425d8332 0x2ad449281e504ba 0x9b437842579242 0x2a12bc25703c6) (w 0xbec17e8239032a 0xc72136c40d0af6 0x260423c86e302a2 0x2ad4102825704da)) (q (w 0x155c2a9892100f6 0x27f212bc0750412 0x18543994283918e 0x24940f28a230fba) (w 0x128c14185890b42 0xc2417d42898a9e 0x92c29c8345137e 0x88442e82e30016))) (q (q (w 0x1bc4448831d0e4a 0x8242a7828903c6 0xebc103422180ea 0x156c55a84c90756) (w 0x1ee03a84f900f6 0x1f6404883d50e8d 0x1eac3e2874d0eca 0x1ec2a782211186)) (q (w 0x81e10482570eee 0x886141826d0265 0x1d5a103c2f9040d 0x1cb416242578332) (w 0x145a136c19912a2 0x6b409a83750d82 0xbf42bc857b06d2 0x168449281ab14d6)))) (q (q (q (w 0xa262a7833d0506 0xc7442e824b0401 0x131414481e90562 0xef2100c9c10156) (w 0x199c344826d14ba 0x1d945df86b70d56 0x9b60cc8a930f56 0xcac13681551155)) (q (w 0x2b0c002813508a6 0xa3c27c81330af6 0x4ce2a987770f56 0x20e413284ff0f0d) (w 0x195441187fb0b72 0x1adc35787dd0e66 0x2a4c3b2826d177e 0x17fc39c41558332))) (q (q (w 0x55445488ab1476 0x1ddc549813308ae 0x8b453581eb0aa6 0x6ac17e828f05fe) (w 0x80427c8ab5124a 0x1d410482070156 0x1b92099c1990946 0x6b422b87dd1446)) (q (w 0x4cc14185890af6 0x24940d581eb05fa 0x80427c8ab50156 0x6641048075040e) (w 0x217412580628267 0x4cc0f482b1063a 0x82410384c51382 0x664276406380ea))))))) (q (q (q (q (q (q (w 0x11e407582208267 0x154c49089c905f2 0x2ab403a820900c6 0x536031814d00c6) (w 0x18c0a680ab14dd 0x10ac0ed40638412 0x11a417c82051232 0x166c02585e3075e)) (q (w 0xbfa0a6c07500c6 0xb8453b815301fe 0x11a429885c10a5e 0x53426289e11382) (w 0x1d410480630b36 0x154c17c807a80c7 0x82401188c30a9e 0x5ca03ac19900c6))) (q (q (w 0xbf416b80750356 0xb6c1048063054e 0x66455c406380c6 0x1ee0cc81c280eb) (w 0x10f207fc199038d 0x664277414d8332 0x5ce0cc84ea82ab 0x7220d6c1990389)) (q (w 0x66441441c38332 0x71e0cc8488838b 0x13a20e4c199090d 0x66422041db8332) (w 0x81e0cc84428403 0x1232104c199087d 0x6641dd42218332 0x9b60cc83bc84cb)))) (q (q (q (w 0x22f2144c1991181 0x6644a8428b8332 0xa860cc8948853f 0x2042154c19912f5) (w 0x66440b42b18332 0xb0e0cc8644857f 0x25d2169c1990df5 0x66441242d78332)) (q (w 0xbce0cc85f485b3 0xbd2184c1990dd9 0x6644d342f58332 0xc6e0cc89f2861f) (w 0x206a02ac19900a9 0x66445743218332 0xcc60cc86e4865b 0x1672199c1990c31))) (q (q (w 0x6640d743378332 0xd0e0cc89e6835f 0x1ad21a5c1991685 0x66439f435b8332) (w 0x5060cc814086d3 0x28ea1b9c1990739 0x6645b843758332 0xe160cc83fa86ef)) (q (w 0x1822010c1990041 0x664166438f8332 0x1de0cc8076859b 0x25da1cac1991549) (w 0x66401143998332 0x13e0cc804e8047 0x2dba1cec1991541 0x6645b143b78332))))) (q (q (q (q (w 0x2f60cc80bc8773 0x7e20ccc19910a9 0x1a641004225844a 0x197c0dc87588777) (w 0x12602480308373 0x1d721dec2030ca1 0xf263d287810b96 0x1edc3b185cb0f0d)) (q (w 0x1c8c2e5872687bb 0x1ec4ae85ee87c7 0xfee17088c887eb 0xb941fd82e11565) (w 0xffe04280fe87f7 0x19ea038c0710365 0x4ca0d9c46108ca 0x2ea209c3d1094e))) (q (q (w 0x5740d6441987c2 0x10fe5a380fe887b 0x110631c86ab02a9 0x110e20d80d50ce1) (w 0x109621280cd0ce1 0x1ea224c6f70265 0x3360828145019a 0x70c236c8230585)) (q (w 0x11e604b8b6688ef 0xa7223fc0190885 0x74a243c5990cb6 0x9dc3f9448983c6) (w 0xf32245c1bd06ca 0xfe412b423f847e 0x5742ee448d8b92 0xcbc3ea44c38532)))) (q (q (q (w 0x88631d8220898f 0x132e34688230359 0x1ea268cacb1191 0xfcc0ab820910e2) (w 0x13661d3876d093a 0x136e004806b0ef5 0x6b2265c4cb04c9 0xfe40e344dd810a)) (q (w 0xbc633482f089d3 0xb3616683f50f2d 0x2f21fac4a30265 0x185c17944eb88b6) (w 0x13b634c820685e7 0x5ca277c91b05ad 0x24b410644f18952 0x3a4157420d847a))) (q (q (w 0x13d61f0813289e7 0x92c12989e109a1 0x13ee1ea815489a3 0xf8427a8aab0acd) (w 0x141629d85e289ff 0x27f415e89a91399 0x16944fe4509846a 0x21a42d3450d83ee)) (q (w 0x148e5718aca8a27 0xbf42c3819b1335 0x124407384108a4f 0x7dc189452f8856) (w 0x102415745318546 0x1de418e45398816 0x17ec25a83328a83 0xcbc1dd82d88a97)))))) (q (q (q (q (q (w 0xf6c1ef888c8ad7 0x125c56f849a87b7 0xc2c186860a87bf 0x16164bf82c28adb) (w 0x28aa17ac29905e9 0x1954411826101fe 0x804435876e84c3 0xf8431a81ac8b1b)) (q (w 0x1b7c4654599810a 0x281a2cec009031e 0x21414540df81be 0x127447784a08b5b) (w 0x16ce30087668b63 0x21bc1508a470411 0x93411e45bf85a6 0xfe43e245c98186))) (q (q (w 0x10522bac4830aea 0x1cc05f45cd885a 0x116c1504073800a 0x1d62ff8074817f) (w 0x289423b45ef8b12 0x44c1004477837a 0x15643d545f588b6 0x822fccabb0bef)) (q (w 0x863bb8aad0bda 0x8a2fcc5f90f11 0x18562f6860985b6 0x185453745f98bf2) (w 0xaf615e89fc8c2b 0x232230cc59b02a5 0xfec289461d83ee 0x288430e854c8c43)))) (q (q (q (w 0xbfc28482fc8c6b 0x190e22c81728c77 0x8fa304c5eb0c11 0x27619d809d1042) (w 0x1ccc3dc833f089d 0x1e24081810d0232 0xbf4279849a8677 0xb942a989cc867f)) (q (w 0x29dc19f8191047a 0xb042f388c9049e 0x182450784830bca 0x177c56142c196fe) (w 0xb045bf8191067f 0xc4c3108a0f0906 0x283c5bf860905f6 0x23940fb82b9089f))) (q (q (w 0x211c49742b996fe 0x1ccc45a86650f72 0x1ddc10182e7058a 0x15442aa863b0f9e) (w 0x3a41c8833f0b4e 0xabc07080090d4e 0x1e242f882fd051e 0x120c16084bd0946)) (q (w 0xae430488c9141e 0x2743d540e996fe 0x144c17383d503de 0xfac12784d70fb2) (w 0x1d94005844f0676 0x6340c8899905ee 0x15040748157031e 0x12e426082b91192))))) (q (q (q (q (w 0xb0425184bd10fa 0x120c2f885eb0c12 0x1cca04ecb7f141e 0x17a400540e985c6) (w 0x7461b081d08573 0x14c2160c59b0afd 0x17ec1ca433b8aa6 0xe5618c83b8867f)) (q (w 0x13d212fc31504bd 0x17ec27843b98c02 0x10f600a843c889f 0x17e225ec60109f5) (w 0x17ec02744d79326 0x6a645981a8809f 0x17e2039c1f300e5 0x28d42fc44f1935e))) (q (q (w 0xe3e18c838e89e7 0xeda03bc31900ed 0xc5c0b24015802a 0xc6618c843e82cb) (w 0x148a1dbc06909b5 0x17ec1cc443f83ee 0x7460e882588733 0x149a064c3170191)) (q (w 0xd9413042318462 0x98613b859884b3 0x181226cc3af09b1 0x17f41c244db8b86) (w 0x4b618a812c870b 0xe7227ac8c30cd5 0x1804130439d8c02 0x11541a284f884c3)))) (q (q (q (w 0x1ee4081840914fa 0x2742f8867d00f6 0xb9c582833e89f7 0x13ec31c86ab0876) (w 0x55c0c8818f0016 0x1a7c0c187df0e9a 0x2d5c19f4513834a 0x1aac3ef874d0a26)) (q (w 0x60c0ab84fb0c72 0x6940c8818f0016 0x1aac19f45138d3e 0xbf434f45238c72) (w 0x18243c485130a4f 0x13ec22b85228a27 0x63c3a6800b0d7a 0x149c0ab81910306))) (q (q (w 0x1ee40d287890d3e 0x1f7c04e86090a26 0x13ee2f585b6831f 0x1d92289c1e303a9) (w 0x1a7c0d2818f12aa 0x149e4908b2e831f 0xadc21380cf090d 0x44c27d8145058e)) (q (w 0x199c319845d0be2 0x121e34986e10d36 0x27421d81850a4d 0x231a0c2c2fd031a) (w 0x8f4293c24f13c2 0x6140c7809d05f6 0x14c617e81890c12 0x16662c1852f0bc9))))))))) (q (q (q (q (q (q (q (q (w 0x14c629881e30639 0x14c40c2824b0625 0x19e42b8418585f6 0x170e59f809c8a63) (w 0x33c29845df831e 0x514163842306ba 0x177c3ee83090b72 0x5cc0aa84a30736)) (q (w 0x18cc33386ab0dc2 0x17ac09b869b0d26 0x18243c481130be2 0x33c4c8430988b6) (w 0x51416385f506b2 0x18cc3338693028e 0xe6c20d86e90dc2 0x162419880750b6e))) (q (q (w 0x17c42f587dd0b06 0x22c423d809d0ade 0x116c30487890226 0xfcc41f835987e6) (w 0xc260c7809d0612 0x21642f14185830a 0xb7c03a81f90b12 0x78c0c784a305c6)) (q (w 0x1ccc17387dd08b2 0x216c42e441b830a 0x1ccc0f1818f0836 0x146c4094185830a) (w 0x135228dc2030837 0x1a6c24382ed0cce 0x17ac1ac888b131e 0x173c04e856f0be2)))) (q (q (q (w 0x1d943048789031e 0x54a176c5af030a 0x198418e84a30bde 0xbb4399885d10b6) (w 0x186418e4153831e 0x54a176c09d0096 0x63c17687dd08b2 0x124424780bc82a7)) (q (w 0x2742f585830bca 0x2e62176c459031e 0x150418985a10502 0x54c17d831d0496) (w 0xbf20a9c18f013a 0x116403a43598b32 0x1624298c7dd090f 0xd64251859b0b33))) (q (q (w 0x17a60c7809d0876 0x13e42f48a4b0bcd 0x63c17d82fd00ce 0xd1c05880308bd3) (w 0x1534191885d044e 0x154c2ac826f0416 0x93c53b8a4b0626 0x8c40cd85e70016)) (q (w 0x19c0c286090bd2 0xd642d082fb05fa 0x82e04e818f0876 0x1f74243858905d9) (w 0x1e240c287650232 0x82c45884a30c12 0x124424784ea85db 0x166c17385830e66))))) (q (q (q (q (w 0x46404e85eb05da 0x18243c481850eca 0xbb6105818f1162 0x22c433e81570935) (w 0x18f43fd85b6891f 0x123e22c85eb091e 0xf6a184c20b0611 0x55404084af0c06)) (q (w 0x208c35585ab02e6 0x56c0ac869b0d26 0x4642f589370412 0x160c2c4848e8103) (w 0x1c5c3a6808107e6 0xc2439981ed03d2 0x1e240a9809d08b2 0x1f740c287650c12))) (q (q (w 0x20610582ed0bbe 0xca42f283af13c1 0x253a0a9c59b0a5a 0xe2c36541598aaa) (w 0xcf410b86db11f2 0x1af43ff845109f2 0x63c076840914fa 0x56e04e80810f72)) (q (w 0x61616f81e90a81 0x24b42a08661123d 0x1bc40f181e1014e 0x21720f0c185032a) (w 0x259c03185e7049e 0x2c206819b09f2 0x2043dc89dd03c2 0xbec17e8067013a)))) (q (q (q (w 0x20020f0c18f1162 0x4342c1807b0b12 0x224c0058765081a 0x27404087b90be2) (w 0xbf403386090f12 0x78439988b105f6 0x1c5c233895e8417 0x17ac3b2819503d6)) (q (w 0x241c11541958be2 0x7942a987170fb2 0x15643d58557032a 0x1ccc17e824f0626) (w 0xbec2a0820b03c2 0x17942f385a11162 0x231c189855900c6 0x63c04e88b103c2))) (q (q (w 0x16bc30480810f72 0x5641d385e6832b 0x1d2037c40900de 0x115c2c4806f0946) (w 0x29f40ad858309f2 0x1ee40c781950812 0x1f72037c09d0102 0x1ee40c78409107e)) (q (w 0x8120acc09d0102 0x229c2348b3f098a 0x22742cd84f902a6 0x3b403781590fba) (w 0x27404087b9031e 0x3b645887f900df 0x128c22b807502b1 0x56c03781570936)))))) (q (q (q (q (q (w 0x3b420485830b12 0x1be04e80810f72 0x8e3ee85ff0045 0x1d638e85fd0e31) (w 0x8a076c5470a6d 0x1b5c2ba402385b6 0x65c02d81ba82b3 0x2404198415b833a)) (q (w 0x1f643d5846707aa 0x161a0c7c7330fba 0x6b20cac40d0556 0x64301419788da) (w 0x6ee011884c833b 0x3220f0c4410359 0x56c0da40c9821a 0x82e197814c82b7))) (q (q (w 0x13ea10bc20307e1 0xaae0d286e11202 0x69416dc57b0bc9 0x2c32176c48300de) (w 0xe5403d877702ae 0x23b439986f50eca 0x199443386410dc2 0xce43d5897d0be2)) (q (w 0xcf427c857f0b12 0x11341b588a70fba 0x22c40d284510206 0x17c416383098906) (w 0x40c1538789051e 0x22c403782ed08a2 0x143c27c43db8906 0x11341ed83291392)))) (q (q (q (w 0xbb624181a505da 0x1e242ad82170eed 0x22c4241806f054e 0x1b0c45b87ce87b7) (w 0x1ddc10b82cb0cc6 0xa3c2f889810ab2 0x114408182a70f12 0x22c4037844d0656)) (q (w 0x23b407443f18906 0x2cfc3ee88670dc2 0x6942f285890906 0x11440fc8103058e) (w 0x17942f3857b0a92 0x69414785f105da 0x1bc15387890546 0x252a074c8b10906))) (q (q (w 0x178a176c4f90afa 0x15ec19c8329075e 0xb2c081845108a6 0xa9c3c4828f0be2) (w 0x18c17689c91162 0x120c0d2806f01d2 0x15ec1f887dc881b 0xc8c1d785e313c2)) (q (w 0x15443ec855500de 0x69424180e900c6 0x1ec5108ba887e3 0x15ec3b281030bc6) (w 0xce418480ab08a6 0x17c41f883290992 0x1bc17689c91162 0x3a40318551034a))))) (q (q (q (q (w 0x103433286410906 0x85c2ac877685db 0x1e24074806305da 0x22c4241806f054e) (w 0x85e0a8818e81d3 0x1794371859b063a 0x22c403782a3034a 0x154c241806301d2)) (q (w 0x216c112831c85db 0x63c2a787ce844b 0x1ddc10180e902a2 0x22c4153878905da) (w 0x694031806f167e 0x1bc15182250906 0x120c03181a51162 0x15642a883da82a3))) (q (q (w 0x1ba20a8c1510aaa 0x1f742c4880b1466 0x6942f88b3f0bca 0x1bc1538789051e) (w 0x5ca0c7c8b10906 0x17ac1628665108e 0xa9c3c4828f0be2 0x128c458848300de)) (q (w 0x63e3e787d9031e 0x18c59f82170449 0xa8c0d2818f0aaa 0x115c24188b100de) (w 0xaaa0c7c15101d2 0x12c3ee82c510ce 0xa9c3c4828f0be2 0x18c0a880e908ae)))) (q (q (q (w 0x1bc0d2818f0aa2 0x12820a8c4831162 0x2520c7c49d11c2 0xcac2834095871a) (w 0x80c03e8561079a 0x4b61e7812d04be 0x85e332832b0775 0x1a7a112cbb50f59)) (q (w 0x21f4458425f8096 0x1e1c0898730854f 0x1e22105c20b0412 0x1a4c09b82c58046) (w 0x22d2176c92f0d56 0x86c17687b90812 0xa9c191806f0946 0x1c5a176c09d1162))) (q (q (w 0x1d9413b83099782 0x1ddc1ea84df0ace 0x17ac2aa85570f56 0x185c04e89e10a76) (w 0x24bc35b86b11046 0xb0445a84f90f72 0x1ccc10d82ed07e6 0x97c2a687d90946)) (q (w 0x278403782a70646 0x13e4160421b813a 0x229c156852d081e 0x143410d847105ba) (w 0xa9c12f88b100de 0x1d5210dc69f013a 0x170a12fc7430b8e 0x1ec210dc69f0436))))))) (q (q (q (q (q (q (w 0x159c1ea87a90aca 0x9bc17f42a78bd6 0xbb60fd875e85bb 0x13ba1ddc0231249) (w 0xf6e1fc848d137a 0x3d419a866f0c4d 0x51c20f82b50072 0x18f406b862f028a)) (q (w 0xe622e80ff136a 0x18f4009862f028d 0x4341ba80ff0072 0x6c281401388ba) (w 0x2c6c255817a8037 0x150201cc2a10642 0x35e17e82ff0546 0x5ee04e82a300dd))) (q (q (w 0xf84355833f0fc9 0x57421e81e10c72 0x2cdc30f41e1810a 0xec0d68741009a) (w 0x8c20c80b904c6 0x188c43081410c82 0x21414482d90586 0x97c13b83430642)) (q (w 0x1d3c28a873d0eaa 0xee1758365016a 0x118c22f8243073d 0x1fac130848b0772) (w 0xb6410d85c7090a 0x18e432088610d56 0x57421e81e10c7e 0x1d9a026c2eb010a)))) (q (q (q (w 0x1343b58af7166a 0x2e8417583650076 0x1d942ee87888077 0x20ec17f81570f72) (w 0xd7c212404d851e 0x5061eb83208173 0x17220f0c2f30ad1 0x56416b42439492)) (q (w 0x2143b341598906 0xdcc381425f8e32 0x98638887130e0e 0x1ce43e583730ed1) (w 0x48424442638f7e 0x9261248980856b 0x1ca179c1df1531 0x7c2039c09303ca))) (q (q (w 0x147428f867b0b2a 0x116c08988fc8127 0x7640ef898283e3 0x210a1a1c12f03ae) (w 0x3cc338436583be 0x51c0a4807f020e 0x401b85290176 0x78c0758b04806f)) (q (w 0x185401183110056 0x180c0888a2880ff 0x3540b1819c8177 0x2aa44b586830332) (w 0xff2088c5f90bda 0x149410885970106 0x157420e867b06ae 0x68405d40838dba))))) (q (q (q (q (w 0xe04041826b02c2 0x182c309811106fe 0x1764186830b043a 0x17b42e286851682) (w 0x17e41da855d1446 0x18cc3c489e900fe 0x220c35586890d6e 0x1c5c3a685f30d5a)) (q (w 0xac0ef8acf03ca 0x173c30a80230622 0xd4065408388f6 0x164c1b1852a806b) (w 0x3c402781490126 0x1844362860b0ada 0x13e30386030c1e 0x50c1fb8363136d))) (q (q (w 0x3bc08381c70616 0x1fc2e281610346 0x18dc319878913d2 0x17cc35588530d6e) (w 0x2b3c0f287170e9a 0x8c188802b03be 0x20c23d85cf0c2a 0xe040b18aa88127)) (q (w 0x24c02740bb8bf2 0x14f429f863300fe 0x1894041855f006a 0x11ec56785f30d6e) (w 0x1d3405d89e90e2e 0x7942ae8a2303be 0x173c30a85f9076a 0xdc01183110056)))) (q (q (q (w 0x18cc041853d0abe 0x1c5c2f986b70c4a 0x77c56787890e9a 0x7942ae8a2308f6) (w 0xc4401585f9076a 0x1fc2e786150046 0x3c405b403593d2 0x41c301860b0ada)) (q (w 0x18cc31b800111ce 0x1adc29f853d04f2 0x17cc50980bb0e02 0xd43c4874d0e2e) (w 0x157451189e900fe 0x2b3c0f285f9076a 0x8c188802b03be 0x623d85cf0c2a))) (q (q (w 0x8401ac5530fb1 0x116419f40018002 0x13e0c182fc806f 0xd0a03fc32b05d9) (w 0x4341ca40838152 0x12941e9867a8127 0x104c0d982a10642 0x80205bc2d9108e)) (q (w 0x99205dc32f08b2 0x126c1be84a30892 0xfd424b40cb8942 0x132c31c837d0d56) (w 0x32e0658157035a 0xe441d483a30185 0x41e1ea854a81df 0x44639d80010e5d)))))) (q (q (q (q (q (w 0x2a0a1c09d0585 0x129c44640e781ce 0x29f43ed4149894a 0x1ce4025873482c3) (w 0x7820b1c5ff0c02 0x58c39d41998c02 0x1aac27f419d8bf6 0x120c27441a18d9e)) (q (w 0x1aac0c688530e5e 0x1c0c3ed83b903de 0x27444fe41a382ae 0x2bec0e0870a8367) (w 0xf2404d876506ea 0x20bc0dc83e307ba 0x55c0e68061051e 0x1f413782dd05f6))) (q (q (w 0x26e2ab85590f72 0xc42a68323068d 0x66c118800b0bce 0x13cc40141c185ee) (w 0xdd457d878f0f16 0x6e43dc83e307ba 0x1c2c0438780838f 0x1a64580820083c3)) (q (w 0x71c0f084d50cca 0x1d9401181b90f72 0xc4195834700ba 0x70417e828f105e) (w 0x166c42e80230162 0x7e4113822313fa 0x7040ec405d956a 0xcc4263895a8383)))) (q (q (q (w 0x288c12e81c10206 0x17453c88c31602 0x89c04d82730472 0x7e42c4859b0446) (w 0xc743dc885d13fa 0x248455a85530ab2 0xb0202ec0230aae 0xb6a04dcb3f0a5e)) (q (w 0x78c02641c18a5e 0xbfc17d809b118e 0x248402e82351536 0x7e2026c31d0046) (w 0xa0413e827b175a 0x154c0d9404d809a 0x176026802307f6 0x13402e82350c39))) (q (q (w 0x1a34136404d8046 0x288c54982590792 0x25641a483670186 0x2cc2ad875f0656) (w 0x8c3bb81b9000e 0x2b4328405d809a 0x1ddc300825f0f16 0xf741de87588137)) (q (w 0x11c121807d15ce 0x26c0f5882105f2 0x8b43dc87db02b2 0x8c37987770372) (w 0x2ce300878a8137 0x211c0b1845b03b5 0x8c05982c70cca 0xaa43c440c38666))))) (q (q (q (q (w 0x58c22d8146838f 0x2cc16386650c62 0xf141bd8033038e 0x26c250887d077e) (w 0x278c04e87b90aaa 0x13437982fd051e 0xfac02e80230372 0x16241268237045a)) (q (w 0x16ec2f384370a82 0x169c173883d0b7a 0xbf414781f7049e 0x92c56980070426) (w 0x7cc02680230c3a 0x30c1de881c8067 0x174089819c80bb 0x1f41e081590166))) (q (q (w 0x17e43bb81d90aaa 0x2743ed8023076a 0xcc5e0804515b2 0x2b4c147800701be) (w 0x8b43dc81f305fa 0x128c2c483eb046e 0x169c17385bd0b76 0x179c21b89e303ee)) (q (w 0x8c30e883d049e 0x17742d94033809a 0x1e40d140458166 0x1f6c19986d90ee6) (w 0x288c04e87b90f12 0x180403c87c680bb 0x288c02e80b302c6 0x1343dc8bc1031a)))) (q (q (q (w 0xb9c25183eb0fb6 0x150401981ab0b4e 0x187412785e703ee 0x1fc064405d8046) (w 0x116c3b387ad09c2 0x8c05981630c02 0xc3c183833280f3 0x1bcc0dc877700f2)) (q (w 0xfac3dc855b00ba 0x179c251809d009a 0x169c173883d0b76 0xcc0ab81f7049e) (w 0x1c8a02ec0230c3a 0x2b203cc30f017e 0x59419581fb0ebe 0x180422d876709c2))) (q (q (w 0x1e4059802302c6 0x17e401187b90372 0x1a543e34079876a 0x1fe0b1860108b6) (w 0x1cbc3c286990be9 0xcac03f83db05b2 0x63426483ab047e 0x17e43bb8079039a)) (q (w 0x55c0d5805d076a 0xfac3dc87db0066 0x15042c4809d009a 0x16ec2f384370946) (w 0x93c2d382e7107a 0xce011861d03ee 0x249202ec0230a4d 0x7dc011831d09a2)))))))) (q (q (q (q (q (q (w 0x11cc00e882e80f3 0xbec2f182f90b3e 0xb9c12980d9031a 0xc7439280d70a82) (w 0x7dc0f180ab10b6 0x17743b4401d8066 0x162403fc4870f1e 0x128c17d85e3051e)) (q (w 0x1504173825302ae 0x1ee418e80d710b6 0x74011803303ee 0x2b649981ac8137) (w 0x207c37485dd1046 0x128c19885b7069e 0x1fe03f85ff08b2 0x93c2f384a3090d))) (q (q (w 0x1fc14782fb0167 0x740268add0f72 0x8c173809b03da 0x55c05982fe80ff) (w 0x2b203fc7b900fe 0x2d043b340ad8bba 0x208c0568a2b0e0e 0x55c32184590d6e)) (q (w 0x128c461828f05fe 0x280c1ac883d0a76 0x1fc2c485e30bca 0x2b743bb80330f72) (w 0x7b400e804d0046 0x1f8a03fc2e70136 0x8b43c1848b0a9e 0x212443082fb0e92)))) (q (q (q (w 0xa7c31e863f051e 0x1c7408c808501fe 0xb9c03f878f0ed2 0x8c56e87770f72) (w 0x26c0f6801d009a 0x230c269871c803b 0x81421885c080ff 0x1b642668acd0a32)) (q (w 0x128c2cd85f905a2 0x26e4f0853b167e 0x2c28785110091 0x6240e681cb05f2) (w 0xde40f98bc1159a 0x229a024c2ff0356 0x6ac10284310a16 0x704160859b09f2))) (q (q (w 0x7cc0fb82e9167e 0x17417d807905fe 0x2b60118033003a 0x1cf4078821f0211) (w 0x7440a2814712e2 0x208c31986171282 0xf8c1e486b70d62 0xc422b807d02e6)) (q (w 0x14441a8803f0b82 0x155400581530a1e 0x2b40c884b910fa 0x128c2d783790482) (w 0x1ddc27e89e10a76 0x6e4058804d0136 0x12402281ab03de 0x704160859b09f2))))) (q (q (q (q (w 0x7dc174804b167e 0x1e417f815703e6 0x7402e82fb051e 0x7601187b90066) (w 0x12c00e859b13f9 0x8f400482ae8063 0x8c2d288c90626 0x27f4018801d009a)) (q (w 0xa7a018c04b003a 0x1c52019c31911ae 0x1c7403a813b0836 0xfe12f80850e06) (w 0x146c3b140338066 0x1d643b38769054a 0x21243a440458e46 0x3fc0ff863d0406))) (q (q (w 0x8c022803f0066 0xfe2c485048067 0x18f4116884916f5 0x12610180ff071e) (w 0x8c02ec43f1249 0x106a03ac031009a 0x1ea43d8872b1562 0xc4a03cc7ad0f02)) (q (w 0x26e026801d057a 0x179c46884d90a99 0x82432184a308fa 0x18e43c1886f0d56) (w 0x3fc14582890c7a 0x6e44618b01003a 0xc40268777008a 0xf2056c0230f72)))) (q (q (q (w 0xf34130834d050e 0xe9c1d983ad0eda 0x128c2f3854d0646 0x27f42c4866d0a62) (w 0x1f4048808500f2 0x26c0fc88c3015a 0x1343bb8045003a 0xf601187b90062)) (q (w 0x1e2401989f9053d 0x179c2a683b3075a 0x27f42c485310946 0x1343bb80450372) (w 0xa3c01187b90062 0x7e401e8275044e 0x74189801d0136 0x29451b4033809a))) (q (q (w 0xeb41e680a9039a 0x179c4e6854d074e 0x16644fe403d803a 0x7401e84a3008b) (w 0x1d43dc80310136 0x80c164403d8066 0x2b60118b150137 0x1aac05686c902e5)) (q (w 0x207434d86930cce 0xf4195895b0402 0x1343bb88c31602 0x79405587b90062) (w 0x8f2056c0750066 0x63456680bd071a 0x230c580801d015a 0xcc3dc8031009a)))))) (q (q (q (q (w 0x2b340c3823c815b 0x1cd4089878a8167 0x1c0c09f8730817f 0x4fc38540c38e72) (w 0x30c089878f0f0e 0x71423e87128193 0xac4423814d02e6 0x32436786d50d26)) (q (w 0x2cc01e832b017e 0x2c0400e80ad0206 0xc402687771186 0xcc0f280230f72) (w 0x32405f403d80ea 0x13ec01f82a6815b 0x89419787d503fe 0x185c3fd80ad12b6))) (q (q (w 0xc840aa86b10d5e 0x79401e80791446 0x8c3dc87770066 0xc446180751602) (w 0xc543c34033809a 0x28c429a403d8eea 0x1c24344803d09e2 0x12f41ea81e50d56)) (q (w 0xcc2fc86d90de6 0x2c0402680230f72 0x13c2019c0750062 0x135c1eb80890a6a) (w 0xf40f2832f0e12 0xf601185f906c2 0x1ee439981130f11 0x1544019403f8046)))) (q (q (w 0x2b621f81f880f3 0x1afc4238b6d02e5 0x148416481650cca 0x7ac409808d0e8a) (w 0x4943d487b10092 0x1e43ae8ab10e1e 0x1d4019803d0eee 0x8c3dc80311602)) (q (w 0x1d9203cc03f009a 0x2143b240498092 0x4c40140498092 0x1243b187d5010a) (w 0x1e405a81ef033e 0x1d4019803d0eee 0x1343dc80311602 0x13807e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389353535),(1,220453289410566),(9,5132019146826375035503645634781209),(10,576510784042164246),(13,7261360160768925175141195976376392),(14,139102583742637),(16,1425471),(17,183),(19,932356183070220359),(20,118761685377159),(21,102816552321087),(24,139104932774075),(25,9335133491665802059928),(26,1433712),(27,1585335796432035869),(28,539804122564168692979169165374),(29,76171181784531525582577681),(30,596756618590373234438644097087),(31,14362542103),(34,9335169525957559812183),(37,16980582641),(38,139102583742639),(39,120409074057373),(42,826971150172988688578250342470),(44,445706777042293249384404631691),(46,9150427333757492265112),(49,1094496220117393614),(55,1458299),(56,66496823744058005491163275),(57,6494033124102673408139),(58,1139528366019575960),(59,86446239720610822038478870),(61,1288063580369010710),(63,106394622792091010771681367),(64,11946385495),(65,8043748803869186187399),(73,10551893424772149927961),(74,986402131270672523),(77,11437445230550092996630),(78,1982587),(79,932333094467453073),(80,76472638732920062094139546),(81,1117024663345430617),(85,12550660253),(86,102816015548584),(87,981870490338172944),(88,963870386419859607),(91,123315156516664233085616153),(92,230281330858954635311359008774),(93,12618117938602933084182),(94,66196141802131443239542806),(97,911198830801042889556762157080),(101,542281210535253142712193638414),(102,86448526675478117490040851),(104,98967791837337),(107,133603213443226),(110,954879131560116373),(111,12550594707),(115,116008879734918),(116,119861264703611),(117,14429708351),(118,614091104940949280307501441192),(119,62267169880960587116134536),(126,534854175943384603354314457224),(127,1288063580368977934),(128,1094495120404332698),(131,4612235519709636182045),(135,1139531116342124698),(136,1135026963065856024),(141,986376289995923603),(146,136353267327054),(147,1035913683048046683),(149,7932942221043364503687),(150,3992244486034093790622919640125151832978087978),(152,1139543212446843053),(153,193522637176912),(155,1540278906819895321),(157,8486322008206566809616),(159,13577348635934461386769),(160,4722915970407998144529),(161,237510752993342),(164,213311497658440),(166,1540279456911474758),(168,14631493755),(170,193522637144144),(173,544759510605645776477924524178),(175,38688983931440402878668822),(176,1017933926738837618),(178,247718872306892822),(184,27202970889757340920266758),(185,193522637176920),(189,12550840443),(190,1094495670428213395),(194,11476902041),(195,986402128519151755),(199,8929210537655118545042),(202,1094498968694907027),(203,4722915956111125463054),(204,4501514517922997321776),(205,133605830647955),(208,15201256597818723139601),(210,16913219707),(211,136354877808745),(212,120960977617035),(214,1288063580369010702),(215,549505681167351870),(216,9150404814659441139869),(217,1139547061408891052),(220,963870386419859479),(221,12483543103),(223,6288294709540321106910483858055195),(225,10551816850382935736334),(226,193521630511121),(228,12765696388745191374922),(231,623997044361407791259945992392),(238,87421711687819),(248,3394592767814343778329),(250,968361891486376071),(254,2176963526717933445159),(256,1540279456911376406),(259,1540278906820018198),(260,1540279456911474710),(261,846820506821127387566534443087),(262,529893349359176874090021732504),(263,932333094467477639),(266,64684246689392452439261318),(267,1400728891425480726),(268,55012618834602977764950150),(269,16711630971),(272,10588980587497104424986),(277,1035911485300023376),(289,62870562857093628412641416),(290,7464233779847732961745848897241160),(291,63140926257734657715737494368144728136),(292,8486475169637500330190),(299,38690127647603317721776154),(303,8855148803294063091727),(304,539806540489630936125871210512),(305,614084153838635729500274360382),(306,1504246261309063182),(307,65289927304997658451706002),(308,16711393425),(310,1504246261309030414),(312,6715326496793754263686),(321,9335169528161147207832),(324,4722915956111125430286),(326,10551893424771076136977),(328,459421591307386920),(331,6383294111765882896523),(335,247725469376626702),(336,576527828687454270),(340,4722915956112736272406),(341,15201108028509714849880),(344,227057742069822),(346,118208171557017),(348,8080394567646136377478),(351,4722915988552423243838),(353,237503102533694),(354,54),(358,86446239720617420114878486),(359,614084151551104339876378263614),(361,230906032767038),(362,73450582442805770187129014),(363,228707009511486),(364,235304079278142),(375,11585104750433446281242),(376,10588980570453130428442),(377,87421711663243),(378,38690127751168515153149978),(380,121510666248348),(388,11611136016),(391,4722915956111125463062),(392,1523775),(393,102816284000428),(397,827009236169709322316370542671),(400,576527828418953278),(406,544999333566283856),(409,576527828687388734),(411,4612231017210392854588),(413,133606837543093),(415,193522435817501),(416,1040450275608486038),(421,576510785451679773),(429,38690127697123120131727374),(434,118208171581587),(436,4722915955013493014554),(439,1094495120404390089),(442,247725469376651278),(443,4722884429816101527578),(449,3099404326940615180298),(450,4501550551669362327614),(458,1288072927291629590),(460,563017029536694301),(462,549501282852397118),(464,34456525915544701768908806),(466,1558295504352665629),(475,8929138465216331677835),(476,193521630543889),(477,136351522750616),(483,990878240020267153),(495,66499000698567076326113426),(498,1288061931101593622),(500,1094495120403849351),(501,139104463233197),(502,9664602193),(503,193521630543951),(511,10551816859179364302865),(521,1585337443686146125),(530,28110329535413350150782982),(537,9298140900131283918875),(538,3449191),(540,113261577347153),(542,1288061931101593614),(545,28110587807869520008265734),(551,193522435842136),(564,136903762043084),(565,119311441690777),(570,136354006220952),(571,38690127480937142401810446),(572,62871780292669494613074056),(575,230281935322067132098109628426),(577,16242131067),(579,66528238862423),(580,87421510426774),(581,11142342353119804121105),(585,1657393389933232205),(588,8117553796212875042955),(591,9335169514413695025309),(598,224308761436232),(603,37480131907821365445066780),(605,121510733349021),(606,193521630511183),(607,1040450275608092807),(609,4243142982560062365725),(618,1396163716932059167),(621,13651153631026661179442),(622,10551816859179364335633),(623,10551929466763308425241),(625,4722915965458048081942),(627,7674638252319962153096),(630,1932092074401251350),(631,38690127755702902918201394),(634,1693489815441162356),(637,1693421087977537624),(644,76473487395723697643184299),(646,139104932987061),(649,87421510426766),(657,157788307914781),(665,14020088513050675347485),(667,74962293209714411527602344),(668,8080642294215360282803),(673,1585335795895197713),(677,563017028999823389),(693,316949526094981240349438492694),(696,14905523218638552064018),(706,38690127512475535543681046),(710,34759864332729216101965846),(718,120410349199507),(721,11437499296285878313007),(725,1288077325875011598),(726,1771099121151404851217),(728,9298145413631751454874),(735,542264285573967694037577613334),(741,391843407506694158),(742,1103514964244193426),(749,8117382631936224346265),(750,391843407506694170),(752,9335174031209609765079),(763,1433678),(764,639039),(769,213856219643910),(771,216055242899462),(773,213308745809960),(774,220457719136328),(775,222652312666118),(776,224851335921670),(778,1294399),(779,3481969),(781,3547451),(789,3318037),(791,3449113),(792,3514649),(793,3547417),(794,8929305125891811532982),(796,3383583),(800,3514655),(801,1585337445699518551),(803,3187043),(804,788217906391629963),(810,3547439),(811,3186995),(812,7933036814230610911367),(814,2892087),(815,963870386016215063),(816,16174653600),(819,3547447),(822,136355885244595),(824,3099395317538511470598),(826,118207567044679),(827,11544101017),(830,1288077325875011610),(835,68725584363582),(837,3514703),(841,3383639),(843,38689869393186286190911510),(844,3514711),(847,16912957563),(850,3514715),(852,38690127629586719383674911),(861,1099011914909573335),(862,1094495120471548039),(864,118211594215559),(870,15089576277628300705802),(875,3416435),(881,12081045679),(888,118208171548814),(889,100067236364351),(890,972895731106177177),(894,133605831123122),(951,1396179110363324438),(961,9150620988537844391975),(966,1094495120403939478),(970,1396146124410445865),(1014,1504246261309063238),(1015,1504264403250921542),(1016,14832836817),(1018,1117019161626460249),(1019,1117024659184681049),(1021,3449209),(1023,1094495120471548102),(1026,3088737),(1039,1080950781651853342),(1040,116562259992721),(1041,3547423),(1046,968389380350853254),(1047,1094477525801844870),(1052,1288059732078305294),(1053,102266796662930),(1056,842269347921674374),(1058,968361891486441614),(1059,3514721),(1060,3449143),(1070,1409177),(1073,932332543839166598),(1075,3383607),(1082,119861331779735),(1083,2547999),(1085,11745468576),(1086,139103053766856),(1087,1117010367546597430),(1088,2892119),(1091,932347937941610635),(1092,11879702681),(1093,12617969311018801094687),(1094,213310893555784),(1095,12081004697),(1096,842261101920067731),(1097,102815008776326),(1098,788217356300238987),(1099,842269348257251467),(1101,986402131471908998),(1107,1139547611231748312),(1112,14631256187),(1115,13208413754460270542886),(1116,963870386017198219),(1117,136354877939814),(1121,16644964481),(1125,986403780940742794),(1126,8080642281020750913695),(1128,8486484158686758821927),(1130,1094502817254269129),(1133,113810124980367),(1137,118208171532426),(1141,13872528070710057959509),(1142,206716307144729),(1148,1139531116342493384),(1151,139102986346675),(1153,16979501149),(1154,968387732693991562),(1161,968389382498336903),(1162,1103514961828012178),(1164,9187577558973267247304),(1168,1859759),(1173,1094495120471548054),(1176,118211594494102),(1177,6715398548333900587023),(1178,8154384215269987958920),(1189,1040450275608510671),(1190,562999986703908926),(1193,16174538905),(1197,4722762847470978908182),(1198,1288079525166702614),(1203,1040449725517127830),(1204,38690127647603318124593178),(1207,38688873214947163602370582),(1214,118761685926023),(1216,8486475169637500305608),(1218,37481017459623294560436276),(1221,38689020824942297481789462),(1228,133055739748507),(1236,16711581868),(1237,2039980),(1240,139102919499930),(1244,118761684885527),(1249,8929206035155875692742),(1255,116008611299462),(1257,83022926962826),(1261,1950157049103310870),(1262,118207768879242),(1264,139104933011692),(1277,4722758340022389432345),(1278,139104597442732),(1279,986403230916870298),(1286,8929206035155875651785),(1290,10738671761),(1293,10551947485560669921311),(1294,11812462749),(1297,131955220938833),(1310,139104530170037),(1320,972895730300936330),(1321,716156463526068362),(1322,9150404803113427607606),(1324,37783396483989687744757812),(1325,1842004685268148230),(1330,981904030141407378),(1331,9298276039463032750258),(1332,11611144337),(1333,133603213394067),(1336,98416425255046),(1337,8966135548799832473746),(1343,1094498968963571893),(1344,73450582456316567458594962),(1346,1049465171377447046),(1348,968376734960574611),(1352,1035947225669755014),(1353,927828394320977935),(1355,1094495120404078731),(1366,12215238719),(1373,11677458487),(1376,995415378779332754),(1377,139104596877450),(1378,139102516502666),(1380,139104060317896),(1382,120409073991839),(1383,138553096110173),(1392,102262299353139),(1397,1117012564556595289),(1400,126449676312647),(1402,968370137823658119),(1406,136349643120727),(1408,136353804386393),(1410,14362542169),(1413,12483256435),(1417,64987511229527029246443655),(1423,9298194954321929101383),(1427,4612104892778641981480),(1430,1751932692720738310),(1435,1751930493697449994),(1439,139104933011676),(1448,100061396852759),(1449,5756032695184325312527),(1468,16913219677),(1476,8322482288),(1477,129),(1482,1253496),(1483,10268385367),(1492,12550750235),(1501,11611119761),(1504,11611136145),(1506,6862837345655286128655),(1519,16174522513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2014634 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24414f828f0625 0x1d92024c7770ec6 0x80434d88230126 0x740098049065e) (w 0x1ee40188b010eee 0xb22009c03f009a 0xcbc100869b0cce 0x240c2db40498406)) (q (w 0x154409287b102e6 0x199443388470dc2 0x1ddc10180490592 0xc45808033007a) (w 0x1d401f804d0f72 0xc4c4ed86b680f3 0x15443d483d702aa 0x79403c88bb0e2a))) (q (q (w 0xcc01e801d0026 0x1ee40188b0100ea 0x1caa009c03f009a 0x1cc401f80490aa2) (w 0xcc01e87770026 0x1ee40188b0100ea 0x4e0118789009a 0x552019c1e5013d)) (q (w 0x85c28b403d8bfe 0x6cc1478579058e 0x8a42a7831313fa 0x2b401186f30446) (w 0x1ee40f28b010372 0x8c018801d009a 0x4a01fc2c50026 0x2bc0b940498a9e)))) (q (q (q (w 0x8345664075838a 0x13ea03cc765031a 0x1f642c48075100a 0x1d646189fd0fba) (w 0x1d42aa8abb0071 0x13403c87650156 0xb140098023003a 0xc44618b01007e)) (q (w 0xaac13140138092 0x128c07f82890c72 0x1ee41308045010a 0x197c0de88c31602) (w 0xc4024801d0eee 0x13416283170046 0x7bc24f803f0026 0x13401f8013037a))) (q (q (w 0x8c018805d0062 0x4e00e885d009a 0xc3c144815d1789 0x1f6a00ec28916a6) (w 0x6c433040318b0e 0x12c01181f703e6 0x1f6424587168073 0xc0c14a82ee807f)) (q (w 0x1261f48b12808b 0x1c037882f0139 0x2440cb40078012 0x2bc43d5404d9716) (w 0x1d60d387d880bb 0x1e61c684bb0931 0xbd414c825b0b09 0xa8204fcb8b062a))))) (q (q (q (q (w 0x2e2c23382bf1206 0x2be20487da815b 0x1f6a059c2a30fb5 0x15bc2d440b58b02) (w 0x32641787da817f 0x105206cc56f055d 0x2e2c0aa41098ade 0x54e5c58172824b)) (q (w 0x16e20aacb8b0b6d 0x2e2c2da41599716 0x5ce20287da82c7 0x105a0cbc4070fb5) (w 0x15ec3ed419d8ade 0x68e5c58562833f 0xa22099cb8b0265 0x4043ed41ab9716))) (q (q (w 0x6c65c588ea8203 0xa820d9cb8b12b5 0x2e2c15441bd9716 0x71e5c5898a8383) (w 0x25a20e5cb8b12dd 0x2e2c35441cd9716 0x76e2b789c283a3 0xb0a0f0cb8b0561)) (q (w 0x2e2c16941ef9716 0x7fe5c582d683f7 0x1f6a102cb8b05b1 0x2e2c187420d8dfa) (w 0x84e3ff87da8423 0x27ea10bc5e10fb5 0x15bc506421d9716 0x5f60be87da8447)))) (q (q (q (w 0x1f6a112ca810fb5 0x2e2c190422794fe 0x8c62b789988453 0x1f6a11fca6b0fb5) (w 0x1af43ed424f94ce 0x96635d87da84a7 0x1f6a12dcb8b0665 0x29cc3ed425d93c2)) (q (w 0x98e54b87da84c3 0x1f6a135c36f0fb5 0x23543ed426f8f1a 0x9e659f87da84eb) (w 0x57a13ecb8b0695 0x2e2c1ad415f9716 0x91e5c582468503 0xda2143cb8b09c5))) (q (q (w 0x2e2c34b42899716 0xa565c583768517 0x5214fc56f07d5 0x2e2c05e40159716) (w 0x66e0cd87da817b 0xb3a031c0630fb5 0xb543ed42a19716 0x95e5c582568547)) (q (w 0x104a0e7c56f039d 0x229c3ed42a59716 0xaa62b783b6854f 0xbd2155c56f1229) (w 0x2e2c2b542af9716 0xaf619d87da8563 0x190a160c56f0a11 0x2e2c2df42c39716)))))) (q (q (q (q (q (w 0xb462b78634859f 0x120a169cb8b08ed 0x15bc04e42d58ade 0xb5e5c584ee813b) (w 0x63a16cc56f0b99 0x2e2c096418f8ade 0xb6e51e87da825b 0xafa06bc0d70fb5)) (q (w 0x6543ed42bf9716 0x2de5c580b6832b 0x50216ec92b0fb5 0xfa43ed41419716) (w 0x32e5c580ca85d3 0x50e2b78b8b0285 0x720d0cb8b0341 0x1243ed401d9716))) (q (q (w 0x211c07582048093 0x75c0f28a23024a 0x2bd40c68151025e 0x115c2ac8553014e) (w 0xbe002802f14a2 0x4ac56780eb04b5 0x288c57a818d02a2 0x9ca176c5590aa6)) (q (w 0xb9437181f9046a 0xbc2a980a70a1a 0x43ef402f85da 0xa0c2c484f4846b) (w 0x78412d86e1159e 0x4ac01186f101d6 0x6340a88557014e 0x15642a98a2315ea)))) (q (q (q (w 0x4bc0eb81e5005e 0xb04064402f814e 0xbc17f82fd0472 0x8fc42040a78aa6) (w 0x1e14000879081d7 0x3ae01780ea8257 0x2a0ebc8cd05fd 0x8e601786491512)) (q (w 0x8fe567809d04b5 0x75c11f82350f89 0x8e40f28a2303be 0x15640758553014e) (w 0x232a017c02f1126 0xe943a940a7815e 0x75e355812481d7 0x55211ac1570421))) (q (q (w 0x171412d42398b12 0x7ac06b423f8952 0x17442ea825a8507 0x178c2c484868583) (w 0x128c3ee87b90a8a 0x9d4135813085db 0x15142f3887d05da 0x4c614f854504ba)) (q (w 0x14da12ec0850501 0x7cc2f382f91592 0x4c4142804b0a8a 0x3ac3e540398072) (w 0x4c6017801281d7 0x7d60ee81f50015 0x5840cd80e104dd 0x36c06c40e1844a))))) (q (q (q (q (w 0x36e17e81b50576 0x62445c81e30c91 0x9dc12e4161912e 0x25c41083cc844b) (w 0x25740b7822084bb 0x9d6276820484d7 0x362038c1e700e1 0xbfc17e823d03ee)) (q (w 0x1d941ff871681b3 0x8f622c878283ef 0x1a6433382090592 0x246404e820503de) (w 0xf9c214842d032e 0xfcc1da85f91042 0x31c128885c8503 0x27411a40c78182))) (q (q (w 0xa040cb89ff0eb2 0x15541df882107ce 0x17e42ac87770aa2 0x1ee408180c7076a) (w 0x4f4012801f0162 0x2c40f6802301c6 0x9dc2d640b18046 0x1e2438b87cf0406)) (q (w 0x1ddc3b280c78fb2 0x15542ac85510206 0xb2a058c0b10046 0x199c104887f047a) (w 0x8140f7828f0d32 0x1ddc27c81a5041a 0x15642aa89190bca 0xc943dc83b50bf2)))) (q (q (q (w 0x6742168551046b 0x2c45328ac10822 0x8c07183f30206 0x8f607189d28163) (w 0x156441081f70eed 0x814320823d079a 0x27408183b50bf2 0x2c42258403015e)) (q (w 0x2741128716847b 0x97e12f80fe84a3 0xa0638a80850355 0x97c14082510f11) (w 0x81432082518eca 0x9742ac87770aaa 0xed42fc8551047a 0x100c22580230206))) (q (q (w 0x8f605880af013a 0x156406c876f0f35 0x17e40f787890cce 0x2740718103076a) (w 0x8c11e838d092a 0x1dfa11ec0b1015e 0xb3212fc78504d6 0xed42fc807700e2)) (q (w 0x1e2404f879a80ef 0x190403b81570386 0x4d42ac8777040a 0x40c1da85f9000a) (w 0x10bc071876502a2 0x111c22581db0856 0x1de01180b1047a 0x10cc114823f15d5))))))) (q (q (q (q (q (q (w 0xf3c10885e51232 0x9409183cd0aa2 0x54408183b50bf2 0x1d9403b83930016) (w 0xc9c07182d90446 0x111c22581db0856 0x1de0588555047a 0x1564108815701b1)) (q (w 0x38c08183b50bf2 0x1dc011876502a2 0x84204fc23d0162 0x1ac1da85f91752) (w 0x4cc2f28ace81b3 0x1aac06c83cd079e 0x17e40d5807d03c2 0x1c438b40d9876a))) (q (q (w 0x6ac0ab808501b2 0x156409a87770422 0x10ac03b809f000a 0x17e40ed82d9085e) (w 0x8c0718103076a 0x8f40a8844b088e 0xb22038c7650162 0x1ddc49980850276)) (q (w 0x1de1da85f90ab2 0x17e40f781ab0cce 0x7b40604085876a 0x17c1948043013f) (w 0x208404b825d0712 0x17c2aa808480bf 0x1d9411e81510206 0x2c4225807102e6)))) (q (q (q (w 0x38c0118005026a 0x3060bf80d680bf 0x54401181030109 0x2c42aa8765047a) (w 0x26c17f825e810b 0x7bc108866702ae 0x88403d409b87e6 0x9ac3cc82ff02ae)) (q (w 0xdf43bb809b0f86 0x9432c85590486 0x40c1da85f9003e 0x8f40a8802307e6) (w 0x208402f85550eca 0x2c40388173010a 0x9602f80e30016 0x104202fc69303ad))) (q (q (w 0x4da038c327070e 0x1ccc1f6845b00be 0x15443dc87d90f12 0xe4c24a81d503ca) (w 0x4e445c80710152 0x9401180e307e6 0x4bc071889a80bf 0x4bc4e74085804a)) (q (w 0x3ac3d0409b804a 0x23b406187348153 0x7243e240a98152 0x16240548279159e) (w 0x1a9427c80b50602 0x1b3c0fd87fb040a 0x49c0e440a983c2 0xa3c16588d10406))))) (q (q (q (q (w 0x212410286a50152 0x12ac1dc40a983f6 0x1e2c38587850e82 0x8143bb88470152) (w 0x15541da85f90ab2 0xca40f281df05f2 0x1a41c4806b03aa 0x40c2a8809b014a)) (q (w 0x5441be802307e6 0x214223844b03b6 0xa8204dc02500be 0x179448c8acf0392) (w 0x155410286a50aa2 0x29403481d503be 0xc9c216842b0726 0x2140a8809b064a))) (q (q (w 0xdf41f983b50bf2 0x17e02f8447004a 0xe4c03480a50a25 0x9402f812100e2) (w 0x17c08f889b01c6 0x294a02fc02501c6 0x2f2042c02501c6 0x4bc3dc873308b6)) (q (w 0x940818085139e 0x38c10a408580be 0x14011802503aa 0xf3c12d4085810a) (w 0x112c05783cd013a 0x17e424e84a3010a 0x96a042c05f076a 0xed42fc8275004e)))) (q (q (q (w 0x38c46d8084804f 0x62c4e74085804a 0x82204dc025010a 0x2a61028699160a) (w 0x1bc34f88ff0559 0xed42fc80a88163 0x47c3dc80b107e6 0x38c081809b025e)) (q (w 0x940c684910046 0x15541a64085810a 0x38c0428411064a 0x22c2016c02d0896) (w 0x2b3a04dc1a50026 0xed42fc825b05e6 0x2082054c1a5014a 0xb24147813b041a))) (q (q (w 0x212427c82770382 0x2d61da85f903f6 0xf3c05a81a70331 0x2d63bb83b50bf2) (w 0x2d43fb81210145 0x8a4251827914aa 0x2a41da85f904b6 0x2942a883cd079e)) (q (w 0x17c01685590aaa 0x40c0128023010a 0x2b0411a84108147 0xfcc03780e9033e) (w 0x38c08185510146 0x28e04288750046 0x2b04208842d0469 0x28c4e7812f0aa2)))))) (q (q (q (q (q (w 0x9407183f30206 0x28e04288750046 0x940ce80a911c5 0x42421582d90bca) (w 0x2a607180850146 0x2a41e788630799 0x674097805f005a 0x9407180850146)) (q (w 0x99c0f480c0804b 0xa8c4be80310192 0x13e415180ab09f2 0x942016c0251296) (w 0x19041e5810305e6 0xb40058151040a 0x25f42ac8777089a 0xed42fc80251296))) (q (q (w 0xc65dd8676805b 0x99c0f384790082 0x2c1e1802d03ba 0xb6012897d089a) (w 0x1e419c846f0899 0x104011802c8083 0x4f409a8551004a 0x4d40a78023000a)) (q (w 0x2172016c023000a 0x1409a81e9052e 0x1409a814b0046 0xa643ad40418046) (w 0x18c16a82d30382 0x6ec081814b02b6 0x6040bf815703d2 0x4f409a802d0082)))) (q (q (q (w 0x8c3c48023000a 0x8c444821880bf 0x2a4c02f4063800a 0xb417180630eee) (w 0x4d4020806100ce 0xb8c0188023000a 0xb60118005026a 0xc6191828501d9)) (q (w 0x51a020c17b0d3d 0x17e1cd81450172 0xd02031c4451521 0x6b203cc94b004a) (w 0x1b32042c08b02da 0x2640ec408b820a 0x7d204cc18d025e 0x1ea051c36503be))) (q (q (w 0x12944c240a985e2 0x23e434f40b5894e 0xd14005819100d2 0x9bc498845501ca) (w 0x1a60a8806f015e 0x15e0268057166d 0x2e601185531559 0x2b3c089845b038d)) (q (w 0x232a060c12b0222 0x1f0c1f9818d02c2 0x1cc400084b503e2 0xcbc58f87870e96) (w 0x77c0f185f9076a 0xbc3dc81310056 0x82a000c5570046 0x2c142fc81251102))))) (q (q (q (q (w 0x6340b088cb07e6 0x77c0f180010182 0x17e41da8a230262 0x1ee401581e50172) (w 0x18542ab8023005e 0x492000c3110042 0x2cdc0a4402188b6 0x6f432083d3010a)) (q (w 0xae00082050452 0x4163887700f5 0x30625182c28173 0x113c15b835d0169) (w 0x1aac0aa815902a6 0x2e431e86390ff6 0x30e000807b0396 0x3fa03dc00100f5))) (q (q (w 0x40d640d98002 0x39600082c681c7 0xb2a074c0010591 0x40d540eb8002) (w 0x3fe00081bc81db 0x1a1a084c0011299 0x40e041118002 0x49e00081ca8243)) (q (w 0x7ba095c00103c1 0x40fd41318002 0x4ee00081fe8273 0x84209ec0010409) (w 0x4114414b8002 0x556000825a829f 0x6ba0adc001066d 0x40af41738002)))) (q (q (q (w 0x5fe000838482bf 0xe720ccc0010731 0x412b419d8002 0x33600080cc834f) (w 0x152a0d5c0010561 0x416741ad8002 0x6ee00082d6835f 0x13720dec001057d)) (q (w 0x405b41c18002 0x5060008140816f 0x41a065c0010195 0x400e41078002) (w 0x136000804c803b 0x2b20a1c0010285 0x411f40ad8002 0x71e00081f68387))) (q (q (w 0x2120e4c0010581 0x405440858002 0x600080568153 0x20ea016c0090059) (w 0x12c28640578046 0xc60f980308397 0x1620b0c02302c1 0xee438540598012)) (q (w 0x2bf405e41d78f16 0xa9c07e81d98372 0x10ac5488a8506da 0x1ee424e84c10942) (w 0xec3cd40fd831e 0xce405080950e2e 0x1ddc0aa83cf079a 0x940c3842b0ab2)))))))) (q (q (q (q (q (q (q (w 0x128404e8009031e 0xe342a8849d0946 0x1ddc01f87648077 0x195401d82ff045a) (w 0x15442ac809d0262 0xe342508025030e 0x2a443f883cc8077 0x207c08c8026807f)) (q (w 0x4f442381d702aa 0x24641b585c0804f 0xb0c1e7807f079a 0x4643b4407f8266) (w 0x81c2e0887f08b2 0x1ee41958a85029a 0x1d8c09f8768812b 0x16aa050c7670e0e))) (q (q (w 0x1704050811900ee 0xf344ff878906e2 0x199c3498617012a 0x1adc35586b11046) (w 0x9c040819f00fe 0xec05787b9007e 0x15442ac8777000a 0x155424e84a307e6)) (q (w 0x128401281870046 0xe342504027871a 0x1de1c6849c8077 0x31449a81ed008d) (w 0x1b411d81f30496 0x21f44ff85b10762 0xe3400280770976 0x1fd2023c559004e)))) (q (q (q (w 0x3fc3c48155025a 0x8dc116885d0fb2 0x4c432a84a305fe 0x73c04e8139086a) (w 0x155443e83cd00c6 0xec023849d13fe 0x1ddc011838d000a 0x63a01dc5590aa2)) (q (w 0xec192825d0672 0xee013838d0012 0xc8c41084790b61 0x404002834d06da) (w 0x12840cb825d0aaa 0x11e1c680270076 0x127402381eb099d 0x404002834d0646))) (q (q (w 0x12840cb825d0aaa 0x11e1c680270076 0x1ee407e81ed03b1 0x11c1538101069a) (w 0xfc0c3825d150a 0x12742aa8025032e 0x9c01d81010942 0x8c1c68009000a)) (q (w 0x114c22b80fe804f 0x1274251809d0796 0x941c68101004e 0x31a012c38d0942) (w 0x9c04b855116a2 0x1ddc01180250f72 0x2943b285550ab2 0x70438b4025804e))))) (q (q (q (q (w 0x1ddc585813d0c82 0x46449980e2804f 0x2c409e801d0c82 0x3843dc82610922) (w 0x55c0118009004e 0x13e401281910302 0x6e200ec5590eee 0x52c1a6836d013e)) (q (w 0x65c058882104ba 0x1407082610922 0x1840ab838d0012 0x13e400e818b00b6) (w 0x2601180250322 0xb143e785a30f35 0x2458581310cce 0x940c885590eee))) (q (q (w 0x1554012818b0eca 0x7608c814a8013 0x19c2012c0af0935 0x9e07281b10536) (w 0x22da01dc19501c1 0x110a01fc17f0cea 0x14400c83530736 0x20e433e802101fe)) (q (w 0x824320812b0d56 0x8609e86990226 0xd7c00784a70849 0x51c0a28153024a) (w 0x1443328631108e 0x4341ba80e50172 0x3c0b6805e808f 0x1ec41c8153024a)))) (q (q (q (w 0x18c43208847028e 0x15cc0e6400f821a 0x15c414e816d094e 0x18ac32b86030c1a) (w 0x109c07a86270c52 0x5141b18011019e 0xe8202dc2b7028e 0x5c253835d004e)) (q (w 0x20e40a9812502da 0x18cc31c86b700f6 0x3a415b805b0c5a 0x1b9c33288ed02b2) (w 0x119c0868047001e 0x2441ea80ca801f 0x9e08680b8802f 0x42c0828611016d))) (q (q (w 0x4f43208085050e 0x9941cb815480b7 0x18e09e868b07a2 0x52c04781690c05) (w 0x1904042808b01da 0x180c0a4406d827a 0x1fb4132801906aa 0x1de04281690902)) (q (w 0x223203fc1ed1429 0x21459b802b08be 0xa0a015c13d0c82 0xb400540818306) (w 0x22e185815a810b 0xfc047c10301d1 0x21f41ef403f8406 0x84c16e833d023a)))))) (q (q (q (q (q (w 0x4740424095815e 0x25e33a826c810b 0x69204fc593164d 0x5543cd81510026) (w 0x2863e284ab04fa 0x15a052c1e31429 0x78c03788b10236 0xf844a987d880af)) (q (w 0x3160528717029e 0x39a063cb970f71 0x1bd415a802900c2 0x1f7422c87b9108a) (w 0xa622b81e305ce 0x9140d181c902c5 0x1f3c3ee807508c6 0x312030c4210fb2))) (q (q (w 0x15e17580570052 0x5dc0c680a10e99 0x47c02b879b03a6 0x78c10787ab07ae) (w 0x692062c0a50e2e 0x494355812b017a 0x40c03287b90026 0x12240ea82b507ae)) (q (w 0x2c44381890f56 0x1e6c01480c51122 0x29438b81e300ae 0x52c4dc81a68053) (w 0x11444be808480af 0x19343ca823280cb 0xc1459b860f0c16 0xabc14a804500a6)))) (q (q (q (w 0x10f40ae8117022a 0xa42022c29907ca 0x1f643bb8795007e 0x163c120866110f6) (w 0xb7c0dd857703f2 0x7a403283f305c6 0x1e6c14c80450e9a 0xa43b280230f12)) (q (w 0x50c30d86671046 0x4ec36b82e70fba 0xfe04e8139086a 0x17940c2823105fd) (w 0x136c0dd87df0b12 0xfcc04e813b0dae 0xa3c0c282fa808b 0x1f740148065008a))) (q (q (w 0x58a022c03f05ce 0x118c22f824714b2 0x6640d68533096a 0x4ac37786e10b16) (w 0xb7c05f4053813a 0xbf40338ac3158a 0xa4c02987df05f6 0x1f740118789051e)) (q (w 0x1143a6803f05ce 0x11441f981ba810b 0x19c56189dd0b12 0x19e04e82fb05fa) (w 0x19b415580df08a1 0x31601c885c814b 0x178c2f283af05a2 0x19e0118067014a))))) (q (q (q (q (w 0x1f7c25a808b00a5 0x1143a6808500ce 0xfe17387dd007e 0x1554022c19d0f55) (w 0x153c04e87d900a7 0x2172033c03f08ae 0xb9c0a783cf0062 0xfc2358457013a)) (q (w 0xc40bf87d88063 0xb9c3ee80670f9e 0xc601f8457013a 0x1d3407081830049) (w 0x3fc0cc84a316f2 0xc4011803f8fbe 0xb6c447406789f2 0x19c01c80ff0946))) (q (q (w 0x444640398062 0x199c14781bf00c6 0x13404882870caa 0x1eac1018131049e) (w 0x154c2a88777057a 0xa43b280230f12 0x118c3e784f90062 0xb9c3ee803908be)) (q (w 0x5bc02b4001818a 0x1e6c07087c516f2 0xe422b80c50002 0xc401487650046) (w 0x29a4447400189f2 0x32c1eb871703da 0x1ddc2a887ab0122 0x5442a980af044e)))) (q (q (q (w 0xc401487650002 0x48c489400189f2 0xe605780090192 0x2bc01c80170f55) (w 0x1c5a00bc06f02a2 0x1e2400b822500fe 0xc401487650046 0x13600087cf0fb2)) (q (w 0x6c1ea806107dd 0x117c446864709ee 0x1f7c01f849308c6 0x1f6427c87dd0876) (w 0x1b8436786ab00ea 0x1f3c09c84350256 0xf5412283ee8037 0x1564231845f0f56))) (q (q (w 0x1b3c00d85cf02fe 0x1f74011812b0d56 0x139a00dc7cf0fb2 0x260412487170086) (w 0x32c22b807d010e 0x16243d583d5065a 0x1b8c05782590072 0x6c037815102f6)) (q (w 0xa43b2804d0eee 0x1f6427c80310fba 0x6e173800100ea 0x115c02b84e500c1) (w 0x4ac36786e102fe 0x3843e2815102de 0x43ec801b0f36 0x1d9401184f90f9e))))))) (q (q (q (q (q (q (w 0xc417387dd0052 0x54152802a8003 0x64a00ac12b0d56 0x940d48065023a) (w 0x543e280af05ba 0x1e43d583ef0946 0x8c3c4845708c6 0xb9c3ee80290eca)) (q (w 0x1aac3cd80010062 0x5600080530256 0x543ec854f0001 0x21f42378094802b) (w 0x47453880b1005a 0x544034869f0246 0xa4011801500de 0x1dda00ac0010062))) (q (q (w 0xa43b280170aae 0x400a854f0fb2 0x64417f40178062 0x474005801b84c6) (w 0x5601880150246 0xb744b384570089 0x1f640578017002a 0x5600080310a9e)) (q (w 0x129c03b802b0295 0x118c0b986410d16 0x1eac0ce83d5027a 0x1f140a885550fb2) (w 0x1f74000854f002a 0x1d94011878905ce 0x55c06b40018052 0x113c35b88230cfa)))) (q (q (q (w 0x1d340f480130fbe 0x1ee408c87c502be 0x1d9401187890002 0x8e43ee40158052) (w 0x128c5bc82790bca 0x18e43fd86ab02a6 0x543cd8a1b0c7a 0x8c3c480010f72)) (q (w 0x2e5c3e280290eca 0xa2a00ac0010f72 0x4640098b79172e 0xa43b280230f12) (w 0x43dc87c5002a 0xa640b785dc802f 0x1f1400a80170f36 0x8c3c480010f72))) (q (q (w 0x1ee200ac0290eca 0xa43b280010bba 0x8c3c4879b0532 0x2fc025854c802f) (w 0x179407d82550766 0x176c0da81b70bce 0x55c0ae874d03d2 0x1e6c0148765002e)) (q (w 0x1304261874c802f 0x1d9400087b9002e 0x1e243cd80150052 0xb0c5ca40178046) (w 0xa6426a8665108e 0x1d9401187890f36 0xae00087b90052 0x222c092835308fd))))) (q (q (q (q (w 0x172c02881190b1a 0x199442386990bba 0x1e6c5cb829909aa 0xa43b280230f12) (w 0xac25880010f72 0x36a00bc0170fbe 0xb9c0c187dd0182 0x43dc802303d2)) (q (w 0x2e52015c015002e 0x1aac015874d006e 0x1e243dc867d0c72 0x1f7c01487650046) (w 0xae00080170026 0xb9c3ee858b090d 0x5c00987df0f72 0x7a406d402d8002))) (q (q (w 0xb425184b50e9a 0x4c3ef802b02ae 0x5e0008023002e 0xbfc0db824d111d) (w 0x7a402781830166 0x12b452d814a8057 0x2c194800d06a2 0x12743d5838d00e2)) (q (w 0x3443bb82870936 0x6d407c80fb01ee 0x1e2400087b90232 0x7a401487650046) (w 0x1d34015869f0f36 0x5400b84a3096a 0x55c0a5400d8b9e 0x1d34015869f001a)))) (q (q (q (w 0x1ee408c85cf096a 0x1d9401187890002 0x128c00b80150052 0x400e87b8801b) (w 0xa43b280230f12 0x740ab81ae803b 0x1e2408c817d0162 0x4c01487650046)) (q (w 0x9e43ee8459002a 0x128c00687df002e 0x8e200ec0010f72 0x9e43ee85e508b2) (w 0x18f43fd84a3002e 0x1e6c00e874d07ca 0x46400687df0026 0x8c3c480010f72))) (q (q (w 0x31a006c0290eca 0xcbc2fb401d8002 0xac2ab87ce8057 0x54c35586930402) (w 0x8c3c48119001a 0x43dc80290eca 0x1bc14780ea8057 0xe5419a81af0406)) (q (w 0x100418f802b0eee 0x181c001867f0d22 0x14400c815701aa 0x16ac33e82090402) (w 0x1aac41186670d26 0x1ee408c81530d6e 0x1d9401187890002 0x5400b847b0052)))))) (q (q (q (q (q (w 0x4d2000c01d001a 0x94c070803b005e 0x14043f7400385ba 0x40c2bb837d01d6) (w 0x62c44a83f3093a 0x152006c09d0352 0x114c3a6832b0966 0x11ec57a812f02f2)) (q (w 0x102c0948450802b 0x3400a800b002f 0x1a2c017879b0532 0x199c09d86d7027a) (w 0x2740aa84a30262 0x7c077400d87aa 0xcac2298135000a 0x126c1be840b0fde))) (q (q (w 0x1c5c0ab827f093a 0x20e4146814b00fa 0x128c0068765021a 0x4f40aa86410d16) (w 0x1eac1ea8003013a 0x156449087cf0fb2 0x8c3c485570aa6 0x2c14232846108ae)) (q (w 0xd2001c0010e66 0x1eac001800d833a 0x1741ea821c802b 0x1eac2a985570fb2) (w 0x663dc80010e66 0x1f64072865d0979 0x1e240378553051e 0x44c006801d8046)))) (q (q (q (w 0x439987890f72 0x8c00487ab0006 0x7408182dc803f 0x154c3ec819d013a) (w 0x7c00487ab0006 0x740818068803f 0xf540ce822b013a 0x1f7423a85530fb2)) (q (w 0x243d580030002 0x62c138401d803e 0x140578101105a 0x1404e800c800b) (w 0x401184690716 0x7c00487ab0006 0x2400a4005803a 0x58400c8764801b))) (q (q (w 0x74002800d0436 0xf540d940058012 0x1f3c3ec87ab065e 0xc2ab85530ab2) (w 0x439987b90226 0x1f62006c0230f12 0x562a98559008a 0xbdc13940198006)) (q (w 0x29c17486c10dc6 0x32405980af0ab2 0x64037809d0436 0x13ea006c005001a) (w 0x211c37082c30ba6 0x1f7c072866510ce 0x1ccc3dc80130226 0xa3c01187890002))))) (q (q (q (q (w 0xbdc053401d80de 0x7405785590092 0xc0bd80c90dc6 0x1bc00687dd000a) (w 0x1d2002c019013a 0x2ec0ac87ab0aa2 0x199443386990dc2 0x3843dc811301ca)) (q (w 0x343ee8003000a 0x8c3c480010e66 0x64037828f013a 0xe2ab87cf09f2) (w 0x26a002c02103a1 0xc00a800d82a2 0x1d9413d8a1c802b 0xb8403682e503f2))) (q (q (w 0x2840aa874d0292 0x1f143d583d5016e 0x1f643ee8465001a 0x439984670aa6) (w 0xe2ac8003002a 0x1144229840b1209 0x5b41c140158012 0xfcc3b281a70212)) (q (w 0xf6404784510066 0x118458284650e2e 0x150c25481c308ae 0xed400087330222) (w 0x1f3c10185510fb2 0x1aac3c480030eee 0x155409886670256 0x43407440198046)))) (q (q (q (w 0x199c3c487cf0406 0x26a200ec0230262 0x9dc0d0401f9782 0x743b2801f0e2e) (w 0x1ccc00c87df0396 0x1ddc2a887d90002 0x662aa812b0006 0x115c582808f0029)) (q (w 0xbf457080e0802b 0x3ac0ab87b9051e 0x1d94086814b000a 0x13e439981cb003e) (w 0x1f1400a81c50e2e 0x80c09886670032 0x43e780030eee 0x1aac2a887d90f12))) (q (q (w 0x1601185550256 0x1f7c0cc82690e99 0x540e28717000a 0x1aac33380190f8a) (w 0x1f64000812b0262 0x15543e782030aa2 0x8c3c480030eee 0x1ee429c8912800b)) (q (w 0x563c481030226 0x1f7c19f80810e99 0x54c38b84a304f2 0x211c2a887d9038a) (w 0x32400a80eb0cca 0x5ec006809d0012 0x80c00087330436 0x1e2400187770f9e))))))))) (q (q (q (q (q (q (w 0x1bc14780230aaa 0x94c5824015800a 0x24064801508ae 0x1bc04e821b001a) (w 0xbfa002c001000a 0x99c005818d04c6 0x115c582853904a6 0x1c0bd806f0046)) (q (w 0x6a003c21b013a 0x1f7a004c21b013a 0x1d3410b80930a46 0x6340c182530eca) (w 0x1e2400480a70192 0xc3bb87330046 0x27403780050f56 0x2600080070436))) (q (q (w 0x1d943a6852309bd 0x4399818d0306 0x39200ac0030eee 0xfcc09b869b0cce) (w 0x66089828f1196 0x2f400c806b05fd 0x4c08987df002a 0x86c00380090f72)) (q (w 0x1ccc011878900de 0x1e00287ab0002 0x6743e7854f0fb1 0x1ee458281130356) (w 0x439980230f12 0x1d32004c0050f56 0x1f645c484b517be 0x5040ce80ff0e2e)))) (q (q (q (w 0x1c00287ab0b5e 0x940e582a88027 0x41c25187df093a 0x12fc3ec800b07de) (w 0x63409586ab0a9e 0x24c3b280ab0e9a 0x4c22b813d0c82 0x1eac01187890b3a)) (q (w 0x1ddc0008733000a 0x4e00380090006 0x1c5c04c81e50571 0x15745c481ad07ae) (w 0x2ac3a680130ab6 0x4f432080930eca 0x1ccc01187890b3a 0x143d585af0002))) (q (q (w 0x1c00480030eee 0x1f3c2d180e08027 0x24011878909f2 0x4c433380130f36) (w 0x5600380030eee 0xc6c01281030edd 0x5c25f800b0316 0xf541f784570946)) (q (w 0x542a787d9097a 0x1a2c33380930eca 0x4f409886ab0c82 0x1ccc01187890256) (w 0x1ddc00287ab0002 0x1e6c00380090006 0x1cc38b40078026 0x77c0ba80588027))))) (q (q (q (q (w 0xf5c21c8012802b 0x1d9400a874d0142 0x1c3e2800d00b6 0x143d580010e66) (w 0x4e4d580030eee 0xb941eb830903f1 0x3402d87650142 0x439980070f8a)) (q (w 0xc3bb80050f56 0x4bc04b401585c2 0x2c04483d70282 0x1d3405183650e2e) (w 0x1d941708013002a 0x2409e805b0d16 0x1eac00387c5001a 0x1ddc0008733000a))) (q (q (w 0x77c1dd40058006 0x260008005000f 0x11c0b782990185 0x243b2810d001e) (w 0x1f7423380230f12 0x1d340008733000a 0xe6c2eb84b68013 0x5640a9842306ba)) (q (w 0x2a43fd86ab11da 0x7f431e863900de 0x2e40b2807b051e 0x4e0868467024e) (w 0x143ee84670379 0x18b200ac0010e66 0x189c07a81450256 0xc3bb808d165a)))) (q (q (q (w 0x43400287dd08ce 0x439980230f12 0x4402f401782ce 0x51c074803d02a6) (w 0x18e431788490d56 0x5a008c4670c7a 0x1a7c00a85930b22 0x4406c82eb0fbe)) (q (w 0x1ddc004801302d6 0x43400287dd0006 0x1ccc01187890eca 0x3741e340158002) (w 0x5408784c11362 0x55c0b58011038e 0x1f7400187770026 0x243e2874d000a))) (q (q (w 0x8c3c48765021a 0x5c2008c0010e66 0x2343188641019a 0x3941ba866500a2) (w 0x1e6c027828f004e 0x1ddc3b2810d0022 0x119c01187890006 0x439980050fba)) (q (w 0x1c00487c50e9a 0x1e3a68001000a 0x3d409080d30511 0x27c2eb8629045e) (w 0x108c10f84b70c1a 0x23b40ac835f0736 0x5140a3803d02a6 0x119c31686ab0dc2)))))) (q (q (q (q (w 0xc3bb847b0256 0x439980050fba 0x1c15980230f12 0x2d414c81208007) (w 0x54c476815906c6 0x1aac3708147089e 0xc3e2812b0c5a 0x1f7423380230f12)) (q (w 0xacc0008733000a 0x2ac3b24003800e 0x8c3c487c5001e 0x439980050fba) (w 0x482004c79b0e9a 0x1e6c004804f051e 0x1d3401187890006 0x10426082da8007))) (q (q (w 0x1eaa004c09d001a 0x5e400580830282 0x74c38b817502ee 0x1d941b280a303be) (w 0x40c089810d0f72 0x1d3400380090006 0x1f7423380230f12 0xe0008733000a)) (q (w 0x119c0cc80ad0fbd 0x1ccc00180050fba 0x63413040078002 0x9bc05784f90336) (w 0x1c04e800d00d2 0x44c08687b90eca 0x1ccc01187890206 0xe6c4c240078002)))) (q (q (w 0x56407980f106c6 0xf40a9833f09f6 0x211c3708145028e 0x39433288670c62) (w 0x119c037809d051e 0x12d448187de8013 0x2423381bd0006 0x143ee8003000e)) (q (w 0x8c3c480010e66 0x1c004846701fe 0x1ccc00287dd0006 0x1187890002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h16 h53 h59 h92 h94 h95 h96 h111 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2014634 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z934,(R Z2089 u33 33),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z305,(R u96 Z1217 96),Z2285,Z3651⟩,⟨(R Z511 u66 66),(R (R Z1499 u95 95) u125 125),Z2610,Z3886⟩,⟨Z653,Z1867,(R (R Z2960 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z997 82),(R u34 Z2128 34),Z3375⟩,⟨Z336,Z1265,(R (R Z2328 u111 111) u125 125),Z3737⟩,⟨Z545,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2655,Z3918⟩,⟨Z677,(R u34 Z1924 34),Z2998,Z4063⟩⟩,⟨⟨Z184,Z1076,(R Z2195 u59 59),Z3465⟩,⟨Z401,(R u92 (R u82 Z1329 82) 92),Z2365,Z3787⟩,⟨Z574,Z1789,(R (R Z2776 u50 50) u53 53),Z3944⟩,⟨(R Z746 u16 16),Z1988,(R (R Z3118 u123 123) u128 128),Z4123⟩⟩,⟨⟨(R u65 Z231 65),(R Z1153 u55 55),(R u48 Z2236 48),Z3575⟩,⟨(R u65 Z446 65),(R u96 (R u92 Z1433 92) 96),(R u63 Z2401 63),Z3858⟩,⟨Z625,(R u34 Z1814 34),Z2878,Z3971⟩,⟨Z808,(R u48 Z2031 48),(R (R Z3224 u125 125) u128 128),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z948,Z2102,Z3321⟩,⟨Z310,(R u96 Z1226 96),Z2299,Z3680⟩,⟨Z516,Z1510,(R (R Z2620 u55 55) u59 59),Z3900⟩,⟨Z658,Z1882,Z2965,(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u82 Z1011 82) 92),(R u98 Z2145 98),Z3417⟩,⟨Z344,Z1277,(R u48 Z2332 48),Z3756⟩,⟨Z551,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2666,Z3924⟩,⟨Z699,(R u98 Z1938 98),(R Z3015 u114 114),Z4108⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1095 18),Z2205,Z3496⟩,⟨Z405,(R (R Z1366 u28 28) u59 59),(R Z2377 u112 112),Z3813⟩,⟨(R (R Z591 u16 16) u28 28),(R Z1794 u97 97),Z2799,Z3951⟩,⟨Z750,(R u119 Z2000 119),(R u63 Z3136 63),Z4130⟩⟩,⟨⟨(R u65 Z238 65),(R u119 Z1159 119),Z2252,Z3591⟩,⟨(R u65 Z452 65),(R u92 Z1444 92),(R u48 (R Z2457 u16 16) 48),Z3864⟩,⟨Z631,(R u98 Z1827 98),(R Z2884 u55 55),Z3979⟩,⟨(R u96 Z815 96),Z2056,(R (R Z3229 u94 94) u128 128),Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z963,(R Z2112 u97 97),Z3327⟩,⟨Z320,Z1236,Z2309,Z3703⟩,⟨Z520,(R u63 Z1568 63),(R u119 Z2633 119),Z3907⟩,⟨Z664,(R (R Z1901 u97 97) u117 117),Z2977,Z4049⟩⟩,⟨⟨Z139,Z1037,(R u98 Z2154 98),Z3437⟩,⟨Z351,(R Z1286 u81 81),(R u48 Z2343 48),Z3761⟩,⟨Z557,Z1764,Z2693,Z3934⟩,⟨(R Z718 u94 94),(R u98 Z1949 98),Z3085,Z4112⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1114 82),(R (R Z2219 u111 111) u123 123),Z3539⟩,⟨(R u1 Z421 1),(R u92 Z1375 92),(R u63 (R u48 Z2385 48) 63),Z3829⟩,⟨(R u92 Z610 92),Z1799,(R u127 (R u119 Z2840 119) 127),Z3958⟩,⟨(R Z771 u95 95),(R u48 Z2013 48),Z3182,Z4154⟩⟩,⟨⟨Z275,(R u119 Z1174 119),Z2269,Z3632⟩,⟨Z471,Z1471,(R u48 (R Z2461 u16 16) 48),Z3874⟩,⟨Z643,(R u98 Z1837 98),Z2919,Z4022⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2063 u112 112),(R u63 Z3240 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z967 u81 81),(R u34 Z2119 34),Z3337⟩,⟨Z331,Z1248,(R Z2324 u111 111),Z3722⟩,⟨Z531,(R u63 Z1573 63),Z2647,Z3914⟩,⟨Z668,(R u34 Z1911 34),(R Z2990 u50 50),Z4059⟩⟩,⟨⟨Z159,Z1063,(R u98 Z2161 98),Z3460⟩,⟨(R Z377 u16 16),(R u92 (R u82 Z1316 82) 92),Z2361,Z3765⟩,⟨Z562,Z1777,(R Z2699 u114 114),Z3938⟩,⟨(R Z722 u94 94),(R Z1979 u55 55),(R (R Z3096 u28 28) u59 59),(R (R Z4119 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1129,(R u48 Z2229 48),Z3560⟩,⟨(R u65 Z437 65),(R u96 (R u92 Z1426 92) 96),(R u63 Z2394 63),Z3837⟩,⟨Z619,(R u34 Z1803 34),(R u127 (R u119 Z2852 119) 127),Z3964⟩,⟨(R (R Z776 u95 95) u111 111),(R u48 Z2025 48),Z3198,(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨(R Z295 u66 66),Z1201,(R Z2275 u112 112),Z3639⟩,⟨Z497,(R (R Z1494 u94 94) u95 95),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3882⟩,⟨Z648,(R u98 Z1841 98),Z2947,Z4030⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2076,(R u63 Z3266 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z935,Z2091,Z3317⟩,⟨Z307,(R u96 Z1222 96),Z2286,Z3654⟩,⟨Z512,Z1506,(R (R Z2615 u55 55) u59 59),Z3895⟩,⟨Z654,(R (R Z1875 u33 33) u53 53),(R (R Z2961 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u82 Z998 82) 92),(R u34 Z2134 34),Z3395⟩,⟨Z340,Z1268,Z2329,Z3738⟩,⟨Z547,(R u98 Z1735 98),Z2656,Z3919⟩,⟨(R Z694 u16 16),(R u98 Z1932 98),Z3003,Z4064⟩⟩,⟨⟨Z185,(R u18 Z1083 18),(R Z2196 u59 59),Z3467⟩,⟨Z402,Z1341,Z2374,Z3789⟩,⟨(R Z587 u16 16),Z1790,(R (R Z2778 u50 50) u53 53),Z3945⟩,⟨(R Z747 u16 16),(R u119 Z1990 119),(R u63 Z3125 63),Z4127⟩⟩,⟨⟨(R u65 Z232 65),(R Z1154 u55 55),(R u48 Z2240 48),Z3577⟩,⟨(R u65 Z447 65),(R u96 (R u92 Z1437 92) 96),(R u63 Z2402 63),Z3860⟩,⟨Z627,(R u34 Z1815 34),(R Z2880 u55 55),Z3975⟩,⟨(R u96 Z809 96),Z2040,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z949,Z2103,Z3323⟩,⟨Z315,(R u96 Z1228 96),Z2300,Z3686⟩,⟨Z517,Z1519,(R u119 Z2621 119),Z3901⟩,⟨Z659,Z1887,Z2966,Z4046⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1012 82),(R u98 Z2148 98),Z3418⟩,⟨Z346,Z1280,(R u48 Z2333 48),Z3758⟩,⟨Z554,Z1746,(R Z2671 u50 50),Z3928⟩,⟨Z701,(R u98 Z1942 98),(R Z3016 u114 114),(R (R Z4109 u53 53) u117 117)⟩⟩,⟨⟨Z194,(R u82 Z1103 82),Z2211,Z3500⟩,⟨Z406,(R Z1367 u59 59),(R Z2378 u112 112),Z3816⟩,⟨(R u92 Z594 92),(R Z1795 u97 97),(R (R Z2800 u114 114) u117 117),Z3955⟩,⟨Z751,(R u119 Z2003 119),(R u63 Z3137 63),Z4131⟩⟩,⟨⟨(R u65 Z239 65),Z1161,Z2253,Z3596⟩,⟨Z455,Z1447,(R u48 (R Z2458 u16 16) 48),Z3866⟩,⟨Z632,(R u98 Z1828 98),(R u119 Z2889 119),Z3980⟩,⟨(R u96 Z817 96),(R Z2059 u112 112),(R u63 Z3232 63),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z964 u81 81),(R Z2114 u97 97),Z3328⟩,⟨Z328,Z1239,Z2311,Z3716⟩,⟨Z522,(R u63 Z1569 63),Z2636,Z3908⟩,⟨Z665,(R (R Z1903 u97 97) u117 117),Z2978,Z4053⟩⟩,⟨⟨Z141,(R (R Z1046 u17 17) u53 53),(R u98 Z2157 98),Z3439⟩,⟨Z352,Z1288,(R u48 Z2344 48),Z3762⟩,⟨Z558,(R Z1768 u33 33),(R Z2695 u114 114),(R (R Z3935 u53 53) u117 117)⟩,⟨Z719,(R u98 Z1950 98),(R Z3092 u59 59),Z4113⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3540⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R u63 (R u48 Z2388 48) 63),Z3830⟩,⟨(R u92 Z611 92),(R u34 Z1800 34),(R u127 (R u119 Z2841 119) 127),Z3959⟩,⟨(R (R Z773 u95 95) u111 111),(R u48 Z2016 48),Z3183,Z4155⟩⟩,⟨⟨Z276,(R Z1176 u95 95),(R Z2270 u112 112),Z3633⟩,⟨Z472,Z1472,Z2488,Z3875⟩,⟨Z645,(R u98 Z1838 98),Z2922,Z4024⟩,⟨(R u82 Z906 82),Z2064,(R u63 Z3246 63),(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z973 18),(R u34 Z2122 34),Z3339⟩,⟨Z332,Z1251,(R (R Z2325 u111 111) u125 125),Z3724⟩,⟨Z539,(R u96 (R u92 Z1649 92) 96),Z2652,Z3915⟩,⟨Z669,(R u34 Z1916 34),Z2992,(R (R Z4060 u53 53) u117 117)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1071 u81 81) u117 117),Z2170,Z3462⟩,⟨(R Z378 u16 16),(R u82 Z1322 82),Z2362,Z3773⟩,⟨Z563,Z1779,Z2753,Z3939⟩,⟨(R Z723 u94 94),(R Z1982 u55 55),(R u92 Z3112 92),Z4120⟩⟩,⟨⟨(R u65 Z225 65),Z1141,(R u48 Z2230 48),Z3561⟩,⟨(R u65 Z440 65),(R u96 (R u92 Z1427 92) 96),(R u63 Z2396 63),Z3848⟩,⟨Z620,(R u34 Z1810 34),(R u119 (R Z2855 u117 117) 119),Z3965⟩,⟨Z804,(R u48 Z2026 48),Z3200,(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1210 96),Z2276,Z3641⟩,⟨Z498,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3883⟩,⟨Z650,Z1850,Z2948,Z4032⟩,⟨Z917,Z2077,(R u63 (R u48 Z3267 48) 63),Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z936,Z2093,Z3318⟩,⟨Z308,(R u96 Z1223 96),Z2295,Z3661⟩,⟨Z513,Z1508,(R (R Z2616 u55 55) u59 59),Z3896⟩,⟨Z656,(R (R Z1877 u33 33) u53 53),(R Z2962 u123 123),Z4040⟩⟩,⟨⟨(R u65 Z125 65),(R u92 (R u82 Z1007 82) 92),(R u34 Z2135 34),Z3399⟩,⟨Z341,Z1273,(R u48 Z2330 48),Z3739⟩,⟨Z548,(R u98 Z1736 98),Z2664,Z3922⟩,⟨(R Z695 u16 16),(R u98 Z1936 98),Z3004,Z4103⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1089 18),Z2198,Z3488⟩,⟨Z403,(R (R Z1363 u28 28) u59 59),Z2375,Z3794⟩,⟨(R (R Z588 u16 16) u28 28),Z1792,Z2794,Z3949⟩,⟨(R Z748 u16 16),(R u119 Z1996 119),(R u63 Z3127 63),(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1155 u55 55),(R u48 Z2241 48),Z3578⟩,⟨(R u65 Z449 65),(R u96 (R u92 Z1438 92) 96),(R u48 Z2446 48),Z3861⟩,⟨Z628,Z1824,(R Z2881 u55 55),(R (R Z3976 u53 53) u117 117)⟩,⟨(R u96 Z811 96),Z2041,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4164⟩⟩⟩,⟨⟨⟨Z88,Z960,Z2106,Z3324⟩,⟨Z317,Z1231,Z2302,Z3688⟩,⟨Z518,Z1520,Z2623,Z3902⟩,⟨Z660,Z1893,Z2968,Z4047⟩⟩,⟨⟨(R u65 Z129 65),Z1023,(R u98 Z2151 98),Z3432⟩,⟨Z349,(R Z1282 u81 81),(R u48 Z2341 48),Z3759⟩,⟨Z555,Z1751,Z2681,Z3929⟩,⟨Z704,(R u98 Z1943 98),(R Z3017 u114 114),Z4110⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1108 82),(R (R Z2217 u111 111) u123 123),Z3524⟩,⟨(R u1 Z411 1),(R u92 Z1369 92),(R Z2379 u112 112),Z3823⟩,⟨(R u92 Z597 92),(R Z1796 u97 97),(R (R Z2802 u114 114) u117 117),(R (R Z3956 u53 53) u117 117)⟩,⟨Z752,(R Z2006 u111 111),(R u63 Z3140 63),Z4132⟩⟩,⟨⟨Z244,(R u119 Z1165 119),Z2257,Z3613⟩,⟨Z459,Z1466,(R u48 (R Z2459 u16 16) 48),Z3868⟩,⟨Z633,(R u98 Z1829 98),(R Z2911 u128 128),Z4017⟩,⟨(R u96 Z820 96),(R Z2061 u112 112),(R u63 Z3236 63),(R u96 Z820 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z965 u81 81),(R Z2115 u97 97),Z3333⟩,⟨Z329,Z1242,Z2320,Z3718⟩,⟨Z524,(R u63 Z1571 63),(R u119 Z2639 119),Z3912⟩,⟨Z666,(R u34 Z1906 34),Z2984,Z4054⟩⟩,⟨⟨Z146,Z1051,(R u98 Z2158 98),Z3445⟩,⟨Z353,(R u18 Z1296 18),(R u48 Z2345 48),Z3763⟩,⟨Z559,(R Z1769 u33 33),(R Z2696 u114 114),Z3936⟩,⟨(R Z720 u94 94),Z1958,(R (R Z3093 u28 28) u59 59),Z4114⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨(R u1 Z424 1),(R u96 (R u92 Z1421 92) 96),(R u63 (R u48 Z2390 48) 63),Z3831⟩,⟨Z613,(R u34 Z1801 34),(R u127 (R u119 Z2849 119) 127),Z3960⟩,⟨(R (R Z774 u95 95) u111 111),(R u48 Z2019 48),Z3194,Z4156⟩⟩,⟨⟨Z281,Z1182,(R Z2272 u112 112),Z3635⟩,⟨(R Z484 u2 2),Z1473,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3880⟩,⟨Z646,(R u98 Z1839 98),(R Z2935 u59 59),Z4028⟩,⟨(R u82 Z907 82),Z2065,(R u63 (R (R Z3247 u55 55) u59 59) 63),(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z983 18),(R u34 Z2125 34),Z3341⟩,⟨Z333,(R Z1260 u17 17),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨Z542,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2653,Z3916⟩,⟨Z670,(R u34 Z1917 34),Z2995,Z4061⟩⟩,⟨⟨Z173,(R (R Z1072 u81 81) u117 117),(R Z2191 u59 59),Z3463⟩,⟨Z381,(R u82 Z1323 82),Z2363,Z3774⟩,⟨Z564,Z1780,Z2767,Z3940⟩,⟨Z724,(R Z1983 u55 55),(R u92 Z3113 92),Z4121⟩⟩,⟨⟨(R u65 Z226 65),Z1146,Z2233,Z3572⟩,⟨(R u65 Z441 65),(R u92 Z1430 92),(R u63 Z2398 63),Z3849⟩,⟨Z621,(R u34 Z1811 34),Z2859,Z3969⟩,⟨Z805,(R u48 Z2028 48),Z3201,(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨Z300,(R u96 Z1213 96),Z2282,Z3642⟩,⟨(R Z509 u66 66),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2594,Z3884⟩,⟨Z651,Z1852,Z2958,Z4033⟩,⟨Z922,Z2083,(R u63 Z3269 63),Z922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z941 u17 17),Z2096,Z3319⟩,⟨Z309,(R u96 Z1225 96),Z2297,Z3663⟩,⟨Z515,Z1509,(R (R Z2619 u55 55) u59 59),Z3897⟩,⟨Z657,Z1880,(R (R Z2964 u123 123) u125 125),Z4044⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R u82 Z1010 82) 92),(R u34 Z2137 34),Z3412⟩,⟨Z343,Z1274,(R u48 Z2331 48),Z3745⟩,⟨Z550,(R u98 Z1739 98),Z2665,Z3923⟩,⟨(R Z697 u16 16),(R u98 Z1937 98),(R Z3013 u114 114),Z4104⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1094 18),Z2200,Z3495⟩,⟨Z404,(R (R Z1364 u28 28) u59 59),(R Z2376 u112 112),Z3800⟩,⟨(R (R Z590 u16 16) u28 28),(R Z1793 u97 97),Z2795,Z3950⟩,⟨(R Z749 u16 16),Z1997,(R u63 Z3128 63),Z4129⟩⟩,⟨⟨(R u65 Z237 65),Z1158,(R u48 Z2242 48),Z3579⟩,⟨(R u65 Z450 65),(R u96 (R u92 Z1439 92) 96),(R u48 Z2456 48),Z3863⟩,⟨Z630,(R u98 Z1826 98),(R Z2883 u55 55),Z3977⟩,⟨Z814,Z2044,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z961,Z2109,Z3325⟩,⟨Z318,Z1235,Z2307,Z3697⟩,⟨Z519,(R u63 Z1566 63),(R u119 Z2632 119),Z3906⟩,⟨Z663,(R (R Z1899 u97 97) u117 117),Z2969,Z4048⟩⟩,⟨⟨(R u65 Z130 65),Z1025,(R u98 Z2152 98),Z3434⟩,⟨Z350,(R Z1285 u81 81),(R u48 Z2342 48),Z3760⟩,⟨Z556,Z1763,Z2690,Z3930⟩,⟨Z712,(R u98 Z1948 98),Z3071,Z4111⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1109 82),(R Z2218 u111 111),Z3525⟩,⟨(R u1 Z414 1),(R u92 Z1370 92),(R Z2381 u112 112),Z3826⟩,⟨(R u92 Z601 92),(R Z1798 u97 97),(R u127 (R u119 Z2837 119) 127),Z3957⟩,⟨Z755,Z2011,Z3177,(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨(R Z270 u2 2),(R u119 Z1171 119),Z2258,Z3620⟩,⟨Z460,Z1470,(R u48 (R Z2460 u16 16) 48),Z3873⟩,⟨Z634,(R u98 Z1836 98),Z2912,Z4018⟩,⟨(R Z825 u112 112),(R Z2062 u112 112),(R u63 Z3239 63),(R Z825 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z966 u81 81),(R Z2116 u97 97),Z3335⟩,⟨Z330,Z1247,(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨Z529,(R u63 Z1572 63),(R Z2644 u123 123),(R (R Z3913 u53 53) u117 117)⟩,⟨Z667,(R u34 Z1910 34),(R Z2989 u50 50),Z4055⟩⟩,⟨⟨Z158,Z1057,(R u98 Z2160 98),Z3458⟩,⟨Z365,(R u18 Z1297 18),Z2354,Z3764⟩,⟨Z561,(R Z1770 u33 33),(R Z2697 u114 114),Z3937⟩,⟨(R Z721 u94 94),Z1962,(R (R Z3094 u28 28) u59 59),Z4118⟩⟩,⟨⟨(R u1 Z211 1),(R Z1126 u94 94),Z2223,Z3553⟩,⟨(R u1 Z426 1),(R u96 (R u92 Z1425 92) 96),(R u63 (R u48 Z2392 48) 63),Z3835⟩,⟨Z618,(R u34 Z1802 34),(R u127 (R u119 Z2850 119) 127),Z3963⟩,⟨(R (R Z775 u95 95) u111 111),(R u48 Z2020 48),Z3196,Z4157⟩⟩,⟨⟨Z293,Z1192,(R Z2274 u112 112),Z3637⟩,⟨Z486,Z1490,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3881⟩,⟨Z647,(R u98 Z1840 98),(R Z2938 u59 59),(R (R Z4029 u53 53) u117 117)⟩,⟨(R u82 Z910 82),Z2071,(R u63 Z3265 63),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z986 18),(R u34 Z2126 34),Z3351⟩,⟨Z335,Z1262,(R Z2327 u125 125),Z3735⟩,⟨Z543,(R u34 Z1720 34),Z2654,Z3917⟩,⟨Z671,(R u34 Z1922 34),Z2997,Z4062⟩⟩,⟨⟨Z174,(R (R Z1075 u81 81) u117 117),(R Z2193 u59 59),Z3464⟩,⟨Z400,(R u92 (R u82 Z1328 82) 92),Z2364,Z3784⟩,⟨Z565,Z1781,Z2768,Z3943⟩,⟨Z735,(R u119 Z1987 119),(R u92 Z3117 92),Z4122⟩⟩,⟨⟨(R u65 Z227 65),(R Z1151 u55 55),(R u48 Z2235 48),Z3574⟩,⟨(R u65 Z443 65),(R u96 (R u92 Z1432 92) 96),(R u63 Z2399 63),Z3854⟩,⟨Z622,(R u34 Z1812 34),Z2872,Z3970⟩,⟨(R u96 Z806 96),(R u48 Z2029 48),Z3220,(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨Z304,(R u96 Z1216 96),Z2283,Z3644⟩,⟨(R Z510 u66 66),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2604,Z3885⟩,⟨Z652,Z1854,(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨Z924,(R Z2088 u33 33),(R u63 (R u48 Z3270 48) 63),Z924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
