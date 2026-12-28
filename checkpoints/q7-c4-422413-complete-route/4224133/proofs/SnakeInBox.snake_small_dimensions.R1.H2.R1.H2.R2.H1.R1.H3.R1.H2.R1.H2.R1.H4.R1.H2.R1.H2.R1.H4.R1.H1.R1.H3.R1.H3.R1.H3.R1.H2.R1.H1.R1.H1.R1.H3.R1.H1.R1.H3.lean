import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2260319 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62128917192783) (lf 3506535) (lf 9518817198302440800262)) (node (lf 53328528777233) (lf 138553499222220) (lf 15435874332) (lf 53328528777233)) (node (lf 792729753094504590) (lf 139104127639725) (lf 16107044922) (lf 792729753094504590)) (node (lf 4094124083) (lf 1121530463204868280) (lf 138554572243056) (lf 4094124083))) (node (node (lf 900812294652502150) (lf 12470512450370236071954) (lf 3506553) (lf 900812294652502150)) (node (lf 1876137) (lf 1876195) (lf 15033720928) (lf 1876137)) (node (lf 16174686381) (lf 1657386792527724592) (lf 16107724912) (lf 16174686381)) (node (lf 680003) (lf 3326211) (lf 680003) (lf 680003))) (node (node (lf 114908697059465) (lf 135254427492502) (lf 123154966773776) (lf 114908697059465)) (node (lf 8486322021408760414342) (lf 9076870068535266394310) (lf 117659421818926) (lf 8486322021408760414342)) (node (lf 12685058227) (lf 112434676543674628493180980) (lf 15369683030) (lf 12685058227)) (node (lf 118211393167559) (lf 3359031) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 12282159239) (lf 136904298930389) (lf 123155503644696) (lf 12282159239)) (node (lf 1417261) (lf 9150634525732254580904) (lf 15369420854) (lf 1417261)) (node (lf 1107986125593821334) (lf 16577650871) (lf 16108003440) (lf 1107986125593821334)) (node (lf 15638012041) (lf 3359063) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 1543626759) (lf 132505178595533) (lf 3375473) (lf 1543626759)) (node (lf 417827) (lf 193520556703776) (lf 16912449564) (lf 417827)) (node (lf 1071952929991475342) (lf 16175194347) (lf 13825065027) (lf 1071952929991475342)) (node (lf 33539064438813) (lf 942187) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 1171471) (lf 16443449557) (lf 3383707) (lf 1171471)) (node (lf 1026919682631073954) (lf 1892455) (lf 15704809578) (lf 1026919682631073954)) (node (lf 8855234388183685070992) (lf 1085498367919390896) (lf 16912449603) (lf 8855234388183685070992)) (node (lf 696397) (lf 3514795) (lf 696397) (lf 696397))) (node (node (lf 936845489248239752) (lf 66526963769431) (lf 131951059927056) (lf 936845489248239752)) (node (lf 15637749927) (lf 66528037642343) (lf 126455514972206) (lf 15637749927)) (node (lf 12685058197) (lf 139104933028021) (lf 133055269191766) (lf 12685058197)) (node (lf 127008023044231) (lf 3391803) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 963870386017198214) (lf 123709622395033) (lf 131951596797976) (lf 963870386017198214)) (node (lf 11611234445) (lf 131407546245347) (lf 133053121708086) (lf 11611234445)) (node (lf 66524279136281) (lf 1693419988130267224) (lf 16913309820) (lf 66524279136281)) (node (lf 1941709) (lf 3318163) (lf 1941709) (lf 1941709)))) (node (node (node (lf 11208351879) (lf 132506252353741) (lf 3506545) (lf 11208351879)) (node (lf 1466531) (lf 106994141370980030466244642) (lf 12215148598) (lf 1466531)) (node (lf 62125695688745) (lf 16040943847) (lf 15033172035) (lf 62125695688745)) (node (lf 12685090993) (lf 8389566573) (lf 12685090993) (lf 12685090993))) (node (node (lf 13892722831) (lf 1761367) (lf 10939924496) (lf 13892722831)) (node (lf 100617059377319) (lf 1612345298024710182) (lf 16643981347) (lf 100617059377319)) (node (lf 133602945179827) (lf 7852679219) (lf 126457662455886) (lf 133602945179827)) (node (lf 1679561) (lf 3178789) (lf 1679561) (lf 1679561))) (node (node (lf 14228553877) (lf 66526963769369) (lf 10200776728) (lf 14228553877)) (node (lf 15637881001) (lf 132506789404873) (lf 136351119769646) (lf 15637881001)) (node (lf 1396146674501828630) (lf 16712130791) (lf 126458870415456) (lf 1396146674501828630)) (node (lf 14027399367) (lf 3195211) (lf 14027399367) (lf 14027399367))) (node (node (lf 972861642219094152) (lf 9150593986187708924056) (lf 1335324) (lf 972861642219094152)) (node (lf 15906250925) (lf 129758144512170) (lf 1597498) (lf 15906250925)) (node (lf 12416639129) (lf 136905775554793) (lf 136354877866086) (lf 12416639129)) (node (lf 1504246261309030414) (lf 3490145) (lf 1504246261309030414) (lf 1504246261309030414)))) (node (node (node (lf 13356032135) (lf 123709085524113) (lf 3375481) (lf 13356032135)) (node (lf 1417379) (lf 8929278099347788546210) (lf 1597603) (lf 1417379)) (node (lf 11879702697) (lf 16040911023) (lf 15436636262) (lf 11879702697)) (node (lf 1507504) (lf 139104597409980) (lf 1507504) (lf 1507504))) (node (node (lf 13892968591) (lf 1540278906820018198) (lf 9664225296) (lf 13892968591)) (node (lf 127005875364007) (lf 131407277777063) (lf 11677417518) (lf 127005875364007)) (node (lf 7852171315) (lf 135256306770098) (lf 136353267253326) (lf 7852171315)) (node (lf 1026937276964864194) (lf 3440943) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 47832447000599) (lf 123709622509769) (lf 10201022488) (lf 47832447000599)) (node (lf 129204361732267) (lf 136905372803273) (lf 13087719478) (lf 129204361732267)) (node (lf 828762948696850582) (lf 16577880279) (lf 136354475212896) (lf 828762948696850582)) (node (lf 15638077641) (lf 3457359) (lf 15638077641) (lf 15638077641))) (node (node (lf 1279055281669775372) (lf 2072789) (lf 13825064988) (lf 1279055281669775372)) (node (lf 1360113478899417126) (lf 139104396091627) (lf 827450) (lf 1360113478899417126)) (node (lf 12416524441) (lf 1121531563521933496) (lf 136355146301546) (lf 12416524441)) (node (lf 130855844044942) (lf 3342691) (lf 130855844044942) (lf 130855844044942))))) (node (node (node (node (lf 1335431) (lf 53331750412305) (lf 3539303) (lf 1335431)) (node (lf 53328528744465) (lf 1843297) (lf 15704342556) (lf 53328528744465)) (node (lf 1071953480082866342) (lf 139104396091565) (lf 16241279034) (lf 1071953480082866342)) (node (lf 4094124075) (lf 1024115) (lf 136355683172466) (lf 4094124075))) (node (node (lf 1006739467) (lf 1744981) (lf 3187075) (lf 1006739467)) (node (lf 1482925) (lf 1908965) (lf 1876131) (lf 1482925)) (node (lf 11879653521) (lf 1657386792259289136) (lf 16241942642) (lf 11879653521)) (node (lf 811075) (lf 3350935) (lf 811075) (lf 811075))) (node (node (lf 936828446616682632) (lf 1108004270018969750) (lf 15369109520) (lf 936828446616682632)) (node (lf 3825606697) (lf 9076870068535266394278) (lf 123156980039726) (lf 3825606697)) (node (lf 16443154611) (lf 139104933028083) (lf 126458199326806) (lf 16443154611)) (node (lf 127008023060679) (lf 3473719) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14429642887) (lf 123709622493337) (lf 15369175064) (lf 14429642887)) (node (lf 7315267629) (lf 9150666052578913616040) (lf 126456051843126) (lf 7315267629)) (node (lf 1515577) (lf 9150697582724241866934) (lf 16242221170) (lf 1515577)) (node (lf 12175328511995280900106) (lf 3473751) (lf 12175328511995280900106) (lf 12175328511995280900106)))) (node (node (node (lf 9597689991) (lf 114912858316945) (lf 3441009) (lf 9597689991)) (node (lf 811043) (lf 1585320401054597152) (lf 11677319203) (lf 811043)) (node (lf 1450033) (lf 16175194343) (lf 13826023502) (lf 1450033)) (node (lf 16980091061) (lf 942139) (lf 16980091061) (lf 16980091061))) (node (node (lf 43433863553039) (lf 14564368533) (lf 83572547584016) (lf 43433863553039)) (node (lf 1368103) (lf 1612345848116297798) (lf 16107044899) (lf 1368103)) (node (lf 32439284441139) (lf 1085498367650955440) (lf 16913031292) (lf 32439284441139)) (node (lf 1646787) (lf 3547567) (lf 1646787) (lf 1646787))) (node (node (lf 5570207763) (lf 53332287348761) (lf 133050571571216) (lf 5570207763)) (node (lf 12416589993) (lf 62129454243881) (lf 128654538260526) (lf 12416589993)) (node (lf 16443220149) (lf 9150688575524852891828) (lf 136353804124246) (lf 16443220149)) (node (lf 7896134315035445444742) (lf 3522875) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 1253401) (lf 136904298930329) (lf 133051108442136) (lf 1253401)) (node (lf 15906218155) (lf 130857723322594) (lf 136351656640566) (lf 15906218155)) (node (lf 12416639157) (lf 1693419988130267192) (lf 128658296356966) (lf 12416639157)) (node (lf 1695823) (lf 3375457) (lf 1695823) (lf 1695823)))) (node (node (node (lf 13355835527) (lf 123709085556881) (lf 3277173) (lf 13355835527)) (node (lf 1859747) (lf 133606435250403) (lf 1335354) (lf 1859747)) (node (lf 62125695688721) (lf 16040943823) (lf 15033983072) (lf 62125695688721)) (node (lf 12617973936) (lf 16980549869) (lf 12617973936) (lf 12617973936))) (node (node (lf 11745222791) (lf 1540279456911474758) (lf 95667175669776) (lf 11745222791)) (node (lf 96218610196615) (lf 131407277777123) (lf 16644333688) (lf 96218610196615)) (node (lf 100067639189666) (lf 135806129692899) (lf 128656685744206) (lf 100067639189666)) (node (lf 1745097) (lf 3326245) (lf 1745097) (lf 1745097))) (node (node (lf 1237015) (lf 123709622509781) (lf 10939990040) (lf 1237015)) (node (lf 1400875) (lf 132506789404841) (lf 138550143057966) (lf 1400875)) (node (lf 1396146674501730326) (lf 16712130775) (lf 128657893703776) (lf 1396146674501730326)) (node (lf 14564270279) (lf 3342667) (lf 14564270279) (lf 14564270279))) (node (node (lf 972878684850667668) (lf 1843413) (lf 12214255644) (lf 972878684850667668)) (node (lf 12684992653) (lf 130857656139946) (lf 13825065018) (lf 12684992653)) (node (lf 16711622839) (lf 136905775325369) (lf 138553901154406) (lf 16711622839)) (node (lf 1504245711217672206) (lf 3514795) (lf 1504245711217672206) (lf 1504245711217672206)))) (node (node (node (lf 92919001325703) (lf 132505178546321) (lf 3424633) (lf 92919001325703)) (node (lf 1482915) (lf 827491) (lf 13825761358) (lf 1482915)) (node (lf 11879702673) (lf 16040714415) (lf 15704342595) (lf 11879702673)) (node (lf 1597507) (lf 2023663) (lf 1597507) (lf 1597507))) (node (node (lf 927837190414786694) (lf 119311441649815) (lf 13087408144) (lf 927837190414786694)) (node (lf 127005875298439) (lf 128108608413863) (lf 11677491246) (lf 127005875298439)) (node (lf 7852204085) (lf 134156727894194) (lf 138552290541646) (lf 7852204085)) (node (lf 1630279) (lf 3506479) (lf 1630279) (lf 1630279))) (node (node (lf 10268893319) (lf 136904298930391) (lf 13087473688) (lf 10268893319)) (node (lf 95669055742114) (lf 136905372803241) (lf 113261912113206) (lf 95669055742114)) (node (lf 1107986675685277862) (lf 16577880247) (lf 138553498501216) (lf 1107986675685277862)) (node (lf 14027399305) (lf 3490127) (lf 14027399305) (lf 14027399305))) (node (node (lf 1228942) (lf 2072781) (lf 14362001436) (lf 1228942)) (node (lf 1360113478899417102) (lf 132507057873101) (lf 1876026) (lf 1360113478899417102)) (node (lf 16711622825) (lf 1121531563521802424) (lf 138554169589866) (lf 16711622825)) (node (lf 1071971074416623758) (lf 3359079) (lf 1071971074416623758) (lf 1071971074416623758))))) (node (node (node (node (lf 1597575) (lf 62127843434513) (lf 3342701) (lf 1597575)) (node (lf 1335331) (lf 193520556769360) (lf 16107044892) (lf 1335331)) (node (lf 1071953480082866318) (lf 8855504637150434525356) (lf 16643981370) (lf 1071953480082866318)) (node (lf 3959840811) (lf 1024107) (lf 138554706460786) (lf 3959840811))) (node (node (lf 5033287691) (lf 7852433491) (lf 3219847) (lf 5033287691)) (node (lf 1876141) (lf 1941733) (lf 15435874339) (lf 1876141)) (node (lf 16174686377) (lf 1085498367919587536) (lf 16643981379) (lf 16174686377)) (node (lf 1630403) (lf 3449251) (lf 1630403) (lf 1630403))) (node (node (lf 7674638247921714299016) (lf 135254360244374) (lf 126453501706256) (lf 7674638247921714299016)) (node (lf 11879653543) (lf 9076870067985174806694) (lf 11677769774) (lf 11879653543)) (node (lf 12685090997) (lf 136905641320629) (lf 128657222615126) (lf 12685090997)) (node (lf 127008023109831) (lf 3506487) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 14429905047) (lf 136903762026649) (lf 126454038577176) (lf 14429905047)) (node (lf 11879686315) (lf 1925227) (lf 128655075131446) (lf 11879686315)) (node (lf 66524279136309) (lf 2039929) (lf 16644874360) (lf 66524279136309)) (node (lf 7315497035) (lf 3490135) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 11208302727) (lf 132505178595529) (lf 3457393) (lf 11208302727)) (node (lf 1368227) (lf 15101264080) (lf 11678277678) (lf 1368227)) (node (lf 26941189365777) (lf 16175194319) (lf 14362001475) (lf 26941189365777)) (node (lf 16980091053) (lf 876603) (lf 16980091053) (lf 16980091053))) (node (node (lf 9731956871) (lf 2007253) (lf 9663905808) (lf 9731956871)) (node (lf 56628540203047) (lf 1612345848116297766) (lf 16107462768) (lf 56628540203047)) (node (lf 32439284424723) (lf 1990771) (lf 123159127523406) (lf 32439284424723)) (node (lf 1679555) (lf 3522841) (lf 1679555) (lf 1679555))) (node (node (lf 5570224147) (lf 66526426882073) (lf 136349106503696) (lf 5570224147)) (node (lf 11879653513) (lf 66528037642281) (lf 131953073193006) (lf 11879653513)) (node (lf 1499191) (lf 9298276040562678857908) (lf 138552827412566) (lf 1499191)) (node (lf 8486430125394151096454) (lf 3350935) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 84628054252200188107210772) (lf 136903761928345) (lf 136349643374616) (lf 84628054252200188107210772)) (node (lf 12685025453) (lf 1071986469458690218) (lf 138550679928886) (lf 12685025453)) (node (lf 136901614297269) (lf 1693419988130136120) (lf 131956831289446) (lf 136901614297269)) (node (lf 1504246261309063238) (lf 3440993) (lf 1504246261309063238) (lf 1504246261309063238)))) (node (node (node (lf 11208417415) (lf 132505178579089) (lf 3309941) (lf 11208417415)) (node (lf 10773348927599370633250) (lf 8634112179769926238370) (lf 1597475) (lf 10773348927599370633250)) (node (lf 11879702701) (lf 16040943791) (lf 1876163) (lf 11879702701)) (node (lf 1540280) (lf 16980549821) (lf 1540280) (lf 1540280))) (node (node (lf 13892706439) (lf 1540279456911474710) (lf 100065222246416) (lf 13892706439)) (node (lf 127005875314855) (lf 135805324288227) (lf 16912449571) (lf 127005875314855)) (node (lf 133052988022946) (lf 135256306770146) (lf 131955220676686) (lf 133052988022946)) (node (lf 1876169) (lf 3211559) (lf 1876169) (lf 1876169))) (node (node (lf 47830433718291) (lf 136903762043093) (lf 95667712540696) (lf 47830433718291)) (node (lf 32438747504683) (lf 136904835915977) (lf 12214288438) (lf 32438747504683)) (node (lf 1396146124410372118) (lf 16712130743) (lf 131956428636256) (lf 1396146124410372118)) (node (lf 15638012103) (lf 3359055) (lf 15638012103) (lf 15638012103))) (node (node (lf 972878684850667656) (lf 1843405) (lf 475164) (lf 972878684850667656)) (node (lf 1433647) (lf 1941613) (lf 14362001466) (lf 1433647)) (node (lf 12416622745) (lf 136905641238713) (lf 131957099724906) (lf 12416622745)) (node (lf 131405532684431) (lf 3539297) (lf 131405532684431) (lf 131405532684431)))) (node (node (node (lf 110512261177481) (lf 8855446076609772716176) (lf 3449251) (lf 110512261177481)) (node (lf 1417385) (lf 893029) (lf 14362001443) (lf 1417385)) (node (lf 16174686383) (lf 1974385) (lf 15705071722) (lf 16174686383)) (node (lf 581699) (lf 2015470) (lf 581699) (lf 581699))) (node (node (lf 1187857) (lf 135804116066455) (lf 113259361976336) (lf 1187857)) (node (lf 6715398561535624495238) (lf 131407143526567) (lf 13087653934) (lf 6715398561535624495238)) (node (lf 7852236853) (lf 135256239521970) (lf 123159664394326) (lf 7852236853)) (node (lf 56630687948871) (lf 3522863) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 12282175639) (lf 136903762043081) (lf 113259898847256) (lf 12282175639)) (node (lf 128654404575394) (lf 136904835670185) (lf 117659958689846) (lf 128654404575394)) (node (lf 1107986675685277846) (lf 16577781975) (lf 15436914790) (lf 1107986675685277846)) (node (lf 15638143177) (lf 3293523) (lf 15638143177) (lf 15638143177))) (node (node (lf 18143888220177) (lf 16980386005) (lf 15033171996) (lf 18143888220177)) (node (lf 1360113478899384334) (lf 132507057873069) (lf 15435874362) (lf 1360113478899384334)) (node (lf 16711622809) (lf 9187586568371679461560) (lf 133057014022256) (lf 16711622809)) (node (lf 130855776862350) (lf 3424615) (lf 130855776862350) (lf 130855776862350))))) (node (node (node (node (lf 13020446854) (lf 62128917192721) (lf 3285391) (lf 13020446854)) (node (lf 319523) (lf 193520556769312) (lf 16241279004) (lf 319523)) (node (lf 1071953480082833550) (lf 9298240007367613317292) (lf 16912449594) (lf 1071953480082833550)) (node (lf 1414163272303001642) (lf 1024059) (lf 138555109113976) (lf 1414163272303001642))) (node (node (lf 13691617421) (lf 1777877) (lf 3416479) (lf 13691617421)) (node (lf 1876149) (lf 2007269) (lf 15436374118) (lf 1876149)) (node (lf 16174686353) (lf 1085498367919587504) (lf 16644595832) (lf 16174686353)) (node (lf 1859779) (lf 3482023) (lf 1859779) (lf 1859779))) (node (node (lf 936845489248256140) (lf 1777753) (lf 128652524994576) (lf 936845489248256140)) (node (lf 12416524455) (lf 1908841) (lf 15369355310) (lf 12416524455)) (node (lf 16443187381) (lf 139104664576181) (lf 131955757547606) (lf 16443187381)) (node (lf 118211393151111) (lf 3522871) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 118209782145159) (lf 136904298930377) (lf 128653061865496) (lf 118209782145159)) (node (lf 12684992683) (lf 7315742795) (lf 131953610063926) (lf 12684992683)) (node (lf 66524279136297) (lf 66528306077753) (lf 16912449637) (lf 66524279136297)) (node (lf 1712333) (lf 3539287) (lf 1712333) (lf 1712333)))) (node (node (node (lf 10134610055) (lf 114912858284177) (lf 3482023) (lf 10134610055)) (node (lf 1400995) (lf 1859683) (lf 12214255651) (lf 1400995)) (node (lf 62125695688749) (lf 16175194287) (lf 14362894422) (lf 62125695688749)) (node (lf 138551150149804) (lf 2072701) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 11745239183) (lf 1745045) (lf 9663963152) (lf 11745239183)) (node (lf 88859811120682653817520134) (lf 1612345848116068390) (lf 16241680498) (lf 88859811120682653817520134)) (node (lf 92487031319405306755432466) (lf 7852679251) (lf 15369617486) (lf 92487031319405306755432466)) (node (lf 1745091) (lf 3522845) (lf 1745091) (lf 1745091))) (node (node (lf 5570453523) (lf 66526963769429) (lf 138548129792016) (lf 5570453523)) (node (lf 15637815465) (lf 136905372803303) (lf 133052584837166) (lf 15637815465)) (node (lf 1396146674501828646) (lf 16712130803) (lf 15369764960) (lf 1396146674501828646)) (node (lf 8486466154191170060422) (lf 3547567) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 828746454143238280) (lf 8265118743802991411352) (lf 138548666662936) (lf 828746454143238280)) (node (lf 11879686285) (lf 130857723322538) (lf 548922) (lf 11879686285)) (node (lf 12416639145) (lf 1693419987324829752) (lf 133056342933606) (lf 12416639145)) (node (lf 1504246261309063182) (lf 3473761) (lf 1504246261309063182) (lf 1504246261309063182)))) (node (node (node (lf 13355901063) (lf 132506252353737) (lf 3342709) (lf 13355901063)) (node (lf 1384611) (lf 8929260084949279064226) (lf 1335363) (lf 1384611)) (node (lf 132503030849709) (lf 16040911055) (lf 15435874371) (lf 132503030849709)) (node (lf 1540272) (lf 16980484285) (lf 1540272) (lf 1540272))) (node (node (lf 113811198697607) (lf 1540279456911376406) (lf 9664151568) (lf 113811198697607)) (node (lf 100617059360903) (lf 128108608643239) (lf 16912769148) (lf 100617059360903)) (node (lf 1482805) (lf 1108019665061036210) (lf 133054732320846) (lf 1482805)) (node (lf 1876181) (lf 3408175) (lf 1876181) (lf 1876181))) (node (node (lf 30238247673863) (lf 119311441764505) (lf 100065759117336) (lf 30238247673863)) (node (lf 32438747488267) (lf 136904835915945) (lf 12214362166) (lf 32438747488267)) (node (lf 101717107957911) (lf 16577880295) (lf 133055940280416) (lf 101717107957911)) (node (lf 14564335817) (lf 3440975) (lf 14564335817) (lf 14564335817))) (node (node (lf 972878684850651272) (lf 2072801) (lf 1597468) (lf 972878684850651272)) (node (lf 26941189316623) (lf 110016824868412175078228012) (lf 15033172026) (lf 26941189316623)) (node (lf 16711622837) (lf 1121531563521933528) (lf 133056611369066) (lf 16711622837)) (node (lf 130855844044998) (lf 3260771) (lf 130855844044998) (lf 130855844044998)))) (node (node (node (lf 900812294115631238) (lf 47834460741651) (lf 3473785) (lf 900812294115631238)) (node (lf 1482921) (lf 958565) (lf 14362632278) (lf 1482921)) (node (lf 11879686289) (lf 1657386792527921232) (lf 16107044931) (lf 11879686289)) (node (lf 614467) (lf 3162371) (lf 614467) (lf 614467))) (node (node (lf 97316511015049) (lf 135254427492550) (lf 117657408552976) (lf 97316511015049)) (node (lf 8486285992611741450374) (lf 135805190037703) (lf 113261375242286) (lf 8486285992611741450374)) (node (lf 12416622771) (lf 2007157) (lf 14362124374) (lf 12416622771)) (node (lf 47834057990151) (lf 3309875) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 14429659287) (lf 119311441666201) (lf 117657945423896) (lf 14429659287)) (node (lf 128654538793122) (lf 8855486620552901755048) (lf 123157516910646) (lf 128654538793122)) (node (lf 1107986675685179542) (lf 16577781943) (lf 15705350250) (lf 1107986675685179542)) (node (lf 14564270217) (lf 3342675) (lf 14564270217) (lf 14564270217))) (node (node (lf 53328528777241) (lf 16980385997) (lf 1875996) (lf 53328528777241)) (node (lf 1360112928808026126) (lf 139104127639757) (lf 15704342586) (lf 1360112928808026126)) (node (lf 9150418326558640242840) (lf 1121531562716496056) (lf 136355548954736) (lf 9150418326558640242840)) (node (lf 1712209) (lf 3457383) (lf 1712209) (lf 1712209))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162622081130985 0x7b214ec29d05ed 0x75c0dc42f78402 0x7f40e881f88b17) (w 0xfee21483fa8b1b 0x163e2a882c90ab1 0x102a2c8c41d0835 0xc8c2c9c41b083a)) (q (w 0x165e14982c08b2b 0xfb212fc25f0371 0xa2c20dc41b083a 0xda22cdc36d0b33) (w 0x10a420c459d8592 0x16861fd84188b3f 0xf021ffc3a707fd 0x69c175459f8b3e))) (q (q (w 0x169606482e28b47 0x6e22d3c4290811 0x1ea105c20b041e 0x17c120420f80b6) (w 0x8a611483348b53 0x4ca2d5c1470699 0x3ac1cc413f827e 0xbe419245ad81ce)) (q (w 0x16c61a183388b5f 0xa322d9c2f905d5 0xd741ce45b584d2 0x16e602f807a8b6f) (w 0x16ee287849f000d 0x124626c8491000d 0x16f625b852b000d 0xe021ecc40f07b1)))) (q (q (q (w 0xa9c2b2817d04d6 0x4940cc440f8546 0x170610b828c8b7f 0xeec1edc3f307b5) (w 0xf2621383c88777 0x109e2508513000d 0x124e2788493000d 0x664289c0ed031d)) (q (w 0x9f40dc45c3832a 0x3c40cb427d84fe 0x95e12b825e84ff 0x1a12fc359047d) (w 0x10a41e044a38946 0xea61d483c48783 0x10641f0c42907c1 0x5c402e806e8b8b))) (q (q (w 0xef61d583bc8b8f 0x17260c68115032d 0x13aa2e5c27b0371 0x13ae26f84dd0492) (w 0x2a22e6c3e107d5 0x127c05445cf822a 0x12dc054449f8a82 0x6340cb44b78ad2)) (q (w 0x2541d183b28ba3 0xece1ad839c8747 0x173a2e9c34306f5 0xa9c19b45cf8232) (w 0x2440b045d58542 0x6941224161811a 0x17661a183368baf 0xaba214c42907a9))))) (q (q (q (q (w 0xd0c1bb45db87fa 0xe942ed45dd869e 0x2a42e785d0874b 0x12842a7855b0986) (w 0x173e1ff83e28943 0xdfc0a580cf0151 0x65a2e8c0ed06f6 0x56a2edc18d0242)) (q (w 0x103c2e8808d0122 0x6641b2826b06aa 0x142135c171032a 0x1de03b8149045e) (w 0x142117c41d07ad 0x171c03b822b0292 0xaba207c171032a 0x12f400345c78592))) (q (q (w 0x584003448d891a 0x1a0b0c3610bae 0xcd224dc50b0936 0x2fa2e8c2a1054e) (w 0x76417040bf811a 0xde22efc329064e 0x10322f0c2a3054e 0x92426843a7874e)) (q (w 0x164c1b7440d8982 0x178e00c81fc8b27 0x179604e80a302fd 0x179e0d681af0501) (w 0x15ba2f4c145031d 0x15222f5c35d06b2 0x17ae2f5854306ae 0x41d88423073d)))) (q (q (q (w 0x9441b64095812a 0x12fc019849a873f 0x8ae11580508763 0x7da211c1df003d) (w 0x5403d45ed83fe 0x54c2cf836e8bdf 0x178e2f181068b3f 0x6e22f8c18f0325)) (q (w 0xeac1e545f3841a 0xf2e0b4836c8757 0xac21cfc169073d 0xa8414b45f5815a) (w 0xd403d45f78126 0x17ee17c82ec8bf3 0xc8a1eac5a707a9 0xa5a2d3c2c9040e))) (q (q (w 0xa5a2fec351069e 0x172a2ffc35b06be 0x7060e0860184f2 0x37a168c2d10649) (w 0xe424640df811e 0x1a1d8c3b1006a 0xec403d46038a4e 0x83e01a820e8763)) (q (w 0xff2302c1df0091 0x9d40dc441d883a 0x182611381b88c0f 0xc9419480cf05c1) (w 0x94c12c81b885c3 0x71e0e3824484a7 0x181a305c2670371 0x34416f460d84e6)))))) (q (q (q (q (q (w 0x7f2307c37706f6 0x1a308c31b0072 0x65a229c45b08a6 0xa52309c199028a) (w 0x25230ac319062a 0xd3204ac12b025a 0x1a096c3950296 0x32c0bf4097812e)) (q (w 0x6e230bc197032a 0x4c1224217842e 0x186e0f3828c8c33 0x18760cc80ed0329) (w 0x6e214ac2a10529 0x72a00ec0a1003a 0x81c14541cb83a6 0x10461f984108c3f))) (q (q (w 0x7da2e9c34f0ba5 0x92c14346218626 0xddc068837a8c47 0xd641ae82968c4b) (w 0x189e0928326852f 0x18a611b85cd0515 0x98e13482630371 0x85a130c2610c15)) (q (w 0x16641b742178422 0x82134c2c904a2 0x8602480470016 0xfc2023c2ff05d5) (w 0xea41f242ff8822 0x1046100831e8753 0x2fa2ccc1230331 0xfcc1f2460b818a)))) (q (q (q (w 0xf1e1e783c687cb 0x18ae11f80170481 0x18b60fc801303ed 0xa12317c2e90739) (w 0x662318c31f05fe 0xe6c092832b01a2 0x134c1c384b88657 0x8fa31ac2790c67)) (q (w 0x10ca31bc62b039a 0x18b40e746398062 0x5405f41cf83ee 0xaaa31dc15b02ba) (w 0x4c419b463d8592 0x1694162463f868a 0x180431945a58582 0xe72320c4c7097a))) (q (q (w 0x32416f46438626 0x8dc2e682848c8b 0xcf40a1834c8b9b 0x106c1b44647866a) (w 0x192e184839c8c93 0x1936264863d0999 0x1672117c22f07f9 0xfc41f984210722)) (q (w 0xbaa1f8c631050a 0xdea1f9c2930622 0x69c2fb43fd82e6 0xa5604982948843) (w 0x2f209ac0910269 0xa9c1a540bd811a 0xa6604982988697 0x37206dc08f01b5))))) (q (q (q (q (w 0x23406040dd811e 0x7360d281cc8183 0x16aa099c0910265 0xa9c1a645ab854e) (w 0xc161528304869b 0xb8a16fc2a305bd 0xa9418342e38546 0x4fe048813e860f)) (q (w 0x17fa2fbc0930bf9 0x24c30a45fd8126 0x72e0d281ca8bff 0xa5a096c22d0259) (w 0xa7c1a042978126 0x78e0cf81e2853f 0x882097c089025d 0x21c05742218342))) (q (q (w 0xa460458290815f 0x21a0c4b30c05 0xf3c1d640018742 0xeb61e783ae8743) (w 0xfda1d7c42507a1 0xfa41ee43cf880e 0x61e6800087a3 0x1a046c08d000d)) (q (w 0x24c003409b8136 0x21604280068127 0x1a047c08f000d 0x26400340918122) (w 0xf3624b80068133 0x1a1eec4a7000d 0x12b400343e9895e 0x101e238800687ef)))) (q (q (q (w 0x1a212c4a9000d 0xc05440078862 0x2a624c80a88007 0xa4614d81a30521) (w 0xa5214dc5150945 0xa8414c4431834e 0x11c60d385f68533 0x17fa24bc1a70bf9)) (q (w 0xa9c09644998542 0xa5e0d38296825b 0x212049c1a70125 0x66c1e64085892a) (w 0x2a628a80a8879b 0xfa21eec51907b9 0x14841fb43e98a46 0x101e23b840687ef))) (q (q (w 0x1a212c51d0849 0x55c09f40078876 0x128e0018090892b 0x1232253c30b0739) (w 0x72412244a98006 0x5dc0bd84a8895b 0x3ac18344af898e 0x8d2259c2f3060f)) (q (w 0xd7c1ce451580b2 0xb403d45198616 0x17de029807a8a43 0x42c19145fd8052) (w 0x58c1b381990bff 0x654076812886cf 0xd9c1b746038332 0x10641b484090832))))))) (q (q (q (q (q (q (w 0x12a626384a886cf 0x65a30ac2950669 0x744192464f824e 0x764193465183aa) (w 0xc442cb46538652 0xd5c14986468b2f 0x195e14982ea8cab 0xda41b7813b053d)) (q (w 0x19661a3833686d3 0x7b401280090001 0x8841ef865b83e2 0x1361198237009a) (w 0xf7e0c581230951 0x78a17dc2fb05d5 0x19760f881ed004a 0x12b22d7c3090b5d))) (q (q (w 0xc242d9406780ce 0x197e0938328895b 0x18d626386350ca9 0x94422a82470b51) (w 0x70e0e186008b53 0x1956267838b0971 0x198616281d50585 0xc4419a83930cad)) (q (w 0x18d4331c3570526 0xe3425c46358caa 0x18d4333c4cb0ccb 0x8cc112859c8c6b) (w 0x10a41f08591009a 0x80414283eb07da 0x62c1cc4669837a 0x48409284a9068e)))) (q (q (q (w 0x132c18482f90ca6 0x180425c866b871a 0x133426384bd0c66 0xcb431a84c90cd2) (w 0x1344260840d0caa 0x90a31ac4bb0916 0x134a121c35d0392 0xe2c26783870cd6)) (q (w 0xa740d483688cd3 0x4ec1d18405082e 0x16741b780e30186 0xfb41d385910646) (w 0xb24142863107de 0x133410085a90187 0x198c30084c90cd2 0x133c26984cb06b2))) (q (q (w 0x12f41c58387071a 0x38e24584c5098e 0x4ee0eb81dd0b5d 0x18d426880e30971) (w 0xa761ab839c81c7 0xd5c1b4c3110739 0x105e1ab84a6880b 0x8fa03bc0770329)) (q (w 0x9641ac828d03a2 0x16a609d85c08973 0x130c31ac2770c65 0xd441b440e381c6) (w 0xbcc0f483068cc7 0x18c121430785d6 0x133416c85ae8487 0x64a16cc1ff0402))))) (q (q (q (q (w 0x5f422a466982e6 0x97412a81b88cd7 0x9b413281b884ab 0x89c0f3858a84cb) (w 0xd240b683788b17 0x19be18884208cdb 0x1902000c00107a5 0x8fa2cbc59703a6)) (q (w 0xd3c1ce467183aa 0x180233ac3110ce7 0x12a233bc4c7097a 0x180233cc145031a) (w 0x14c122467b83ba 0x12f433886008cfb 0xe142654671898e 0x38c12e86408997))) (q (q (w 0xf4c0d4865c8cff 0x10a41f0865b009a 0xa142e683eb00aa 0x11542cb84c9037a) (w 0x19dc13681dd05b2 0x12ec172867f0982 0x130c1a7832d0916 0x195431980e3048e)) (q (w 0x92c33540558cce 0x87c00081e285b3 0x8cc01280090352 0xf8417b81f1009a) (w 0xa142e683eb0852 0x19e41cc40018402 0x130416c863105ea 0x189426182010ce2)))) (q (q (q (w 0xd0c1bb82c706f6 0x18cc32a834f00aa 0xc0c1cc400981c6 0x13342578679004b) (w 0xd0c1bd86250012 0x19541a780550c66 0x12fa004c63501c6 0xb7a02ac0090c86)) (q (w 0x74c0e740e3819e 0x18b424641cf83ee 0xc0e07580da85b3 0x145222ac3010731) (w 0xc5c1ce448d8496 0x145600484bf095f 0x8fa2cbc1d906ed 0xbfc19041c18382))) (q (q (w 0x81c31c81f88c4b 0x106c143463983fe 0x65408f83de8837 0x18e414243df8332) (w 0x19ae10686008c73 0x6521efc16307bd 0x154265467182e6 0x162c2cb405589a6)) (q (w 0xc4c26384bd05b2 0x2425f83430cee 0x12f4257861485b3 0xb641a18009097e) (w 0xb6632a84d100aa 0x132e0d881b30501 0x17b406144d38c82 0xa5432682e50376)))))) (q (q (q (q (q (w 0x167419f8335051e 0xfac1f683fb0b22 0xcb424584c5097a 0x2425f84c9099a) (w 0x133400484bf0c72 0xc4c3334597871e 0xb6426985150b2e 0x19542618009097e)) (q (w 0x131c25e81c089a7 0xb641b2840d00aa 0x2425f84d3048e 0xc341ce40558986) (w 0x15400484bf0383 0x82610485f280ab 0x4ca09dc13b0c11 0x52c0ca42d98282))) (q (q (w 0x189a1a6c34d0b56 0x8340fb42d385a6 0x17dc0dd8236841b 0x10641f0803103f6) (w 0x81c21983df06de 0xe6c00484bf03fe 0xb241ac840d0982 0x13441ab84c9099a)) (q (w 0x199406141fb869e 0x122c26284cd03f6 0x10341ab84c9065a 0xe3c1a784d106b2) (w 0x1904328820c8187 0x30c333839b05f2 0x1543198009097e 0xa2a004c4c30caa)))) (q (q (q (w 0x169202ac31f05fe 0xa2a061c2c103ba 0x4f41b541fb8c92 0x83617f8322827b) (w 0x2218fc2070c3e 0xd241bd40098c6a 0x10361a3839887bf 0x65210bc273042d)) (q (w 0x51c1cc4433828e 0x81c312861e8917 0x12fe09a815a897b 0x1ec066803f0c05) (w 0xe1c26a403f80ea 0x131e0078618898b 0xbca264c42903e1 0x46c08344cd8526))) (q (q (w 0x134e001849089a3 0xd8a28ac2270c0d 0x134a14ac2950676 0x5e40cc44d389c2) (w 0x16960ba81948b2f 0x16861b785a1055d 0x1a600b823d00d1 0xfc211ec5910b39)) (q (w 0xa4c25943f18592 0xe1c14f44b38cae 0x4e41df8415025e 0x27408b85de825f) (w 0xcd40a18132822f 0x74c0e64139867a 0xefe1228241039b 0x426047808d0211))))) (q (q (q (q (w 0x71a20ac1a50c21 0x32405e41c780c6 0xbaa05ec2c1058a 0x2f2181c2f30606) (w 0x44c21b40bd838a 0x16ae17a82ee838b 0x8722efc5e10ac9 0xc24181421d83ce)) (q (w 0x90400981cc8bdb 0x7d41224013848a 0x7d61a18334839b 0x57c0ad80610121) (w 0x181e05685508be7 0x27c04e80c50be1 0x5740ad8061017e 0x7d61a781f48be3))) (q (q (w 0x15230ac2050645 0x181c26f40558402 0xe961d283d68c0f 0xfa21ebc11b0895) (w 0x128a30cc5630006 0x124a30fc119022a 0x1ea312c4fb0006 0x18d602d86338066)) (q (w 0x41408083190181 0x23c04681028c73 0xdb2320c0a90006 0x31c081441b8836) (w 0x8b41a546498196 0x45e18781168697 0xc5406c830105d9 0x32c06381008c9b)))) (q (q (q (w 0x80c10385348203 0x19e03380128cab 0x9a232bc06502c1 0x1ea332c083040e) (w 0xd8432b85f900ce 0xbe4193406780ca 0xcc06380c086c3 0xe72063c1050206)) (q (w 0x40431c466786b2 0x5dc0bd80028203 0x19de1a183988c73 0x6c03a822b00dd) (w 0xd5c14a401b80b6 0x8ae0bd819880eb 0xa5612880830979 0x84e10982190371))) (q (q (w 0x3e0078015020d 0xde41bd81dd0c89 0x19e61008288820f 0x37604e80dd0c91) (w 0xe62168c30b05a1 0xeec07e464985f2 0x141412684588777 0x42620a81088cff)) (q (w 0x17ca340c30f0739 0x9342304683811a 0x92c2ac46858492 0x117a236c68508da) (w 0x662343c53d04a2 0xc541ce468982de 0x11b4343854a8d17 0x1a360a1815a88db)))))))) (q (q (q (q (q (q (q (w 0x1a3e11f81d50c6d 0x1a4608a818d0325 0x98e0d882630b81 0x1092349c3590679) (w 0xdda31cc55f0c72 0xa9c0db82a304de 0xc6414e41b7836a 0x139c10084da853b)) (q (w 0x34e06982ee89cf 0x145234ac2530519 0x16c248451584b2 0xa660d382988d2f) (w 0x125a238c2a108e1 0x69c24c44978542 0xa5e15082968933 0xbea322c2a30c89))) (q (q (w 0xd5433642fb8612 0x1a1634286868cdb 0xb4a2ecc34f0bb1 0x17434b42d38616) (w 0x4be198812e8d0f 0x1482198c35507f9 0xc241b043fd80b6 0x1a661ac813886c3)) (q (w 0x2f2323c5d10c8d 0x178408340bd862e 0x6e04f801a820f 0x12ca251c0a90945) (w 0x29408b44b38622 0x2f61ae80bc822f 0x6f4101802b03e1 0x1a7616483668d37)))) (q (q (q (w 0x16da245c48b0329 0x62c0c945b78632 0x984198469f82d6 0xabe0de82ae8663) (w 0xc9e15182a5064d 0x15ca350c1730331 0x41a351c53b037a 0xb8a352c3550172)) (q (w 0x161a161c2c30cc2 0xda2171c5730592 0xaf419b466186be 0x17cc05b808c857b) (w 0xcde0a58378816f 0x1a9e22082050a59 0x160a354c18b0329 0xd9a355c56f0592))) (q (q (w 0xc1a0436787c2 0x105405b45658aca 0x2de05480b68d5b 0x24a012c34b0049) (w 0x232357c2a10006 0xdc2f146b18152 0x5ec08c8192806f 0x73c0d281f68bc7)) (q (w 0xde1cd8036839f 0x18aa359c3590669 0x19bc178462b86b2 0x74c30442f185de) (w 0x19be12082450bae 0x1da026c1bd0099 0x167a35ac199019a 0x167e0b4824d00b2))))) (q (q (q (q (w 0x157e2af80030849 0xcf235bc003011d 0x126a35cc16f0d5e 0x136a297c52f0006) (w 0x189235dc531015a 0x1afe30c86bd8716 0x177c35784a30bb2 0x6540c5818d06ca)) (q (w 0x62c0c686bc8d83 0x62c360834f0c32 0xde2360c195031a 0x6e2361c34f0686) (w 0x4941154215842a 0xe3431246c18d82 0xc242fd455f8abe 0x176430c83890c72))) (q (q (w 0x1abc0b9813f01b6 0x3d4360817702f6 0xc3c19386408bf7 0x5dc2fd84a9023a) (w 0x14da193c6c102f6 0xe2427f44a98056 0x176c19343898716 0x17ee0018426864f)) (q (w 0x18e62038081000d 0x10ae040807f0855 0xf722a7c54f0bf5 0x97a2aec55d0006) (w 0x97a2fdc1d503ba 0x56a0e8c1d103ae 0x10400f46c182e6 0xa8c1bb401f83b6)))) (q (q (q (w 0x46c0cb4041854e 0x69c0d78646854f 0x1b1608f819686ef 0x197a363c1bd03e1) (w 0x7e232fc30905f2 0x17dc0a946c98626 0x59c0b283a28bef 0x59e02e815e82cb)) (q (w 0x46c2a385a7087d 0xdea1d1c10b023a 0x11ea2d3c34502ee 0x13d2365c45f00fa) (w 0x3421146cd870e 0x5140a4807300de 0x8e0118078801b 0x7e2037c38d0a89))) (q (q (w 0x1522039c58d043a 0x1e61c58543053a 0xa241f783a70746 0x14f4103847b0102) (w 0x4742a3811b087e 0x153427a82770a96 0xd8406e41498d9a 0x3460cc80d1061e)) (q (w 0x152206ec30f0c4d 0xb2403c41f98716 0xdbc16380dd0a8e 0x1fc14383ed0b22) (w 0x165c22f846d02d2 0x6341cb849f08f6 0x65c2a5853d0316 0x1b342a684dd09ea)))))) (q (q (q (q (q (w 0x1b342a682770292 0x634115849e80f3 0x63424f40dd8316 0x37408c849e8293) (w 0x65206ec18b031a 0x178c08a849f02ee 0x15241808676843b 0xe8e1c6838b0a8a)) (q (w 0x1e406e821d032d 0xab203cc6cd0a9a 0xc4426640dd8522 0x5a402d845e843b) (w 0x1ec02981530b76 0x178e366854c8847 0x108a313c02901f9 0x98414646cd8052))) (q (q (w 0x189e08586268d9f 0x8520a4c18b0291 0xc24194865304f2 0x4342a3843f05f2) (w 0x42c2878541021e 0x152c36680fe821b 0x4941b0410f815a 0x85616382c90a8e)) (q (w 0x52424f82f90819 0x85616482150a8e 0x93c1e78413053d 0xab41b5836f0522) (w 0x151c0908360849f 0x85616382c9042a 0xa7e2c8841d049d 0xf041ff8419049d)))) (q (q (q (w 0xa7c1dc810f0786 0x4ac056854b071e 0x4ae1898302821f 0x6540a4801b0b75) (w 0x43c0b4845f02c6 0x15142a48215030a 0x178c29e838d0716 0x152c27a80790982)) (q (w 0x4cc19d410f89ba 0x2b4156828f0a92 0x4dc03c84c109ba 0x10641b5824f067e) (w 0x53c1e183c107fe 0x1374056853d071e 0x152410a80790982 0x13d41c685450716))) (q (q (w 0x4de08785e30a96 0xab420183ab030d 0x4340b283f90522 0x151424e853f01f2) (w 0xf240c340f9815a 0x66207cc0f9076e 0xef41e384230c4e 0xfe414882ad0806)) (q (w 0x58c07c80d502ca 0x2b410a810f026e 0x130426e849d0a7e 0x15142a585e300f2) (w 0x13d41c58549071a 0x150c2f5836881ab 0x15141c580d501f3 0x127a06ac4f5071a))))) (q (q (q (q (w 0x5dc0bd81490746 0x174c33d86c2821b 0xe2c2a4810d821a 0x13d4287854101aa) (w 0x85406e40d58bc6 0x11ea06ec32d05ca 0x4f4127410f8312 0xf0c1e083ff0832)) (q (w 0x17f40aa4137829e 0x100c1de83c701fe 0x4dc0b283f901ba 0x14fc0568215021e) (w 0x15141c784dd093a 0x1e426080f90a92 0x60c0c0853d0bc6 0xe2c1c6854501aa))) (q (q (w 0x4342a5407989ea 0x15041c5854900f2 0x9dc2f184f50a1e 0xd5431f40798bc6) (w 0x376098863a81ab 0x3e60a381450731 0x174c36181dd01c5 0xb7c0ee837a81c7)) (q (w 0x4361aa866d0692 0xb42087c1310cb1 0xd6c08741378436 0x5040a2815a821f) (w 0x51e05884be827b 0x5620aac2190b69 0x360a0809f001a 0x5cc167811d0c75)))) (q (q (q (w 0x524362415986aa 0x1e40b5816f093e 0x664091814882cb 0x14e20b2c165032a) (w 0xa1c14482490406 0x6740d082388307 0xa1c124844c830f 0x80422441838306)) (q (w 0x9ba0c4c655087a 0xdec1bc822703ba 0x86e05486b6842b 0x104211cc5d10ac5) (w 0x19e2127c67905fe 0x1b1a106c201041a 0x15f2137c0ad0776 0x2d425f428785f2))) (q (q (w 0xa7e00180068523 0xab62c083870a01 0x15c2167c38b0a6d 0xf8402642d18d36) (w 0x2b4157404d8852 0xbfe0de82b0855f 0xfda194c003080d 0x924000436b8006)) (q (w 0xd141bc4001837a 0x396072821a868b 0xe24281838d0aed 0x960c680248747) (w 0xeae27e869b086d 0xede279838d0a65 0xee60c6818b0d5d 0xeee0c6818b0abd))))))) (q (q (q (q (q (q (w 0xf06282838d0af1 0x141a1e1c38709fd 0x13921e4c38d070a 0x16921e7c4d5071a) (w 0x28c09443f98316 0x7142804403813e 0x18941c384b6838b 0xe2c1c38584881b)) (q (w 0x141c1c185028823 0xe1c2ad44118822 0xbe4169441389ee 0xdae2b0836a85a7) (w 0xa7a20ec1bd0ad9 0x20c216429f8886 0x1b12211c42b08a2 0x3ac1f9442b831a))) (q (q (w 0x92c2a6442d899a 0x5bc2df444388de 0x117403f847888a3 0x11a403f8484893b) (w 0x133609e84be8983 0x10f429a86650a61 0x152a26ec45d0a72 0x128a168c44d05a2)) (q (w 0xf241e144e58bbe 0x141e25185d88787 0x143e2ba838d0a01 0x12ba012c0a30049) (w 0xf0c2bd453f86be 0x125c14843c38792 0xefa1e4c09f0842 0x660af82450032)))) (q (q (q (w 0x5ac1ad84a30d71 0x14dc101844a877f 0x27c1af82908947 0xb0615182c08523) (w 0x232037c06f09e9 0xcd22a0c0a90006 0xd6c1a186c30566 0x11560c684548567)) (q (w 0x90412281d304e1 0x9161a584548483 0x5e00b823b0395 0xc8a078c0f10251) (w 0x72e16482070226 0x187409180dd031d 0x18ea06ec1950332 0x44c18f4135826a))) (q (q (w 0x9c60fc84f48477 0xca21a5c08f05e5 0x19400c432988fe 0x192c1e1401986b6) (w 0x10442a2c35b08ff 0x158620283c28a97 0xeae27a83ab09e5 0x15342b9869b0a75)) (q (w 0x15841d58387089e 0x62414583eb0852 0x108c2a5835b0c86 0x116412584f48757) (w 0x641d58443070e 0xf0c2b0835b0c86 0x113c11d85808033 0x6600c84108757))))) (q (q (q (q (w 0x141427e820707e1 0xfc61c384370a02 0xeae2c082e30755 0x52c2f882bd0739) (w 0x47c0c78131027a 0xd6c07a81950332 0x2ec2f942bd8032 0x18429044438d06)) (q (w 0xfa41c185bc8a97 0x6600c82bd0a96 0x6540cc800d0a25 0x179c341400d80ba) (w 0x341fe841106b6 0xcf2006c2830032 0xd6c32585190862 0xaf61f883aa8033))) (q (q (w 0x11b400c83ab8ac2 0x5cc141806502ae 0x6600681710846 0x192c2de83850849) (w 0x11b41d5406586b6 0x5c421181730506 0x640328161001a 0xa0c23682bc8033)) (q (w 0x89c12040658846 0x1841ad82830c56 0x642b0847f00ca 0xd6c006817302e2) (w 0xddc04c83be8033 0xa6c1ad816f02e6 0x104400680190a96 0x66254844a801b)))) (q (q (q (w 0x1b02005c00b003d 0xc44216401f86aa 0x96193802480c3 0x98a032c0a30489) (w 0x5e435a41578356 0x56616d815882c3 0xcd2044c0890129 0x7f204ac29306ae)) (q (w 0x6d40ab42418626 0x91617d830682af 0x7ba131c2d10a71 0x1fc229429b8406) (w 0x3ac10d42bd880e 0x140425e843681d7 0x44c164831e85a3 0x13f4282843705b7))) (q (q (w 0xe6c17942fb8a02 0x11b402e803e863f 0xc0a01fc199048e 0xf2406284bf0736) (w 0xe8c03286bf01ea 0x340ca818b0332 0x5bc0b586be80bb 0x341d1806500ba)) (q (w 0x4d4054844280bb 0x62c0c684bf018a 0x5cc1aa86710332 0x17600680f500ba) (w 0x111c2ba82db0ad5 0xa6a054c38d0782 0xa6e21b84f30056 0x10dc280811305a1)))))) (q (q (q (q (q (w 0x1114000843c85a3 0x10fc2248439085e 0x15b434d853485b7 0x151c0e58542870b) (w 0xba617484308757 0xa6a054c0a905f5 0xa6e27f82d105ce 0x35c0f183af0769)) (q (w 0x3ec0f281bf015e 0xac0f781f101fa 0x44c16684bd015f 0x111c2ba85330476) (w 0xf04037829b071a 0xfd41f583bd0852 0xaa429f81890516 0xfa037c14d0152))) (q (q (w 0x1a2201fc46d02e2 0x5ac35440a98246 0x108c062816681af 0x108a07ec1990c06) (w 0x1bc07ec0fd02e2 0x1741ad8283007e 0x11442af406f81ea 0x3406b806f0bb6)) (q (w 0x10ac054855e80df 0x1be00680d700de 0x12f429882cd015d 0xe1408981cb0476) (w 0xe9c13182db0756 0xfac1f783bd0852 0x62417d828b07ea 0xb94196814d01fa)))) (q (q (q (w 0x192c01f84050c86 0xa0c02e835b00de 0xf34000403f81ea 0xdac29783dd010a) (w 0x59421580a90aca 0x190c325803f0a96 0xcb403782e5080a 0x3406b805d06b6)) (q (w 0x66415980e28003 0xecc0008173064e 0x6033800d00ba 0xc8c006c3d50d8d) (w 0x15442c7803f8056 0x190c1b4852d0d4e 0x3d42c4838d0aa6 0x6f4279405d8882))) (q (q (w 0x3430a406f89fa 0x2be1c58436801b 0xe2c22c40fd8896 0x15420b3c46b02cb) (w 0x11620dfc5530cc2 0x16520f1c467071a 0x63a0f2c36f03fe 0xde20f7c0ed0806)) (q (w 0xd540a0814b02b2 0xe2c27b415982e6 0x414dc55704c7 0x153a154c41104ee) (w 0xb360c682b384ee 0x1032168c16f0329 0x164c30a42db82d6 0x13f427982c905cf))))) (q (q (q (q (w 0x1414280867f086e 0x93417342fb89ea 0x11bc22782e30a76 0xb9e1c3854d0b0e) (w 0xb9c1b5c3870b01 0xf0c202864305f6 0x5c408582db023e 0xb440cb819502c6)) (q (w 0xd6c23f82a906b6 0xe3427b42d18552 0x81400642fb8aa6 0x13cc164800d8056) (w 0x1414280843709fa 0x61c286438589ea 0x15cc006853a830f 0xe1c2a6844f05c6))) (q (q (w 0xd6c32180a9070a 0x42c15483c3080a 0x42c054838506d6 0xf0c202835b0c86) (w 0x374301400d8552 0x6441e18405001a 0xb44154835b01ea 0x191c114828c801b)) (q (w 0x18f4191828f03fe 0x106420f83fb074e 0x13cc16481bd06de 0x13dc282867f09fa) (w 0x181401040dd89ea 0x9340f24021851a 0x153423782e30042 0x161a0c8c3870ab6)))) (q (q (q (w 0xb9c0c881e5870e 0x416d80f301ba 0x6640b8816f02c6 0xd6c32182d1001a) (w 0x37615483c3080a 0x7fc20c80f70991 0x6f4010836f0b42 0x13cc0e280f30592)) (q (w 0x1414312867f09fa 0x13207bc4f509ee 0x7fc10984190446 0x3cc126802106de) (w 0x11bc17185730a76 0x12d42a684b7089e 0xe1c29485690ab6 0x5bc0b18613065a))) (q (q (w 0xd6c1bb819902e2 0x37408980f703ca 0x5bc0b186130002 0xb44006819902e2) (w 0xf0c202835b0c86 0xf44110400d8552 0x151400682ac8043 0x9dc17d400d8552)) (q (w 0x17206ec00d0002 0x155427b854f023e 0x1760cb82770a7a 0x14b4353803f0881) (w 0x14f42aa81bf0b1e 0x2a40cc810b04ee 0x190c172800102de 0xaa406e840506b6))))))))) (q (q (q (q (q (q (q (q (w 0x402e403f801a 0x34154835b01ae 0x401f82cd007e 0xaca01fc00d01ae) (w 0x35c01f85db08a2 0xb0a006c001001a 0xfe1af80b90632 0x17627a824909ed)) (q (w 0xe7206ec2490479 0x1a2c1e140f38632 0x5c618a83b281ef 0xd6c00680f70011) (w 0x4c03d40f78822 0x9d412986368027 0x51e04f81468323 0x3da0dfc16f0521))) (q (q (w 0x5bc0a340f780ce 0x24033800c828f 0x66408c86be801b 0x3407b869101ae) (w 0x66408c80b680cf 0xd6c0b88431021e 0x3407b869100ce 0x157c0b8861880cf)) (q (w 0x5bc2e486250716 0x3407b806702d6 0x1594124854e80cf 0xe2c27e40b7893e) (w 0x14020b8c56f021f 0x88e2be82218716 0x160c114c38b0a09 0x9240fc805c847b)))) (q (q (q (w 0x66202ec29b047a 0x51c01f41f98232 0x3418c83b30532 0x129c033835f06d2) (w 0x13ca006c06706be 0xe2c279403f859e 0x45e17e811680cf 0x1ba0a3c20903ed)) (q (w 0x124a037c6a3070e 0x14ea0fbc425071a 0xe40844209870e 0x69411f41098636) (w 0xa8c1528324847b 0x30e16080c2847f 0xd2a129c0630a41 0x3bc013428f8126))) (q (q (w 0x65c2f285e881df 0x17a40cb42918332 0x1d419c42a38332 0x4e60d3813880eb) (w 0x183a154c0e701b5 0xac00340418082 0x7e60bc81f8800f 0x194a159c2190519)) (q (w 0x9f2160c2f90612 0x8b4020425984b2 0x4e02f80128587 0x38a166c4dd0a59) (w 0x1abc28342cf8196 0xb6e0d3833485a3 0x169a171c13109c9 0x4406042e7869e))))) (q (q (q (q (w 0x306085822a8023 0xc6e0b6868d06f5 0xfa214cc2990589 0x16c1f44325805a) (w 0xcd6243807f08d6 0x5e41a5c1750c31 0x204192844a86d7 0xc9619a807b090e)) (q (w 0x1042109c2730425 0x9dc2ab4335871e 0xc9619a8585064a 0x183219ac2770821) (w 0x158c30043778b6a 0x9ac07b437b8a46 0x148c2b1860881ef 0x158c0d8860084d7))) (q (q (w 0x74c31043858a46 0xe1413581d383ae 0x2e41af82c484d7 0x51e1868146858b) (w 0xcec19c849700e9 0xc36159827c80eb 0x9f2028c05100e1 0xc242d140718b82)) (q (w 0x152c2dd427d8a3a 0x20423d435f80f2 0xe161af843f0a7a 0xd7c21f840f0d95) (w 0x3360b78199019a 0x11ec03e80f708bd 0xd7c21f80cd0292 0x19c400640cd870a)))) (q (q (q (w 0x142066c079019a 0xcda028c1b303ae 0x5dc1a240f7828a 0x4140088102828b) (w 0x40e13285d28023 0xa2a082c2070511 0x32c07241498402 0x1352065c197032a)) (q (w 0x196c1e9416f8716 0x8cc0d4821f0cba 0xe3421483e1009a 0x6a60de828b07d6) (w 0x1220ebc1dd05bd 0xd741b44027804e 0x87e189858c8093 0x1552134c20104d1))) (q (q (w 0x15ca0c4c1890d4e 0x12fa144c4fd070e 0x66219bc0c5059e 0x16411b43458236) (w 0xd540b986ac86bb 0xd54006435f801a 0x5cc08a8198870b 0x52c33843ab801a)) (q (w 0x5cc05886a50a5e 0xb7a058c3ab001a 0x50c1bc81dd01e6 0x178408c861f0636) (w 0x7c2858173070a 0x5cc0588199001a 0x7f2058c35f001a 0x19c2079c3790576)))))) (q (q (q (q (q (w 0x3406286b101da 0x340b98199002a 0x52c0b980f28287 0x2fc1c2800d0ce2) (w 0x2fe00a8143013e 0xc5c079c60b0331 0x50e00a800d02e6 0x3ce00a817301e5)) (q (w 0x3cc0b980b50c05 0x66407686b0816b 0xc405a40f38152 0x2d60068143017e) (w 0x47c33882e30999 0x5cc1b281990246 0x3405fc385003e 0x190c36183c28287))) (q (q (w 0x66430184cd019e 0xe1405a81430ce2 0x139205ac00d02e6 0xd940cc80c501da) (w 0x5740af86710282 0x2d40068173070a 0x10ac06b84e4816b 0x31430141418152)) (q (w 0x1b0c0c740c58332 0x31426680ed019e 0x5cc1c286710c06 0x1a84201800d0162) (w 0xcc2062c0b1001a 0x3b4297814b04ea 0x31433881990152 0x405a850b0a5a)))) (q (q (q (w 0x5cc2f080b10012 0x19c2000c385001a 0x2a60b980d701e6 0x2c60c6811f0cd1) (w 0x65205ac1c10001 0x2d2062c16b027a 0x48429740b5870a 0x1144338819902b2)) (q (w 0x2d4000800d02e6 0x2d6124859c8003 0x75a067c2a501d5 0x1b0c19380c90572) (w 0x340b9801f0ba6 0xe8c1e1835b073a 0x10dc1c684468193 0x3ae13b83c281af))) (q (q (w 0x120a079c3fd03ed 0x78a08fc475071a 0x20406b807f01e6 0x3ac17d811f01e7) (w 0x50e11f82e0827b 0x9120aec23d0d1d 0x76c0284047808e 0x5ae1a785b080a3)) (q (w 0x2fa0a2c34f0289 0x5b408640a98152 0x4361ac8190817f 0x5b60bc81750005) (w 0x146c0c8c38d09dd 0x1d40d3833a8383 0x75e07582fa80eb 0x1d40b4833f0835))))) (q (q (q (q (w 0x8c409e83a30782 0x5ac12580c9079e 0x40a0edc3c30746 0x5f409c85d504f6) (w 0xf0c06483a3069e 0x6541ca80748207 0x40c1e183a30462 0xe6203ac1db03c6)) (q (w 0xeec2af833f04fe 0x58c0bc81750836 0x9241e1813d00ea 0x76c0f181030782) (w 0x70c218407583ae 0xf0c349825f047a 0x1d403c83590baa 0x30a081c3a30192))) (q (q (w 0x106a061c2430392 0x95c17d81e302d2 0xcfc1e7827b04ee 0x40c19c81a7048e) (w 0x17541e1813d0d26 0x32403a807906b2 0x5ac1e040758746 0x1d603a83a30786)) (q (w 0x340b98355066d 0x1b0c0df40c9813e 0x40e006817305ae 0x177c272854102b5) (w 0x341aa817306ca 0x32608180c882b7 0x12fc0c980f10ced 0x2740c686910162)))) (q (q (q (w 0x340b983550146 0x5c18c82988163 0x27c1ef80bf0262 0x57c00f800103d6) (w 0x6006817306aa 0x41c15b80d50821 0x56c062814b01ee 0x5cc0cc80ed06aa)) (q (w 0x170a00bc00d0ce2 0x3400b8173013e 0x316350800c802f 0x2fc0ad86910269) (w 0x5cc07183550192 0x2fe00b80c5001a 0x5cc05d80a90c05 0x5c06480bf001a))) (q (q (w 0x2c40a081288153 0xd541b280a9003e 0x5c064800d02e6 0x56c3318000803f) (w 0x32400f86910172 0x2fc00b800d02e6 0x634081815a8003 0x2fc00086690d3e)) (q (w 0x19c2000c00d002e 0x484092815b02b2 0x6062800d0002 0x360de83a50d8d) (w 0x9a2008c0d90021 0x6f4119401782d2 0xbac06782f2803f 0x7c411785c68153))))))) (q (q (q (q (q (q (w 0x2e620e85348163 0x99411b805902cd 0xe2c27440bb848e 0x29435f40bf89aa) (w 0xc82062c0a70142 0xf8c10083a70182 0x140413080bb0536 0xbd405f804709e2)) (q (w 0xe6c06282eb05f2 0x6f41d1841108e2 0x5c41aa835300f2 0xfac0a440c186a2) (w 0x98405d829b07c2 0x148c2be80bb864a 0x91c0de80c10716 0x2fc1a88171008e))) (q (q (w 0xbe41aa835300f2 0x11c41cd80c505d6 0x162a023c3a30822 0x73c135838b09e2) (w 0xd441cd84110746 0x1aa2060c0c506a6 0x11c054841106e6 0xe8c23880c1007e)) (q (w 0x31405d40478736 0x104413d8523048e 0x6f41b4856e8177 0x2ee02383a30176) (w 0x192a060c25d06f5 0x13a2023c3a3008e 0x9c42be80bb0002 0x11e20880c1008e)))) (q (q (q (w 0x13f205dc68b0011 0xe8c31481bd0cc6 0x104419385010402 0x9c40b3805900fe) (w 0x91c062825504ca 0x11d400080bf09e2 0x98414d80470716 0x13c4062841104f6)) (q (w 0x172a023c0470716 0x9ac1c584f103a6 0xe8c023803f044e 0x148a023c0c50822) (w 0x59a060c4f10716 0xe2c23a807f07f2 0xfa064c411064a 0x7640ea824f0c42))) (q (q (w 0xe02067c3a3058e 0xbd411180cf02ee 0xe8c30083990c92 0x11c1a480c1018a) (w 0x10440c584110192 0x32419a829a8193 0x31430084108193 0x16b417640cf8182)) (q (w 0x356180839b06e2 0xe8c18085ad05e1 0xc0417840d98822 0x38e20883a30d7e) (w 0xa4015804501f9 0x2b42f980be808b 0x9c4022800d0156 0x38c07280e902ba))))) (q (q (q (q (w 0x2406a80d906ea 0x1afc01f864d0402 0xb7421081710c42 0xb540ec81d503c2) (w 0xb1c19a829b019e 0x11c06284110746 0x3611180c90182 0x39c06280e5032d)) (q (w 0xc0417880c90d7e 0xe8c20880c90d7e 0xe4c175403f82f6 0xe6c23884110746) (w 0x3401f837f0702 0x362088327008e 0x2ea01fc4c509d9 0x11fa022c3c30056))) (q (q (w 0x11e006834f064e 0x1aca03cc00100f1 0x177a05fc6010542 0x180405f81b702fa) (w 0xd0c16d836504ee 0x119205fc00d069e 0x7c11a84e300b2 0xd3c31781f48193)) (q (w 0x17ec10a40cf801a 0x9dc1a1834f0d86 0x44c36280d681ab 0xedc00482010642) (w 0xbd41a784af053a 0xfbc1d3800d0cee 0x19bc21880790c46 0x78c06a849503ea)))) (q (q (q (w 0xc1428781b5069e 0x1d405f81b1008e 0x9dc17d811f01e6 0x3560068677019e) (w 0x177416a843103e9 0x2fc06780d504da 0xb42067c00d0cee 0xe5c07c800d02f6)) (q (w 0x33c05f81b5031a 0x1b0c0ee85d2819f 0x2fe00680bf019e 0x33e237838708b1) (w 0x6cc0d882830501 0xa3420940d5817e 0x2fc0ec81dd01aa 0x159c1c384f881ab))) (q (q (w 0x36610484f281af 0xdfa071c0bf0995 0x6d406a80e304c2 0x341a781ab0362) (w 0x27c2f9813281ab 0xdf419c82df0c8a 0xa4c1a781b9045a 0xc4c18381a70542)) (q (w 0xbbc316808e813f 0x69c04f81e903ce 0xa3a04fc313060e 0x27c2c580e38c5a) (w 0xc4c18381a70542 0x3541e18047001a 0x89c161409f817e 0xb1c0a285c281ab)))))) (q (q (q (q (q (w 0x341f783a70646 0x91c17385c281cb 0x66408580e5050a 0x11c1568201001a) (w 0x2fc04f80d90826 0xb2c088820c813f 0x14ac1c384f081cb 0x8b404a804081d3)) (q (w 0x341a78281044e 0x3a430680470786 0x38a020c0bf0ad2 0x8c07f40958626) (w 0x15c0c281810112 0x3940708153029e 0x2406784b7015a 0x5dc0be817b007e))) (q (q (w 0xeb41e380010d16 0xd3c33c83f5077a 0x14a406b83c3001a 0x33a011c163070e) (w 0x8c02bc07f02fa 0xfcc144809501b2 0x27c02081e903ce 0x3430684890826)) (q (w 0x3a402382ad0786 0x8e05f83870ad2 0x32020c0bf0996 0x6c41e180470966) (w 0x1e2044c0bf0046 0x114102826f0972 0x1a2c22780090226 0xf0c006834f0566)))) (q (q (q (w 0x3641c38047055a 0xa24011804104ce 0xfa011c0bf0112 0x2fc01180418002) (w 0x341a786428047 0x8e05f83c30046 0x2b403c867d02a5 0x24331828900de)) (q (w 0x6ec000868b007e 0xfac1e3842903e2 0x364100867907ea 0x2261e1800d069e) (w 0x2241898035051d 0x3a415683c30052 0x82c14980d48113 0x1b24039858d060e))) (q (q (w 0x11c006834f0626 0x8c27d80e90786 0x2b42fb4073817e 0xfc00486630512) (w 0xfd41e380010d16 0x22403980d90cf2 0xab41e1800d069e 0x58c05f8413008e)) (q (w 0x15c23a4073813e 0x2fc209802300e6 0x9bc0204057813e 0x12e403c86750512) (w 0x2408983c3001a 0xf0c34580d9040a 0xacc21b800d069e 0x10dc32180d9008a))))) (q (q (q (q (w 0xf0c006834f0566 0x9d41308047055a 0x2fc07480570c1a 0x1402006c02309f6) (w 0xe1c22740238402 0xe1c2444041886e 0x26c206404588ea 0x44c13740478132)) (q (w 0x7401340578056 0xd64263401d8246 0x1ce0aa860c804f 0x157a044c2490465) (w 0xbca04ac0a1014a 0x124c1c684250626 0x4b419c409b8126 0xc64162409f85b2))) (q (q (w 0x11842cf8558814b 0x8409740bf89be 0x12340a8804f0043 0xf841fa83c700b2) (w 0x85c34a404f87d6 0xc242d9841081ab 0x35e1d1864b052e 0x3ec17a831101a5)) (q (w 0x160c08982950d56 0x34c14382f081a7 0xfb41de859106de 0x9440b4828b07ea) (w 0x64251844b0b06 0x6c1f4401983d6 0xdac0ca818b0d7e 0x10441d1800d00ca)))) (q (q (q (w 0x13e112804e81a7 0x1241f08549091a 0x5242cd856f07d6 0xe8c1928201002e) (w 0xd8a070c16904a2 0x35c2568361056a 0x3842be81270c96 0x36c069846b0032)) (q (w 0x1044006858300ca 0x13a426783250746 0x55c30640198002 0x35e19a855681a7) (w 0xd41f440198032 0x4ac21082bf0482 0xe8c00c85370c86 0x38e1b581988033))) (q (q (w 0x7e40ca85c90695 0x3842c140e58032 0x5a40a940e1801a 0x3c6126835c81db) (w 0x3ce0cb811d0031 0x3cc0c580d10c31 0x4741c38585004a 0xb0430040258032)) (q (w 0xc8a068c5230ac6 0x5a402740f38d56 0x11ac2a4839f091a 0xd9407980e50b6e) (w 0x62c00084e90216 0x161408c81150c32 0xfac1f08207070e 0xfb42c883ef074e)))))))) (q (q (q (q (q (q (q (w 0x942be8557020a 0x160a012c01907ae 0x161413b8025001a 0xdc1f44025870e) (w 0xe8c00c868b0032 0x384071846a8033 0x15f4208800d00ca 0x14dc00084e90746)) (q (w 0x34420840198032 0x140a00cc0190746 0x35c1928019004a 0x118c22d85148033) (w 0xde3598018804b 0x59c027c1d10c19 0x94146845b08c6 0x3460fa8018804b))) (q (q (w 0x114a06bc6930031 0x386230842304a6 0x11042aa80570a59 0x624261855109be) (w 0x65c201861681c7 0xb2405f40e58002 0x156430385510aaa 0x6f41018628817f)) (q (w 0x654000813e81e7 0x3dc00082d881ef 0x3e619e801881ef 0x6207dc4050031) (w 0x414840fd8666 0x15e102805681ff 0x126a081c6730031 0xd6400c4007800e)))) (q (q (q (w 0x41e1a38018820b 0x62088c3390031 0xa4c00c41138676 0x47e1ab80188233) (w 0x1082090c32d06c5 0x105c00c4123865a 0x4b614e80188253 0x62097c6770031)) (q (w 0x87400c41318cce 0x1860308018826b 0x1042032c32d00c9 0x43400c413f865a) (w 0x50625c8018821b 0x6202ec32d00b9 0xb3c00c41398272 0x31619680c4828b))) (q (q (w 0x62060c32d0181 0x27c00c414b8d32 0x53e1968334813f 0x62013c0270031) (w 0x195c2484019809e 0x10d41fe8490809f 0x137c03f808108ae 0x1384039415588e6)) (q (w 0x5520abc15509b2 0x84c367415984ea 0x5640aa84d909c2 0x9cc10c801c82b7) (w 0x56c2f2817f0c1a 0x136427081990c26 0x760ac815702aa 0x77c021802d0921))))) (q (q (q (q (w 0x1834159821901de 0x5640aa84d909c2 0x1a1c03d401d803a 0x7421a807d08ae) (w 0x13841bb404388e6 0x10d403e845709b2 0x3be2398155003a 0x5d4306869700a1)) (q (w 0x5540b0800b00ee 0x1364077858b0086 0x10d403e845709c2 0xdb2005c473003a) (w 0xe2c23a401d867e 0x94c203404380fe 0x9dc021826280a3 0x1de12984268087))) (q (q (w 0x11f2021c04302c9 0x108c220846100fa 0xa7c040832881df 0x55400d863882ab) (w 0x10c0ca818d0316 0x20421b415784c6 0x1941c4415988ea 0x5e40be817502aa)) (q (w 0x9dc021826302ae 0x134112801e82af 0xfa00fc3e10402 0x13626c84e10c02) (w 0x6c43378063009d 0x1362708105009a 0x252027c6350925 0x28415080a70152)))) (q (q (q (w 0x31411c40638736 0x17141b7406380c6 0x2860318146812b 0xa053c0630c01) (w 0x18c09d400380c6 0x31603186408153 0x86a09dc0630cdd 0x18c086414780c6)) (q (w 0x56e0318258821b 0xc320aec0630c19 0x18c038415f80c6 0x586031869480e3) (w 0x19aa065c0630195 0x18c0b6416780c6 0x34e03180d282d7 0x1ca06ac06301a9))) (q (q (w 0x18c00c407380c6 0x18e03185148033 0xbaa076c05901d9 0x64428d81190616) (w 0xbf406d813482db 0x146c08f868102da 0x4d6277838b0322 0x1ec1e6811d001d)) (q (w 0x14a2007c3090072 0xb1c2d784ef070e 0xffc0f682ab03fe 0x6740c383e307b2) (w 0x4d428b81a3033e 0x1ec01983cc8073 0x3c284803900a6 0x3c0828680801f)))))) (q (q (q (q (q (w 0xce1c584ee801f 0x197c21c400f801e 0x7b40f981ff0056 0x50a015c19f033a) (w 0x14240b380a10ca2 0x14a417c82790056 0x10041ed800d070e 0x3c25d80ad0562)) (q (w 0x68c0cd819d09de 0x70418481350a2e 0x68c0ce85f4801f 0xe613b85108057) (w 0xf6c1c382f70a52 0x46428b802b0802 0x5340cf819d0296 0x13bc007851f0976))) (q (q (w 0x13bc1c581910a36 0x8cc12480388143 0x4d628681a1033a 0xf6401cc2f70071) (w 0x1494294813507c6 0x674050800d070e 0x13bc007851f033e 0x145c08c812a8143)) (q (w 0x644019802b0a36 0xffc05085090976 0x9dc294416787c6 0x2220b6c4ef070e) (w 0x2f2044c1a1033a 0xc4c08f81190186 0xc410f80a6817b 0xe1c0e585290872)))) (q (q (q (w 0x145c01583fb0812 0x1494044850d017a 0xcc0b3851b001a 0x12ec0a6819b0322) (w 0x1424277800f0a3e 0xae0b685110142 0xc608281c70799 0x14a431e85cf0269)) (q (w 0x67400683870a4a 0x13bc007851f0346 0xc601980310a2e 0x18f420083db0071) (w 0x341c385250a52 0x68c0cf819d09de 0x1424007851f0a2e 0x4b4015400f8062))) (q (q (w 0x135a007c033001e 0x51a007c00f0002 0x274008402b81ce 0x22c17f84a48023) (w 0x9241454031810e 0xe605680ec8067 0x7a043c00f0351 0x430b400f801e)) (q (w 0x4618a8010803f 0x22629c816908b9 0x165a045c02f09a1 0x47c09c409d824a) (w 0x30404740a1811e 0x37c03080da817b 0x24c05e80a1014a 0x4e2030c08f034a))))) (q (q (q (q (w 0x23c1cd80c10002 0x28418180de8143 0x105428540a58126 0x18c2052c0a5011e) (w 0x80416485bb0492 0xbd41c983f7006e 0x342d185b30a4e 0xde04980c103ee)) (q (w 0x2f6047827701d1 0x2f421380370501 0x28404781ad035e 0xde03083dd014a) (w 0x18623480b901e1 0x38403f80510845 0x9423040518506 0x1f403b8440804b))) (q (q (w 0x1de028802508fa 0x52a047c15b02bd 0x424980930716 0x1f424240a184a6) (w 0x9d40b040a58892 0x640ab8044817b 0x2f60508077017a 0x640ab8383089d)) (q (w 0x7bc07f40c3851a 0x30c12d815b01ca 0x3d418e80bd00fa 0x14401280a100ee) (w 0x18c30d80d4817b 0x14401280bd014a 0x11da052c0a100ee 0x29405ec43b00fa)))) (q (q (q (w 0x2860508051004a 0x1f6227807d0911 0xd1408d802f0201 0x2f400280370002) (w 0x2840048051004a 0x10c1c1807c814b 0x14401280a50032 0x2940318077051a)) (q (w 0x39c080401980ee 0x46c017808f0bd2 0x641298345054e 0x1dc0508009014a) (w 0xb4c09140198002 0x7342dc4025895a 0xea021c10500be 0x10c0984027804e))) (q (q (w 0x12640a540438032 0x16e40008043004e 0x26a013c1310032 0xa021c20f006e) (w 0x10c01d816b0036 0x55c01340038b72 0x4cc1c580d6804f 0x9c12980930926)) (q (w 0x9e00c800107f2 0xee049809101ad 0x10e08284c70b71 0x17c08285d70075) (w 0x32a00cc0190086 0x4fc00c403b8552 0x5e42cc4019804e 0x10e07b8074804f))))))) (q (q (q (q (q (q (w 0x18a200ec1630039 0x4540084051810e 0xdc17940118002 0xbe409b80a680c7) (w 0xb04053407589e2 0x1f60f2850480ef 0x1024205800f01b9 0x8c27940878492)) (q (w 0x23e159815c8047 0x8c1018075015d 0x572011c389027e 0x157203ac08f04ce) (w 0x7e4297408f83f2 0x5a404a80f08123 0x18e0028062812b 0x13f42798057086d))) (q (q (w 0x1d408d80fe8137 0x16c084407580e6 0x241d8861100d2 0x1a412040a183d6) (w 0x24c10785f9006a 0x190c05080f50256 0x1a602180358002 0x24e1fb863508d1)) (q (w 0x2404d800300f1 0xfe435e81f9004e 0x8a4032801702ca 0x19c1c5810f0442) (w 0x4fc1318069001a 0x4408e82a28007 0x48c25685ed00cb 0x28c06d40038006)))) (q (q (q (w 0x18d41a0403b8076 0x28631984928137 0xcbc1e5804f02c9 0xe2c0508053046a) (w 0x7142d58320809f 0x28603d8493005a 0xf2c0b2805b0925 0x2840298235065e)) (q (w 0x164402780090076 0xfbc1f683e1074e 0x174011814907d6 0x19c1c582210452) (w 0x12403c83110cc6 0x8e13180690006 0xee435784330c91 0xee2ed82d3095a))) (q (q (w 0x60c09383fd01fd 0x8c01d813e8093 0x662001c3890006 0x408e830f018e) (w 0x184c01581968047 0x1922011c11d0046 0xae07e81250772 0x7a01dc1f90941)) (q (w 0x4ec04f810700be 0x41407b811104f6 0xfe4048401f8002 0xb34055808a809f) (w 0x13c22e80890b3e 0x14c41648011062a 0x14ba027c5350a72 0x1174215802707f2))))) (q (q (q (q (w 0x1aec11d859f087a 0x1e4124804f0012 0x14e406c82c9003e 0x17600085310a6a) (w 0x17e124800f0169 0x82033c3f9011d 0x89403681510096 0x32402c83cb02d2)) (q (w 0x17c033802188ca 0xf841fd85910062 0xfac1f683a1078e 0x924000814907ea) (w 0x3cc04584488097 0xfdc02c8633002a 0xc54025856d0126 0x25a00ac2490022))) (q (q (w 0x180a00dc1790036 0x15742158455003a 0x8412483f90036 0xfec2c8803100be) (w 0xfb41d083c707c2 0x40a483f507d6 0xe200dc0150492 0x18423483e7078e)) (q (w 0x1440c483f707fa 0x1404255856d0172 0x92400a80090036 0xc02e801f00f2) (w 0x9c05b401580d2 0x2402b844d0856 0x14423683f90136 0x80400f8079037a)))) (q (q (q (w 0x14142b884b10afe 0x1a4001805d002a 0x4e0828012802b 0xfac1c884b5001d) (w 0x924019805503f6 0x5c067801300f2 0xab414482010592 0x1a402e801500fa)) (q (w 0x3d401d400f8006 0x10ac013854e8027 0x41fc801301c6 0x118434280948027) (w 0x7c03c81bd0026 0x14b42ac858f070e 0x13dc2aa84130aa2 0x3e0018069001e))) (q (q (w 0x4bc1dc81450455 0x3a00ac0d105d2 0x3e00180fb001a 0x192c03b802b0959) (w 0x7fc02c8628802f 0x6e04e832b019e 0xfac02084290d35 0x11c06c804907fa)) (q (w 0xe41d480f0803b 0x2400e80cf003f 0x1bc124801b0046 0x40c094828900fa) (w 0x192c08280790612 0x1a4001800f002e 0xc00780170826 0x8041fe83f68007)))))) (q (q (q (q (q (w 0xc021400f8312 0x63c327829e8007 0x4001816e8037 0x13ac00a8102803b) (w 0x13403c81bd00a2 0x138c26f848f09aa 0x7407d803f0002 0x1a426d84df09ce)) (q (w 0x134a00ac0010006 0x12b401283b90916 0x42ed82f9002e 0x40018015007e) (w 0xe0008003079e 0x3dc060831f01f1 0xc0028037034e 0xb242cf40058086))) (q (q (w 0x7613b8004802b 0xaba010c1410219 0x18d414740238592 0xae0048025862a) (w 0x814078824d06cd 0x1d40128041019e 0x9601a80d9055a 0x167c0208073019d)) (q (w 0x9400480ad00ae 0xab403780d90592 0x1e4012c28900fa 0x7409f80350042) (w 0x3dc0894031800a 0xc40d381af069a 0x22018c01d027e 0xc407540338236)))) (q (q (q (w 0x50a018c00d000a 0x1c42d480a90422 0x7a01bc30905f2 0x34c03c80cf00de) (w 0xd409f807d0042 0x7e14480650012 0x3ac00e8031000a 0x3400e80e9000a)) (q (w 0x860a780fa803b 0x22018c3150011 0x47400440398166 0xbe01780088077) (w 0x22023c6350011 0x45c0044049818a 0x13615380088097 0x38a028c1f90011))) (q (q (w 0x44004405581ea 0x13e02780088023 0x2202cc09b0011 0x24c004405d8116) (w 0x26033800880bf 0x552030c0190199 0xfe40cb8597031a 0xe40c5804880cb)) (q (w 0x1740268033011a 0xe60d380628067 0xb2402480870bfd 0xfe4009805f010a) (w 0x1ac02c8051008e 0xe40198189071e 0x3bc00480310022 0x48400880610066))))) (q (q (q (w 0xe400c80010176 0x14030804f0062 0x8c1fb4009806a 0xff4013852f0682) (w 0x1a72008c42b07f2 0xfdc05b83fb001e 0x4c008852f0682 0xe3c1fc83fd004e)) (q (w 0x14c2e6400f8856 0x80415e802d00f6 0x18424e84c1037a 0x4007846d017e) (w 0x3e00280610032 0x4621e808108f1 0x1c1fb80b10681 0xa4085826e800f))) (q (q (w 0x1c02d807b00ca 0x2b40308011037a 0x3c0c4805501de 0xd400280610002) (w 0xff41ee40078012 0x119403f84808013 0x11140408480801f 0x154400780090023)) (w 0xa3a003c005000e 0x17401780390bde 0xf8062 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,183),(1,15033974816),(2,1835040),(3,76473708756678973859823671),(4,126454106038374),(5,12214255649),(6,249),(7,15771770926),(8,1035907085978312737),(10,36574175471421784959795225),(11,1139543212648054898),(12,1761313),(13,9298244479627400904720),(14,15435489312),(15,623996742093036881457364615223),(16,15772475617),(18,41875712499088807346135649818012999735),(21,129205636636718),(24,16040943662),(26,1925327),(27,76473708761182573487202498),(28,15973834947),(29,16174686254),(31,16912924726),(32,16912613392),(33,234),(34,2064412),(37,9150670557278186610734),(43,34155954825249060334985233),(48,704545),(52,207),(55,1135033563759697991),(62,16913465464),(75,13020504198),(76,13020536966),(103,16912678936),(108,16913121358),(117,1917153),(125,15772475506),(127,138555109539992),(144,9150697576126098096243),(158,1916961),(172,79171347234849),(178,10201489432),(305,15033327712),(318,132506990436458),(324,16913317990),(337,16912875692),(342,16913399920),(498,3514711),(510,10268844167),(521,16913268832),(585,1097786),(734,16912531580),(777,1482928),(805,16510755051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2260319,get4 s2260319 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2260319 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0xff42de83870925 0xab400a80ce8027 0x3c056801300fa 0x3e003800500c2) (w 0x104c06780830081 0x4e01880390056 0xab406c80570081 0x14030800f0026)) (q (w 0x1c1448007006a 0x9f40908016800f 0x6400082f90c96 0x3e00382e5000a) (w 0x4e01d804b0545 0xb404b80990035 0x49c309803d00f6 0x8dc1248412802b))) (q (q (w 0xf141f2806f00fa 0x58c00a805302a6 0x1403081270332 0x1040408044802b) (w 0x4c05680150826 0x1c18480050072 0x3fa009c035001e 0x1c00881270012)) (q (w 0x140098551001e 0x1e002813d001a 0x1fc0b283fd0925 0xe2c131815908ea) (w 0x10c00380fb000a 0x2c26c8002800b 0x9dc001c001000a 0x1a40018025000b)))) (q (q (w 0x7a003c01d00c2 0x1e0018007006e 0x3400380210005 0x141c3852a800f) (w 0xc075800709e2 0xc002803e8007 0x2 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h55 h59 h61 h79 h80 h95 h96 h101 h105 h109 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have good : Claims4 f s2260319 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2019,Z3791,(R (R u1 Z18 1) u2 2)⟩,⟨Z792,(R u110 (R Z2381 u78 78) 110),(R Z3955 u78 78),Z792⟩,⟨(R Z1176 u95 95),Z2788,(R Z4061 u93 93),(R Z1176 u95 95)⟩,⟨(R u61 Z1454 61),(R Z3123 u128 128),Z4164,(R u61 Z1454 61)⟩⟩,⟨⟨(R Z191 u66 66),(R Z2089 u45 45),Z3863,(R Z191 u66 66)⟩,⟨(R u82 Z909 82),(R u98 (R u82 Z2577 82) 98),Z4000,(R u82 Z909 82)⟩,⟨(R u96 Z1223 96),(R (R Z2883 u55 55) u64 64),Z4096,(R u96 Z1223 96)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3327,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z386,(R (R Z2219 u105 105) u111 111),Z3909,Z386⟩,⟨Z967,Z2641,Z4023,Z967⟩,⟨(R u82 Z1319 82),Z2990,Z4117,(R u82 Z1319 82)⟩,⟨Z1777,Z3572,Z1777,Z1777⟩⟩,⟨⟨(R u79 Z555 79),Z2261,Z3931,(R u79 Z555 79)⟩,⟨Z1076,Z2697,Z4043,Z1076⟩,⟨(R Z1393 u95 95),(R u127 Z3063 127),Z4146,(R Z1393 u95 95)⟩,⟨(R u98 Z1841 98),Z3716,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2040,Z3826,(R u1 Z99 1)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2459 u46 46) u47 47) u64 64),(R Z3960 u78 78),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1181 u95 95),(R u127 Z2834 127),Z4079,(R Z1181 u95 95)⟩,⟨Z1508,(R u63 (R u61 Z3135 61) 63),Z1508,Z1508⟩⟩,⟨⟨Z300,(R u98 Z2157 98),Z3881,Z300⟩,⟨(R u82 (R Z916 u66 66) 82),Z2594,Z4008,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1231,(R Z2909 u128 128),Z4101,Z1231⟩,⟨(R u34 Z1723 34),Z3337,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R Z405 u80 80),Z2229,Z3914,(R Z405 u80 80)⟩,⟨(R u82 Z1000 82),Z2652,Z4028,(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),Z3004,Z4121,(R u82 Z1331 82)⟩,⟨Z1792,Z3591,Z1792,Z1792⟩⟩,⟨⟨(R Z562 u73 73),Z2267,Z3936,(R Z562 u73 73)⟩,⟨(R u82 Z1108 82),Z2727,Z4047,(R u82 Z1108 82)⟩,⟨Z1404,(R (R Z3092 u59 59) u64 64),Z4152,Z1404⟩,⟨(R u110 (R u98 Z1948 98) 110),Z3756,(R u110 (R u98 Z1948 98) 110),(R u110 (R u98 Z1948 98) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2051,Z3831,(R u65 Z126 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2513,Z3984,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1189,(R u127 Z2843 127),Z4085,Z1189⟩,⟨(R u96 Z1643 96),(R u61 Z3182 61),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u79 Z335 79),Z2170,Z3899,(R u79 Z335 79)⟩,⟨Z948,(R (R Z2620 u55 55) u59 59),Z4013,Z948⟩,⟨Z1265,(R u61 Z2919 61),Z4108,Z1265⟩,⟨(R u98 Z1735 98),Z3488,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z2242,(R Z3918 u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨(R u82 Z1011 82),Z2679,Z4032,(R u82 Z1011 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 Z3049 127),Z4135,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1826 98),Z3663,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z613 u80 80),Z2275,(R Z3942 u78 78),(R Z613 u80 80)⟩,⟨(R u82 Z1115 82),(R (R Z2751 u101 101) u125 125),(R Z4052 u93 93),(R u82 Z1115 82)⟩,⟨(R u96 Z1426 96),Z3099,Z4156,(R u96 Z1426 96)⟩,⟨(R (R Z1983 u47 47) u55 55),Z3762,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2055,Z3858,(R u65 Z130 65)⟩,⟨(R u82 Z902 82),Z2539,Z3992,(R u82 Z902 82)⟩,⟨(R u96 Z1213 96),(R u127 Z2850 127),Z4092,(R u96 Z1213 96)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z3225 u125 125) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2196 u47 47) u59 59),Z3904,(R u79 Z346 79)⟩,⟨Z961,Z2627,(R Z4018 u93 93),Z961⟩,⟨(R u18 Z1297 18),(R (R Z2961 u105 105) u125 125),Z4112,(R u18 Z1297 18)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3539,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z522,Z2254,(R Z3924 u93 93),Z522⟩,⟨Z1053,Z2690,Z4037,Z1053⟩,⟨(R Z1388 u95 95),(R u127 Z3056 127),Z4139,(R Z1388 u95 95)⟩,⟨(R u98 Z1837 98),Z3684,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R (R Z695 u13 13) u46 46),(R u110 (R u109 Z2361 109) 110),(R Z3949 u78 78),(R (R Z695 u13 13) u46 46)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2781,(R Z4057 u93 93),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u96 Z1437 96),(R Z3119 u128 128),Z4160,(R u96 Z1437 96)⟩,⟨(R (R Z2008 u101 101) u111 111),Z3774,(R (R Z2008 u101 101) u111 111),(R (R Z2008 u101 101) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2020,Z3792,(R u65 Z26 65)⟩,⟨Z795,Z2435,(R Z3956 u78 78),Z795⟩,⟨(R Z1177 u95 95),Z2794,(R Z4062 u93 93),(R Z1177 u95 95)⟩,⟨(R u61 Z1456 61),(R u63 (R u61 Z3125 61) 63),Z4165,(R u61 Z1456 61)⟩⟩,⟨⟨(R u1 Z195 1),Z2117,Z3866,(R u1 Z195 1)⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2583 82) 98),Z4004,(R u82 Z910 82)⟩,⟨(R u96 Z1225 96),(R (R Z2884 u55 55) u64 64),Z4098,(R u96 Z1225 96)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3328,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R Z401 u80 80),(R Z2221 u111 111),Z3911,(R Z401 u80 80)⟩,⟨(R u18 Z981 18),Z2642,Z4025,(R u18 Z981 18)⟩,⟨(R u82 Z1323 82),Z2992,Z4118,(R u82 Z1323 82)⟩,⟨Z1780,Z3577,Z1780,Z1780⟩⟩,⟨⟨(R u79 Z556 79),Z2262,Z3933,(R u79 Z556 79)⟩,⟨(R u18 Z1089 18),Z2699,Z4044,(R u18 Z1089 18)⟩,⟨Z1394,Z3068,Z4148,Z1394⟩,⟨(R Z1877 u45 45),Z3721,(R Z1877 u45 45),(R Z1877 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2041,Z3828,(R u65 Z115 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2460 u47 47) u64 64),Z3981,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,(R u127 Z2837 127),Z4080,Z1182⟩,⟨(R u96 Z1539 96),(R u63 (R u61 Z3137 61) 63),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z310,(R u98 Z2158 98),Z3895,Z310⟩,⟨Z917,(R (R Z2615 u55 55) u59 59),Z4009,Z917⟩,⟨Z1236,(R Z2910 u128 128),Z4102,Z1236⟩,⟨(R u98 Z1730 98),Z3339,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u1 Z415 1),Z2230,Z3915,(R u1 Z415 1)⟩,⟨(R u82 Z1007 82),Z2654,Z4029,(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),Z3015,Z4122,(R u82 Z1332 82)⟩,⟨Z1794,Z3596,Z1794,Z1794⟩⟩,⟨⟨Z565,Z2268,Z3937,Z565⟩,⟨(R u82 Z1109 82),(R (R Z2747 u101 101) u125 125),Z4048,(R u82 Z1109 82)⟩,⟨(R u96 Z1421 96),(R (R Z3093 u59 59) u64 64),Z4153,(R u96 Z1421 96)⟩,⟨Z1958,Z3758,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2052,Z3847,(R u65 Z127 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2525,(R Z3986 u93 93),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,(R u127 Z2846 127),Z4086,Z1192⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u110 Z3220 110),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2191 u47 47) u59 59),Z3900,(R u79 Z343 79)⟩,⟨Z949,Z2621,Z4014,Z949⟩,⟨(R (R Z1282 u73 73) u93 93),Z2940,Z4109,(R (R Z1282 u73 73) u93 93)⟩,⟨(R u98 Z1736 98),Z3496,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z512,Z2250,Z3921,Z512⟩,⟨Z1023,Z2680,Z4033,Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),(R u127 Z3050 127),Z4136,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),Z3670,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R Z614 u80 80),(R u110 (R u109 Z2356 109) 110),(R Z3944 u78 78),(R Z614 u80 80)⟩,⟨(R u82 Z1119 82),(R (R Z2752 u101 101) u125 125),(R Z4053 u93 93),(R u82 Z1119 82)⟩,⟨(R u96 Z1427 96),Z3107,Z4157,(R u96 Z1427 96)⟩,⟨(R (R Z1984 u47 47) u55 55),Z3763,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨Z175,Z2056,Z3860,Z175⟩,⟨(R u82 Z903 82),(R u34 (R u18 Z2551 18) 34),Z3994,(R u82 Z903 82)⟩,⟨(R u96 Z1216 96),(R u127 Z2852 127),Z4093,(R u96 Z1216 96)⟩,⟨Z1659,(R u127 Z3257 127),Z1659,Z1659⟩⟩,⟨⟨(R Z349 u69 69),Z2205,Z3905,(R Z349 u69 69)⟩,⟨Z963,Z2630,Z4020,Z963⟩,⟨(R u18 Z1303 18),(R (R Z2963 u105 105) u125 125),Z4113,(R u18 Z1303 18)⟩,⟨Z1746,Z3542,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z543 79),Z2255,Z3927,(R u79 Z543 79)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2691,Z4038,(R (R Z1070 u69 69) u93 93)⟩,⟨(R Z1389 u95 95),(R u127 Z3057 127),Z4140,(R Z1389 u95 95)⟩,⟨(R u98 Z1838 98),Z3686,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u110 (R u109 Z2363 109) 110),(R Z3950 u78 78),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2782,(R Z4058 u93 93),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u96 Z1438 96),(R Z3120 u128 128),Z4161,(R u96 Z1438 96)⟩,⟨(R Z2009 u111 111),Z3784,(R Z2009 u111 111),(R Z2009 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2021,Z3817,(R u65 Z27 65)⟩,⟨Z830,(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z3957 u78 78),Z830⟩,⟨(R Z1179 u95 95),Z2802,(R Z4063 u93 93),(R Z1179 u95 95)⟩,⟨(R u61 Z1465 61),(R u63 (R u61 Z3126 61) 63),Z4166,(R u61 Z1465 61)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z2125 34),Z3868,(R u1 Z207 1)⟩,⟨(R u82 Z912 82),(R u98 (R u82 Z2586 82) 98),Z4005,(R u82 Z912 82)⟩,⟨(R u96 Z1226 96),(R Z2906 u128 128),Z4099,(R u96 Z1226 96)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3333,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z402,(R (R Z2222 u105 105) u111 111),Z3912,Z402⟩,⟨(R u82 Z997 82),Z2646,Z4026,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),Z2995,Z4119,(R u82 Z1325 82)⟩,⟨Z1789,Z3578,Z1789,Z1789⟩⟩,⟨⟨(R u79 Z557 79),Z2265,Z3934,(R u79 Z557 79)⟩,⟨(R u82 Z1103 82),Z2700,Z4045,(R u82 Z1103 82)⟩,⟨Z1398,Z3071,Z4150,Z1398⟩,⟨(R u34 Z1911 34),Z3722,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2043,Z3829,(R u65 Z117 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3982,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1185,(R u127 Z2840 127),Z4081,Z1185⟩,⟨(R u96 Z1541 96),(R u63 (R u61 Z3139 61) 63),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u110 (R u98 Z2160 98) 110),(R Z3896 u78 78),(R u79 Z331 79)⟩,⟨Z935,(R (R Z2616 u55 55) u59 59),Z4010,Z935⟩,⟨Z1247,Z2912,Z4105,Z1247⟩,⟨(R u98 Z1731 98),Z3439,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2233,Z3916,(R u1 Z421 1)⟩,⟨(R u82 Z1008 82),Z2665,Z4030,(R u82 Z1008 82)⟩,⟨Z1341,Z3017,Z4123,Z1341⟩,⟨Z1795,Z3613,Z1795,Z1795⟩⟩,⟨⟨Z588,Z2269,Z3938,Z588⟩,⟨(R u82 Z1113 82),(R Z2748 u125 125),Z4049,(R u82 Z1113 82)⟩,⟨Z1424,(R (R Z3094 u59 59) u64 64),Z4154,Z1424⟩,⟨(R (R Z1979 u47 47) u55 55),Z3760,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2053,Z3848,(R u65 Z128 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2537,Z3990,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1210 96),(R u127 Z2847 127),Z4090,(R u96 Z1210 96)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u110 Z3222 110),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z2193 u47 47) u59 59),Z3901,(R u79 Z344 79)⟩,⟨Z952,Z2622,Z4015,Z952⟩,⟨(R (R Z1286 u73 73) u93 93),(R (R Z2959 u105 105) u125 125),Z4110,(R (R Z1286 u73 73) u93 93)⟩,⟨(R u98 Z1737 98),Z3500,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z516,Z2252,Z3922,Z516⟩,⟨Z1025,Z2681,(R Z4034 u93 93),Z1025⟩,⟨(R (R Z1367 u31 31) u59 59),(R u127 Z3051 127),Z4137,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),Z3680,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R Z616 u80 80),(R u110 (R u109 Z2357 109) 110),(R (R Z3945 u78 78) u93 93),(R Z616 u80 80)⟩,⟨Z1129,Z2753,(R Z4054 u93 93),Z1129⟩,⟨(R u96 Z1432 96),Z3112,Z4158,(R u96 Z1432 96)⟩,⟨Z2003,Z3764,Z2003,Z2003⟩⟩⟩,⟨⟨⟨Z186,Z2063,Z3861,Z186⟩,⟨(R u82 Z906 82),(R u34 (R u18 Z2560 18) 34),Z3995,(R u82 Z906 82)⟩,⟨(R u96 Z1217 96),Z2859,Z4094,(R u96 Z1217 96)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z353,Z2216,Z3906,Z353⟩,⟨Z964,Z2633,Z4021,Z964⟩,⟨(R u18 Z1306 18),(R (R Z2964 u105 105) u125 125),Z4115,(R u18 Z1306 18)⟩,⟨Z1763,Z3543,Z1763,Z1763⟩⟩,⟨⟨(R u79 Z544 79),Z2257,Z3928,(R u79 Z544 79)⟩,⟨(R (R Z1074 u69 69) u93 93),Z2693,Z4039,(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z1390 u95 95),(R u127 Z3061 127),Z4142,(R Z1390 u95 95)⟩,⟨(R u98 Z1839 98),Z3704,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z788,(R u110 Z2367 110),(R Z3952 u78 78),Z788⟩,⟨(R (R Z1154 u31 31) u55 55),Z2783,(R Z4059 u93 93),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u96 Z1439 96),Z3121,Z4162,(R u96 Z1439 96)⟩,⟨(R (R Z2010 u101 101) u111 111),Z3787,(R (R Z2010 u101 101) u111 111),(R (R Z2010 u101 101) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z2031,Z3823,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2458 u46 46) u47 47) u64 64),(R Z3958 u78 78),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1180 u95 95),Z2805,(R Z4064 u93 93),(R Z1180 u95 95)⟩,⟨(R (R Z1468 u13 13) u31 31),(R u63 (R u61 Z3128 61) 63),Z4167,(R (R Z1468 u13 13) u31 31)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u110 (R u98 Z2154 98) 110),Z3875,(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u82 Z914 82),(R u98 (R u82 Z2587 82) 98),Z4006,(R u82 Z914 82)⟩,⟨(R u96 Z1228 96),(R Z2907 u128 128),Z4100,(R u96 Z1228 96)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3335,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R Z403 u80 80),Z2223,Z3913,(R Z403 u80 80)⟩,⟨(R u82 Z998 82),Z2647,Z4027,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),Z2998,Z4120,(R u82 Z1329 82)⟩,⟨Z1790,Z3579,Z1790,Z1790⟩⟩,⟨⟨Z558,Z2266,Z3935,Z558⟩,⟨(R u82 Z1107 82),(R u61 Z2708 61),Z4046,(R u82 Z1107 82)⟩,⟨Z1403,Z3086,Z4151,Z1403⟩,⟨(R u110 (R u98 Z1942 98) 110),Z3724,(R u110 (R u98 Z1942 98) 110),(R u110 (R u98 Z1942 98) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2044,Z3830,(R u65 Z125 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2488,Z3983,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1186,(R u127 Z2841 127),Z4082,Z1186⟩,⟨(R (R Z1551 u78 78) u93 93),Z3177,(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩⟩,⟨⟨(R u79 Z334 79),(R u110 (R u98 Z2161 98) 110),Z3898,(R u79 Z334 79)⟩,⟨Z941,(R (R Z2619 u55 55) u59 59),Z4012,Z941⟩,⟨Z1260,(R u61 Z2918 61),Z4107,Z1260⟩,⟨(R u98 Z1732 98),Z3458,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R u1 Z426 1),Z2235,Z3917,(R u1 Z426 1)⟩,⟨(R u82 Z1009 82),Z2678,Z4031,(R u82 Z1009 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u127 Z3045 127),Z4134,(R (R Z1363 u31 31) u59 59)⟩,⟨Z1796,Z3620,Z1796,Z1796⟩⟩,⟨⟨(R Z612 u80 80),Z2271,Z3939,(R Z612 u80 80)⟩,⟨(R u82 Z1114 82),(R (R Z2750 u101 101) u125 125),(R Z4051 u93 93),(R u82 Z1114 82)⟩,⟨(R u96 Z1425 96),(R (R Z3096 u59 59) u64 64),Z4155,(R u96 Z1425 96)⟩,⟨(R (R Z1982 u47 47) u55 55),Z3761,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2054,Z3849,(R u65 Z129 65)⟩,⟨(R u82 Z901 82),Z2538,Z3991,(R u82 Z901 82)⟩,⟨Z1212,(R u127 Z2849 127),Z4091,Z1212⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u110 Z3223 110),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨Z345,(R (R Z2195 u47 47) u59 59),(R Z3902 u93 93),Z345⟩,⟨Z960,Z2624,Z4016,Z960⟩,⟨Z1288,(R Z2960 u125 125),Z4111,Z1288⟩,⟨(R u98 Z1742 98),Z3538,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z520,Z2253,Z3923,Z520⟩,⟨Z1037,Z2682,Z4036,Z1037⟩,⟨Z1370,(R u127 Z3055 127),Z4138,Z1370⟩,⟨(R u98 Z1836 98),Z3683,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R Z617 u80 80),(R u110 (R u109 Z2358 109) 110),(R Z3948 u78 78),(R Z617 u80 80)⟩,⟨Z1135,Z2778,(R Z4056 u93 93),Z1135⟩,⟨(R u96 Z1433 96),(R Z3118 u128 128),Z4159,(R u96 Z1433 96)⟩,⟨(R (R Z2005 u101 101) u111 111),Z3771,(R (R Z2005 u101 101) u111 111),(R (R Z2005 u101 101) u111 111)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z2068,Z3862,(R Z190 u66 66)⟩,⟨(R u82 Z907 82),(R u34 (R u18 Z2561 18) 34),Z3996,(R u82 Z907 82)⟩,⟨(R u96 Z1222 96),(R (R Z2880 u55 55) u64 64),Z4095,(R u96 Z1222 96)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3317,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z385,(R (R Z2217 u105 105) u111 111),Z3907,Z385⟩,⟨Z966,Z2634,Z4022,Z966⟩,⟨(R u82 Z1316 82),Z2965,Z4116,(R u82 Z1316 82)⟩,⟨Z1764,Z3560,Z1764,Z1764⟩⟩,⟨⟨(R u79 Z545 79),Z2258,Z3929,(R u79 Z545 79)⟩,⟨(R (R Z1075 u69 69) u93 93),Z2696,Z4041,(R (R Z1075 u69 69) u93 93)⟩,⟨(R Z1392 u95 95),(R u127 Z3062 127),Z4144,(R Z1392 u95 95)⟩,⟨(R u98 Z1840 98),Z3706,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z790,(R u110 Z2369 110),(R Z3954 u78 78),Z790⟩,⟨(R (R Z1155 u31 31) u55 55),Z2787,(R Z4060 u93 93),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1444,(R Z3122 u128 128),Z4163,Z1444⟩,⟨Z2011,Z3789,Z2011,Z2011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
