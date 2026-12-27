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
private def s2261153 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 34638307581975) (lf 66528037642343) (lf 3391859)) (node (lf 936845489248256140) (lf 1679561) (lf 132506789224625) (lf 11677319196)) (node (lf 1876137) (lf 53331750412305) (lf 16980549869) (lf 15369420854)) (node (lf 12684992653) (lf 123709622509769) (lf 3277113) (lf 133055940280416))) (node (node (lf 13355835527) (lf 11511308765289750364200) (lf 9150634525732254580904) (lf 3416479)) (node (lf 47832446984211) (lf 118210990497927) (lf 2007157) (lf 11677319203)) (node (lf 96218610196615) (lf 132505178579089) (lf 3293443) (lf 16107044922)) (node (lf 1450033) (lf 2072801) (lf 3211591) (lf 133056342933606))) (node (node (lf 15944059559947) (lf 1414164371814629418) (lf 68727060930667) (lf 100065222246416)) (node (lf 84628054252200188107210760) (lf 14027399305) (lf 9298276040562678857908) (lf 15435874339)) (node (lf 11342766217) (lf 7852466261) (lf 3473689) (lf 16107044931)) (node (lf 11879686289) (lf 12987084341976047943712) (lf 3490135) (lf 11879686289))) (node (node (lf 113811198713999) (lf 12617973936) (lf 139104396091565) (lf 100065759117336)) (node (lf 53328528777233) (lf 44535523106831) (lf 13872528070710125199416) (lf 123156980039726)) (node (lf 95669055742114) (lf 12617996332616565440534) (lf 3260715) (lf 136353267253326)) (node (lf 133052988022946) (lf 958565) (lf 3309929) (lf 133052988022946)))) (node (node (node (lf 1105927) (lf 11437260579116744491030) (lf 66527500754985) (lf 3252619)) (node (lf 5570224147) (lf 1876173) (lf 132506722107568) (lf 1597468)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 1056863) (lf 133053121708086)) (node (lf 25841409253391) (lf 119311441666201) (lf 3473723) (lf 15436914790))) (node (node (lf 22541666230281) (lf 12416639129) (lf 59930565173291) (lf 3539325)) (node (lf 14429659287) (lf 7896134315035445444742) (lf 68727329415253) (lf 475171)) (node (lf 127005338427527) (lf 132506252353681) (lf 3449251) (lf 13825065027)) (node (lf 62125695688745) (lf 16980385997) (lf 3359055) (lf 133056611369066))) (node (node (lf 1171471) (lf 33539064438813) (lf 68726792478765) (lf 117657408552976)) (node (lf 972878684850667668) (lf 58829174317131) (lf 2039991) (lf 16107462768)) (node (lf 15637815465) (lf 1745045) (lf 3391773) (lf 16643981379)) (node (lf 16174686377) (lf 63229100089443) (lf 3440993) (lf 16174686377))) (node (node (lf 1187857) (lf 12617973936) (lf 1974385) (lf 117657945423896)) (node (lf 417827) (lf 12322848423588720590862) (lf 16712016089) (lf 128654538260526)) (node (lf 4094009387) (lf 118761685827734) (lf 3457327) (lf 15369683030)) (node (lf 4094107701) (lf 2007269) (lf 3178861) (lf 4094107701)))) (node (node (node (lf 4764917767) (lf 828762948696850582) (lf 136905372803303) (lf 3449251)) (node (lf 29139004497941) (lf 47834058006599) (lf 64329148424243) (lf 827420)) (node (lf 56628540153895) (lf 123709085573321) (lf 8658067577) (lf 1597498)) (node (lf 11142112669538808283150) (lf 136904298930377) (lf 3547567) (lf 16241279077))) (node (node (lf 92919001325703) (lf 12416524441) (lf 1630361895557480490) (lf 3441023)) (node (lf 14429905047) (lf 5973352521) (lf 112434676557187076642734132) (lf 13825064995)) (node (lf 1384489) (lf 63227757764691) (lf 3383707) (lf 15033172035)) (node (lf 97318524526737) (lf 6376054863) (lf 3539279) (lf 136355548954736))) (node (node (lf 43433863553039) (lf 68723570745373) (lf 110016824868412175078228012) (lf 128652524994576)) (node (lf 1279039888305586188) (lf 7315497035) (lf 1892567) (lf 16644333688)) (node (lf 1400875) (lf 52232775721031) (lf 3195173) (lf 117661569302606)) (node (lf 32439284441139) (lf 133606435250403) (lf 3539297) (lf 32439284441139))) (node (node (lf 82209907429036952849072140) (lf 680003) (lf 70926084153393) (lf 126454038577176)) (node (lf 1466531) (lf 114363102445710) (lf 1121530463204868280) (lf 138550143057966)) (node (lf 7315365933) (lf 53332287348761) (lf 3277107) (lf 133055269191766)) (node (lf 12416622741) (lf 1612345848116297766) (lf 3375473) (lf 12416622741)))) (node (node (node (lf 11208302727) (lf 66524279136297) (lf 136905372803241) (lf 3187075)) (node (lf 30238247673875) (lf 56630687883271) (lf 1666395090623021106) (lf 16107044892)) (node (lf 56628540137479) (lf 123709085573265) (lf 8658034785) (lf 827450)) (node (lf 96768768688294) (lf 8265118743802991411352) (lf 3260741) (lf 16912449637))) (node (node (lf 900812294115631238) (lf 33539064487979) (lf 15839617194) (lf 83572547584016)) (node (lf 31338296188951) (lf 15638012103) (lf 139104933028021) (lf 15033172003)) (node (lf 7046897705) (lf 12470386349580669698066) (lf 3457297) (lf 15435874371)) (node (lf 132503030849705) (lf 12986944728738332016672) (lf 3293523) (lf 138555109113976))) (node (node (lf 96216999387271) (lf 4228341815) (lf 132507057873069) (lf 138548129792016)) (node (lf 1237135) (lf 14027432077) (lf 2039929) (lf 11677491246)) (node (lf 58827831894059) (lf 47834326425623) (lf 3162407) (lf 126457662455886)) (node (lf 63225878470707) (lf 1876069) (lf 3359079) (lf 63225878470707))) (node (node (lf 114908697059465) (lf 11953940565911115726914) (lf 13577380161131920359472) (lf 136349643374616)) (node (lf 1417379) (lf 62127843434573) (lf 1711438235534524524) (lf 113261912113206)) (node (lf 15906218155) (lf 66526963769417) (lf 3473719) (lf 15369764960)) (node (lf 9002857885867424759956) (lf 15504007367) (lf 3482023) (lf 9002857885867424759956))))) (node (node (node (node (lf 1335431) (lf 11437260579666835947558) (lf 62129454243913) (lf 3424627)) (node (lf 936845489248256136) (lf 1745097) (lf 132506990739664) (lf 12214255644)) (node (lf 1482925) (lf 62127843434513) (lf 16980549821) (lf 126456051843126)) (node (lf 15906349229) (lf 136904298930391) (lf 3359035) (lf 136354475212896))) (node (node (lf 11208417415) (lf 11511308765289616048152) (lf 9150666052578913616040) (lf 3441021)) (node (lf 47832446984199) (lf 127008023109831) (lf 68727597867123) (lf 11678277678)) (node (lf 127005338443943) (lf 132506252353737) (lf 3326211) (lf 16241279034)) (node (lf 26941189365777) (lf 2072789) (lf 3342663) (lf 136354877866086))) (node (node (lf 24740957921293) (lf 1548349) (lf 62129722712141) (lf 9664151568)) (node (lf 119309428007063) (lf 15638143177) (lf 2040051) (lf 15436374118)) (node (lf 15637749927) (lf 1777877) (lf 3490073) (lf 16107724912)) (node (lf 16174686381) (lf 15101272273) (lf 3318163) (lf 16174686381))) (node (node (lf 11745222791) (lf 1540280) (lf 8855504637150434525356) (lf 10201022488)) (node (lf 53328528744465) (lf 52232104534087) (lf 13872528070710125068344) (lf 11677769774)) (node (lf 128654404575394) (lf 119311441649815) (lf 3359023) (lf 138552290541646)) (node (lf 133053122240674) (lf 1876195) (lf 3359083) (lf 133053122240674)))) (node (node (node (lf 1543626759) (lf 101717107859607) (lf 66528037642313) (lf 3375481)) (node (lf 5570453523) (lf 1876181) (lf 1085497268139327664) (lf 13825064988)) (node (lf 1368103) (lf 123709085573325) (lf 1056831) (lf 136351656640566)) (node (lf 11142112670088899674150) (lf 136904298930389) (lf 3506491) (lf 15705350250))) (node (node (lf 40133852274697) (lf 16711622839) (lf 1630362445917470794) (lf 3359103)) (node (lf 118207768879239) (lf 8486466154191170060422) (lf 68727329415221) (lf 1335354)) (node (lf 6715398561535624495238) (lf 8265082710607389065360) (lf 3482023) (lf 13826023502)) (node (lf 62125695688721) (lf 138553499222220) (lf 3440975) (lf 136355146301546))) (node (node (lf 25839664226315) (lf 68723570860077) (lf 59930564993069) (lf 123154966773776)) (node (lf 972878684850667656) (lf 58829174300683) (lf 1990887) (lf 16241279011)) (node (lf 12416524425) (lf 1761367) (lf 3490077) (lf 16644595832)) (node (lf 16174686353) (lf 106993846205060452603936802) (lf 3473761) (lf 16174686353))) (node (node (lf 9346855575561) (lf 1597507) (lf 62129722695761) (lf 123155503644696)) (node (lf 811043) (lf 12322848423038629232654) (lf 16712016057) (lf 131953073193006)) (node (lf 7315234859) (lf 1777753) (lf 3506479) (lf 126458199326806)) (node (lf 12416622771) (lf 1892455) (lf 3244397) (lf 12416622771)))) (node (node (node (lf 4765048839) (lf 1515577) (lf 132506789404873) (lf 3473785)) (node (lf 46731190542357) (lf 56630687899719) (lf 1666395641519816786) (lf 1875996)) (node (lf 30239724199943) (lf 132505178595529) (lf 8658067569) (lf 13825065018)) (node (lf 97318524510351) (lf 123709622395033) (lf 3178821) (lf 16242221170))) (node (node (lf 110511187370119) (lf 16711622825) (lf 130307900334251) (lf 3473791)) (node (lf 963870386017198214) (lf 99135754527527676485877768) (lf 139104933028083) (lf 13825761358)) (node (lf 7046766631) (lf 47834460741651) (lf 3522823) (lf 15033983072)) (node (lf 132503030849709) (lf 1843297) (lf 3162451) (lf 138554572243056))) (node (node (lf 43433863536651) (lf 16980091061) (lf 110016824881924623227781164) (lf 131951059927056)) (node (lf 1279055281669775380) (lf 5167996941) (lf 1892535) (lf 16912769148)) (node (lf 32438747504683) (lf 52232775720983) (lf 3260709) (lf 123159127523406)) (node (lf 63225878454323) (lf 8634112179769926238370) (lf 3162467) (lf 63225878454323))) (node (node (lf 82209907429036952849072136) (lf 811075) (lf 13577380161132188991568) (lf 128653061865496)) (node (lf 1859747) (lf 13893157006) (lf 2072701) (lf 12214288438)) (node (lf 11879686315) (lf 66526426882121) (lf 3359031) (lf 136353804124246)) (node (lf 16443187381) (lf 1612345848116068390) (lf 3408241) (lf 16443187381)))) (node (node (node (lf 13355786375) (lf 66524279136281) (lf 132506789159081) (lf 3219847)) (node (lf 47830433718291) (lf 98530627489893313900199942) (lf 16443662563) (lf 16241279004)) (node (lf 88859811084653856798556166) (lf 132505178595473) (lf 8657969249) (lf 1876026)) (node (lf 96768768688270) (lf 9150562459341049888920) (lf 3293509) (lf 16913309820))) (node (node (lf 900812294652502150) (lf 11584834534455804051498) (lf 129758144512170) (lf 9663905808)) (node (lf 48929945346057) (lf 13490512009) (lf 9298276040563618513108) (lf 15033720928)) (node (lf 89464347826477860678582280) (lf 12470512450370236071954) (lf 3490065) (lf 15436636262)) (node (lf 11879702673) (lf 12987084341976450662432) (lf 3359063) (lf 11879702673))) (node (node (lf 113809185431687) (lf 4228341807) (lf 139104127639757) (lf 10200776728)) (node (lf 1228942) (lf 1941709) (lf 66528306077785) (lf 13087653934)) (node (lf 58827831861259) (lf 12617996333166656897094) (lf 3211559) (lf 128656685744206)) (node (lf 63225878437907) (lf 827491) (lf 3408231) (lf 63225878437907))) (node (node (lf 114910844559497) (lf 1646787) (lf 132507057856721) (lf 138548666662936)) (node (lf 1482915) (lf 44535523155985) (lf 14020102025498824900668) (lf 117659958689846)) (node (lf 12685025453) (lf 66526963769369) (lf 3506487) (lf 126458870415456)) (node (lf 1499191) (lf 15504007335) (lf 3506545) (lf 1499191))))) (node (node (node (node (lf 1597575) (lf 11437260579666835947542) (lf 62129454243881) (lf 3539315)) (node (lf 936845489248239752) (lf 1876169) (lf 132506990739632) (lf 475164)) (node (lf 1876141) (lf 62128917192781) (lf 16980484285) (lf 128655075131446)) (node (lf 1433647) (lf 123709622509721) (lf 3391803) (lf 138553498501216))) (node (node (lf 13355901063) (lf 12416639157) (lf 1925227) (lf 3473789)) (node (lf 10268893319) (lf 118211393151111) (lf 66528306159701) (lf 12214255651)) (node (lf 100617059360903) (lf 123709085524113) (lf 3350935) (lf 16643981370)) (node (lf 62125695688749) (lf 2072781) (lf 3490121) (lf 138553901154406))) (node (node (lf 42333143965709) (lf 33539064504349) (lf 62129722712109) (lf 13087408144)) (node (lf 828746454143238280) (lf 14564270217) (lf 2040039) (lf 15704809578)) (node (lf 12416589993) (lf 14564368533) (lf 3522841) (lf 16241279043)) (node (lf 132503030833297) (lf 15101264080) (lf 3375457) (lf 132503030833297))) (node (node (lf 13892706439) (lf 1540272) (lf 9298226494919463764140) (lf 13087473688)) (node (lf 319523) (lf 12322848423588720623686) (lf 13872528070709319761976) (lf 15369355310)) (node (lf 1417261) (lf 14564384919) (lf 3408175) (lf 123159664394326)) (node (lf 1482805) (lf 1908965) (lf 3391851) (lf 1482805)))) (node (node (node (lf 2617368583) (lf 12416639127) (lf 66528037642281) (lf 3408249)) (node (lf 1220629) (lf 1026937276964864194) (lf 1990771) (lf 14362001436)) (node (lf 30239724216359) (lf 132505178595533) (lf 778303) (lf 138550679928886)) (node (lf 11142112670088899674126) (lf 123709622493337) (lf 3522875) (lf 16107044965))) (node (node (lf 9740205152083657170950) (lf 12416622745) (lf 1630362445917470762) (lf 3383707)) (node (lf 12282159239) (lf 1646665) (lf 68727597867093) (lf 1335363)) (node (lf 8486285992611741450374) (lf 8855378520966094717072) (lf 3514795) (lf 14362001475)) (node (lf 62125695639569) (lf 6510338135) (lf 3457359) (lf 138554169589866))) (node (node (lf 43431850270731) (lf 68723570860061) (lf 68727060930637) (lf 15369109520)) (node (lf 972878684850651272) (lf 12175328511995280900106) (lf 1990871) (lf 16241680498)) (node (lf 15637881001) (lf 52232775721043) (lf 3522845) (lf 16912449603)) (node (lf 8855234388183685070992) (lf 106994141352965631956762658) (lf 3490145) (lf 8855234388183685070992))) (node (node (lf 44533509398537) (lf 581699) (lf 62129722695729) (lf 10201374744)) (node (lf 1368227) (lf 13960339654) (lf 16711884985) (lf 133052584837166)) (node (lf 4094042157) (lf 66526426882133) (lf 3522863) (lf 128657222615126)) (node (lf 12685058227) (lf 57731273482279) (lf 3342701) (lf 12685058227)))) (node (node (node (lf 79187223900077411688054791) (lf 31339772813337) (lf 132506789404841) (lf 3506553)) (node (lf 14228553877) (lf 56630687948871) (lf 1666395641519816754) (lf 15435874332)) (node (lf 56628540203047) (lf 114912858284177) (lf 8658067553) (lf 14362001466)) (node (lf 97318524477583) (lf 136904298930329) (lf 3195205) (lf 16643981413))) (node (node (lf 110511187435657) (lf 16711622809) (lf 15839617250) (lf 3506559)) (node (lf 1253401) (lf 14027399367) (lf 139104664576213) (lf 14362001443)) (node (lf 3825606697) (lf 63227623530515) (lf 3326217) (lf 1876035)) (node (lf 11879702697) (lf 53332287299617) (lf 3195219) (lf 136355683172466))) (node (node (lf 43433863536647) (lf 16980091053) (lf 139104396091627) (lf 133050571571216)) (node (lf 1279055281669775372) (lf 1712333) (lf 1761463) (lf 100067235512366)) (node (lf 58827831877675) (lf 48934106488855) (lf 3309861) (lf 13825253454)) (node (lf 63225475784723) (lf 8929260084949279064226) (lf 3309923) (lf 63225475784723))) (node (node (lf 82209907429036952849055752) (lf 1630403) (lf 13577380161132188991536) (lf 131951596797976)) (node (lf 10773348927599370633250) (lf 1712209) (lf 70926889558125) (lf 12214362166)) (node (lf 12684992683) (lf 66526426882073) (lf 3408183) (lf 138552827412566)) (node (lf 12685058197) (lf 1612345298024710182) (lf 3441009) (lf 12685058197)))) (node (node (node (lf 10134610055) (lf 66524279119897) (lf 9150666052579048063144) (lf 3375485)) (node (lf 47830433718279) (lf 118211393167559) (lf 16309313715) (lf 16643981340)) (node (lf 88859811120682653817520134) (lf 132506252353741) (lf 3162371) (lf 15435874362)) (node (lf 96768768655502) (lf 1843413) (lf 3342661) (lf 128658296356966))) (node (node (lf 2885804043) (lf 1414164371881812018) (lf 15772434602) (lf 10939924496)) (node (lf 84628054144109948558278664) (lf 14564335817) (lf 9150688575524852891828) (lf 1876003)) (node (lf 11879653543) (lf 5973385299) (lf 3522833) (lf 15704342595)) (node (lf 16174686383) (lf 12987084341976450596896) (lf 3408215) (lf 16174686383))) (node (node (lf 11745239183) (lf 4228309039) (lf 139104127639725) (lf 10939990040)) (node (lf 18143888220177) (lf 1695823) (lf 66528306077753) (lf 113261375242286)) (node (lf 90067113590792198824411146) (lf 12617996333166656897046) (lf 3522857) (lf 131955220676686)) (node (lf 92484965266054652776169490) (lf 860261) (lf 3424615) (lf 92484965266054652776169490))) (node (node (lf 792713258540826760) (lf 1679555) (lf 132507057856689) (lf 286748)) (node (lf 1417385) (lf 53331750412361) (lf 1711438235534524476) (lf 123157516910646)) (node (lf 11879686285) (lf 66526426767385) (lf 3522871) (lf 128657893703776)) (node (lf 34638441930803) (lf 1044962122311188646) (lf 3539313) (lf 34638441930803))))) (node (node (node (node (lf 13020446854) (lf 11437260579666835849238) (lf 66527500755017) (lf 3178869)) (node (lf 3422740499) (lf 1745101) (lf 132506990543024) (lf 548892)) (node (lf 1876149) (lf 62128917192777) (lf 139104597409980) (lf 131953610063926)) (node (lf 34637770743847) (lf 136903762043081) (lf 3440955) (lf 15435874405))) (node (node (lf 13356032135) (lf 12416639145) (lf 59930565173323) (lf 3506557)) (node (lf 12282175639) (lf 127007486173319) (lf 66528306159669) (lf 12215148598)) (node (lf 127005875364007) (lf 132505178546321) (lf 3416479) (lf 16912449594)) (node (lf 26941189333009) (lf 16980386005) (lf 3162443) (lf 131957099724906))) (node (node (lf 13691617421) (lf 68723570860085) (lf 68726792478797) (lf 113259361976336)) (node (lf 972861642219094152) (lf 15638012041) (lf 2040023) (lf 16107044899)) (node (lf 11879653513) (lf 2007253) (lf 3375389) (lf 16241942642)) (node (lf 11879653521) (lf 1859683) (lf 3408225) (lf 11879653521))) (node (node (lf 13892968591) (lf 1507504) (lf 9298240007367613317292) (lf 113259898847256)) (node (lf 352291) (lf 12322848423588720623630) (lf 16712114361) (lf 126455514972206)) (node (lf 3288703019) (lf 14430036119) (lf 3440943) (lf 14362124374)) (node (lf 4094074931) (lf 1941733) (lf 3457387) (lf 4094074931)))) (node (node (node (lf 4764852231) (lf 12282290327) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 15944596496403) (lf 1630279) (lf 64329148555315) (lf 15033171996)) (node (lf 56628003282983) (lf 114912858316945) (lf 210015311609918) (lf 548922)) (node (lf 11142112670088899641358) (lf 136903762026649) (lf 3350935) (lf 16108003440))) (node (node (lf 84122371432583) (lf 16711622837) (lf 1630362445917274154) (lf 3408255)) (node (lf 14429642887) (lf 7047028807) (lf 68727597867061) (lf 1597603)) (node (lf 8486322021408760414342) (lf 8855446076609772716176) (lf 3547567) (lf 14362894422)) (node (lf 11879702701) (lf 6510338127) (lf 3490127) (lf 133057014022256))) (node (node (lf 43431850270727) (lf 68723570810909) (lf 68727060930605) (lf 126453501706256)) (node (lf 10478020867438799912972) (lf 5436448843) (lf 1990839) (lf 16643981347)) (node (lf 15637749897) (lf 48934106587159) (lf 3178789) (lf 16913031292)) (node (lf 1466419) (lf 106994141370980030466244642) (lf 3514795) (lf 1466419))) (node (node (lf 82209907429028706310520840) (lf 614467) (lf 62129722499121) (lf 15369175064)) (node (lf 1400995) (lf 13960339598) (lf 136905641238745) (lf 136351119769646)) (node (lf 7315267629) (lf 66526963769431) (lf 3162419) (lf 131955757547606)) (node (lf 12685090997) (lf 1612345848116297798) (lf 3285391) (lf 12685090997)))) (node (node (node (lf 9597689991) (lf 66524279136309) (lf 136905372803273) (lf 3539321)) (node (lf 1237015) (lf 47834057990151) (lf 1666395641519685682) (lf 15704342556)) (node (lf 56628003266567) (lf 132506252353743) (lf 8658034801) (lf 15033172026)) (node (lf 792729753094504590) (lf 136903761928345) (lf 3227973) (lf 16644874360))) (node (node (lf 110512261177481) (lf 9150418326558640242840) (lf 129758144512170) (lf 3539327)) (node (lf 31337759301653) (lf 14564270279) (lf 139104664576181) (lf 14362632278)) (node (lf 7046832169) (lf 63227757748243) (lf 3375377) (lf 1876163)) (node (lf 97318524493969) (lf 12987084341976450662480) (lf 3277139) (lf 138554706460786))) (node (node (lf 9731956871) (lf 138551150149804) (lf 132507057873101) (lf 136349106503696)) (node (lf 10478020867438799912972) (lf 15906513101) (lf 1117025763931635894) (lf 11677417518)) (node (lf 32438747488267) (lf 52232641470487) (lf 3326245) (lf 15369617486)) (node (lf 32439284424723) (lf 8929278099347788546210) (lf 3342691) (lf 32439284424723))) (node (node (lf 97316511015049) (lf 1859779) (lf 13577380161132188794928) (lf 133051108442136)) (node (lf 1384611) (lf 53331750412365) (lf 70926889558077) (lf 13087719478)) (node (lf 11611234445) (lf 66526963769429) (lf 3424567) (lf 15033213024)) (node (lf 16443220149) (lf 128108608413863) (lf 3457393) (lf 16443220149)))) (node (node (node (lf 11208351879) (lf 66524279021593) (lf 8855486620552901755048) (lf 3391869)) (node (lf 47832447000599) (lf 127007486189767) (lf 134156727894194) (lf 16912449564)) (node (lf 100617059377319) (lf 123709085556881) (lf 3187075) (lf 15704342586)) (node (lf 96218677297294) (lf 1843405) (lf 3162439) (lf 131956831289446))) (node (node (lf 5033287691) (lf 1414164371881812010) (lf 1941613) (lf 95667175669776)) (node (lf 84628054252200188107210772) (lf 15638077641) (lf 9298262528114529304756) (lf 1876131)) (node (lf 12416524455) (lf 7852433491) (lf 3408153) (lf 15705071722)) (node (lf 132503030849681) (lf 106390194929471083827036192) (lf 3424599) (lf 132503030849681))) (node (node (lf 13892722831) (lf 12685090993) (lf 139104396091597) (lf 95667712540696)) (node (lf 53328528777241) (lf 44535523139655) (lf 13872528070710125199448) (lf 117659421818926)) (node (lf 129204361732267) (lf 12617996333166656798742) (lf 3162411) (lf 133054732320846)) (node (lf 100067639189666) (lf 893029) (lf 3457383) (lf 100067639189666))) (node (node (lf 936828446616682632) (lf 1745091) (lf 132507057660081) (lf 1335324)) (node (lf 1482921) (lf 62128917192783) (lf 1711438235534458940) (lf 12214640694)) (node (lf 15906250925) (lf 123709622509781) (lf 3211577) (lf 131956428636256)) (node (lf 31339772796967) (lf 1908841) (lf 3359091) (lf 31339772796967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eee32581ab0dc1 0xa32228c3df08a1 0x18b42ec47bd857a 0x1f0630885668f7f) (w 0x10043c147c38bba 0xdec33a47c58ef6 0x183a3e3c7b10efe 0x18442fa47c98c22)) (q (w 0x1f3623c87cb8c1e 0x17222b1c62d0ac5 0xefc3e7c60f0c22 0x137a3e9c4e30fa3) (w 0x18ac28747d58802 0x18b430547d78a62 0x1f6e31685c48fb3 0x17143eec62d0c55))) (q (q (w 0x1f861df87df8a1e 0x17143f1c62d0b05 0x1f9e29585de8fcb 0x1f7430547e987ea) (w 0x13823f5c50f0fbb 0x1f642b947ed8c16 0x1f6613b84348ae7 0x18ac3f7c62d0be1)) (q (w 0xc3c18a828c8fe3 0x14ee2e7853a861f 0x17c23f9c1150315 0x18d428745638ac6) (w 0x1fd614782f28c6b 0xefa3fbc0a501b5 0x6323fcc30901c6 0x18642b747fb82b2)))) (q (q (q (w 0xae41fb84208adf 0xfde0f984c08573 0x1444257824709f5 0x6a420684748ffb) (w 0x1ffe00c803a8353 0x11cc3f7c7ef0bb1 0x13943e584749003 0x200e28884410802)) (q (w 0x141a0f5c1eb03bd 0x120a402c17502f2 0x115421a480788aa 0x202e11681089013) (w 0x171a406c3930789 0xf12407c61f0c42 0x2a406d4811862e 0x205603387509027))) (q (q (w 0x205e39786b7000d 0x20661c280a9018d 0x206e36a80670df1 0x207637b86a7000d) (w 0x207e369874f000d 0x1732410c5310c39 0x17e42d648238b9e 0x20960e482668b5b)) (q (w 0x16ba413c3230789 0x15ae2b585af8b9e 0x5ec0e482530211 0x15da414c26704c6) (w 0x20b6103882b8a52 0x1a417c6210b09 0x1a418c6bb0e66 0x95a419c7110d56))))) (q (q (q (q (w 0x98c133883582f6 0x9e4292859c906f 0xc4414648398aae 0xf141d483a71077) (w 0x20fe15182ec907b 0x143a41dc39f1075 0xe9c14646318c62 0x5fc13248418752)) (q (w 0x202e118880a9087 0x205a422c52b0ad1 0x1d92423c831075a 0x1b82424c3af0762) (w 0x81a425c75300ce 0x19c36f484d8426 0x212e42583ad0ea2 0x205a35fc6bf000d))) (q (q (w 0x14b42bd484f8762 0x16fe30885be8a5b 0x182c2ddc62d0b75 0x214e2fc863290a3) (w 0x63c2b4c50f0ad2 0x8a405380c490ab 0x15b6297856c90af 0x216612a81af04c9)) (q (w 0x1c2a42dc3a50519 0x217637e86fb06de 0xd7c42fc5bb0b89 0x218e310861e90c3) (w 0x422432c39d0519 0x1b4c3788867835e 0x19c0cd48698f36 0x21a40da86f090d7)))) (q (q (q (w 0x1da435b810890d3 0x21be2c9827890db 0x21c61f383e90a0d 0x21ce3cd86d30211) (w 0x155a43ac25504c9 0x219a292c0f50a4a 0xeb438a4557836a 0x15d243bc71710cf)) (q (w 0x82411e8879905e 0x16a631685a890f7 0x21f63b183170f65 0x21fe28a85110f05) (w 0x220628b851b0f05 0x220e37e85190e15 0x1b84084855710e9 0x155e35d87790f0a))) (q (q (w 0x9922bbc7c10aed 0x221612a87c18386 0x221e33d85130ce9 0x7d41a4c3490129) (w 0x222e13a82aa9113 0x252446c8890199 0x215c446834503ea 0xfca447c22904c6)) (q (w 0x1fbc23c48918802 0x1a8c36d80068fdf 0x1cac35980069127 0x225e1e4877c912b) (w 0x22663bd85190f45 0x1082096c0ed0259 0x226e2438485057e 0x22043bf85190f61)))))) (q (q (q (q (q (w 0xaf416184889103 0x17de29585f6913b 0x227e36f836f0ddd 0x22861f382d708cd) (w 0x139c11b814504c9 0x18b42f148a383e6 0x22963e584e48bc7 0x29400348a788e6)) (q (w 0xa9c17848a981b6 0x22b60ac823e9157 0x1c5c34788af849a 0x40c11b48b18a1a) (w 0x9417948b381fa 0x22a410680b3116b 0x1d4c399834b01b6 0x22de1d686bb0762))) (q (q (w 0x22dc45cc065108d 0xd2c1d883ad0ea6 0x22ee3088602916f 0x66416b817908c9) (w 0x1dfc3708489090a 0xffc3e2810b022a 0x182c2ba84e10406 0x17fc30085310a4e)) (q (w 0x1de42868509092a 0x128c3be877b0792 0x1b8245ec7830f0a 0x1f1408a877f037a) (w 0x182c2ba84e10406 0x17fc30085310a4e 0x14342848495117a 0x128c3be877b0792)))) (q (q (q (w 0x1c5a45ec7830f0a 0x84c45ec8bd03b2 0x1e0426a86fd09a2 0x22fe45b8765099a) (w 0x1212316c62d0bfd 0x13841ff84f9087e 0x230630e860b0a12 0x122424282d708c9)) (q (w 0xda2461c101029a 0x19400348c584ea 0x13f441085fe918f 0x14240ec824d092a) (w 0x232615282f29043 0x1f3c1e048cb800e 0x9f413f83aa919b 0x1aac410867e919f))) (q (q (w 0x1b1436684a30792 0x1c468c6a70d86 0x134426a8065119e 0x7bc12b48d3899a) (w 0x235e30584e491ab 0x205a46cc065102d 0x234e03288b711a6 0x183c27e85290c45)) (q (w 0x12540ec87128c1f 0x202c0e188c091b7 0xdec20086670eba 0x14c430584e309c2) (w 0x128c1e488db0bfe 0x133437c87590ebe 0x1d5c3ad84d509a2 0x142446986b30ea2))))) (q (q (q (q (w 0x22fc1d788b70426 0x14c42ff88da9017 0x199c1bd84e30c16 0x1d7c25183c91152) (w 0x134426686f90eb2 0x1acc3a8875b09aa 0xebc10985090e56 0x234e05780069183)) (q (w 0x1e8246dc3e708c9 0x1dc246ec4d1099a 0x237646e876b0996 0x14242208401114d) (w 0x8fc3f283c0914f 0x37c0ac824d05ea 0x1a3443b82f10dbe 0x94011819f0eda))) (q (q (w 0x22cc0038163015e 0x143428480db041a 0x233c45b880b1182 0x8da1e0c8bf06f6) (w 0x3dc07d86b709aa 0x230646980da8fcb 0x19a246fc8630c19 0x202c3f283c11182)) (q (w 0x1ada1e0c8cf116e 0xf0445480db0152 0xf0640588b7119e 0x1b4e369874f1181) (w 0x1b4c3f2c065103d 0x22dc1e087630eea 0x232a1e0c8bf075e 0x1d843b986d3918e)))) (q (q (q (w 0xebc1e086d10e96 0x12121e0c8b7117e 0x1dbc36f880b837a 0x80c21f8441022a) (w 0x149c30e857509fe 0x8f42c185850a62 0x21dc346824d03b2 0x1db437d850d0a12)) (q (w 0x84c3b587710eea 0x13ac26184c50992 0x1b8245bc3c1098e 0x22fe0858115033a) (w 0x14ac2ef87f507e9 0x143445f82070af2 0x9340ec887a8feb 0x1b8438b81150d1e))) (q (q (w 0xf2404f87f5035e 0x1e043a9866b0212 0x1e143be86fd0ef6 0x22dc1d686bb0ef2) (w 0x143411a822f0466 0x130c26284c90426 0x1fd61e084c71092 0x15de0c885770405)) (q (w 0x1d4245bc1d902b2 0x131c42486b7118e 0x22de28688b6917f 0x232e3a980651061) (w 0x233c3fa88bf075a 0xf061e084c71092 0x42a786190a39 0x129427147f581ea))))))) (q (q (q (q (q (q (w 0x1c4435588c6917f 0x231a470c3af0e26 0x238e366875f0e8e 0x1c5a472c37b09c5) (w 0x23a63be88e782b2 0x1b14475c8c70eb5 0x23be1d788ed8e7e 0x20c2478c6210c01)) (q (w 0x23d637088f380c6 0x23de36e80631129 0x15d427183530409 0x180429885270c16) (w 0xd4e28685090bfe 0xd34102857309c5 0x14241a9849706ae 0x1cec46343538a1a))) (q (q (w 0xd5e26887590d86 0xebc2ffc8d90ea1 0x13143b948f9875a 0x23743ba876b0946) (w 0x1a9c46386f891f7 0x64247ec4d50dee 0x212446548ff82b2 0x180431085da9197)) (q (w 0x149c2c288b09203 0x99c0d0818f0aca 0x12428688f5022a 0x13443bd84d50dfa) (w 0xf043c288cb0efa 0x3e407d82569207 0x2416467800704c6 0x19447088210d15)))) (q (q (q (w 0xd1404a48e1875e 0xf044708904868b 0xb1401c48e19206 0x23861e488e0920b) (w 0x23843f2c7e50ec5 0x17fa470c903075e 0xeb41d788e106ae 0x13443b943579206)) (q (w 0x131c3b548e18f46 0x240a470c8e1098a 0x1d2c46348f991f2 0x1f92483c7610da2) (w 0x23e23f2c9070946 0x23b41ab87e5098e 0x1dc21abc903075e 0x1dca3f2c4c3098e))) (q (q (w 0x1f963f287b5099a 0xd5c2ff84cd11c5 0xd5e48183ad075e 0x238e37d84cf0ee1) (w 0x238c26a84cd0e11 0x42c0e7821091c7 0xd5c47e85fe91db 0xd5e48183af075a)) (q (w 0x147628f851d0001 0x205a28fc82f0bb5 0x218c2f945ff916a 0x1d442ff80da91f3) (w 0x23f61ab85ff9092 0x66c130817502c5 0xbd417749038d76 0x149c2f98477120f))))) (q (q (q (q (w 0x1dfc22084ff0c3e 0x142448181a1037a 0x240e42487530efa 0x1a3c3c2824d0e2d) (w 0x242e01180da9213 0x1e141e089091205 0x240e1ab88fd075a 0x764251821b06a5)) (q (w 0x132c26287810f06 0x243625184969213 0x1252484c3ad1211 0x1594301818b11da) (w 0x161c0ac85270a52 0xf2445887170b0a 0x1e0c3c0877b0946 0x132426784d3015a))) (q (q (w 0x21140c548b18a1a 0x1dec11d81150b12 0x9340ac890903b2 0x20b2476c3ad0a1a) (w 0x62c3c185670436 0x1dec3c081150986 0x143404f890911da 0x20c2416c159075a)) (q (w 0x1c5c41686fd1162 0x22a4335868f0342 0x1392416c3ad0d76 0x99a454c2070ae6) (w 0x1df448186e1105a 0xf0447e83ad0f0a 0x58a1e0c8cf06ae 0x18842b2482d82e6)))) (q (q (q (w 0x672476c5851163 0x67a416c19f105a 0x20b447ec0ed01de 0x1c46886d0905b) (w 0x95c13048d1903e 0x240e07e80ff0392 0x1bba468c8c911a1 0x2342484c72502b2)) (q (w 0x134426384d506ae 0x234646783c1099a 0x243e3c083af0ebd 0x244637e83af0df1) (w 0x244e3c183af0ec1 0x24563b183af0f09 0x1a2c1e488210e25 0x13441d7875b0eb2))) (q (q (w 0x86c45e49178946 0x245440989170cd6 0x234448789111226 0x134426384d506ae) (w 0xa321abc3c1099a 0x76412043c18626 0x4540c848bd8a1a 0x14be297858c91a3)) (q (w 0x93421a843f09fd 0x1da43ba868d07aa 0x142417982a5054e 0x128c27e42a7875a) (w 0x131c12689130b1b 0xa9c3a889150d16 0xd5c28488cf000e 0x3bc24683ad075e)))))) (q (q (q (q (q (w 0xa9e2c185310c3a 0x1b72489c3d50869 0x3bc003806300ca 0x24561d782a7119e) (w 0x5843c481791225 0x24540c28191022a 0xd5c28684d1119e 0x1594246815101de)) (q (w 0xa9c02485850a4e 0x24561e384349227 0x58447d8179092a 0x212c0c28191022a) (w 0xeb41d783570a1a 0x15940ec815101de 0x14a430185850a4e 0xa9e15380490b0e))) (q (q (w 0xa9a301c21b11c9 0xa9e0a888bd1226 0xebc46786d30e25 0xa9e07782a710ce) (w 0x180e1bd88cd0c05 0x58400380671191 0x1b4e1ea843502f2 0x135426887010df2)) (q (w 0x6f4450484b81de 0x4941778867833a 0x5e40b0881700ce 0x1bec26983d5086a) (w 0x212c3a8876901de 0xeb41d7848d119e 0x36a153c357054e 0x205c03282f3004a)))) (q (q (q (w 0x212e1d683af0ea2 0x13343af87930da5 0xebc1ab88cf1096 0xa9c46e83eb01de) (w 0xf5421e42a7875a 0xfd2369c7930d9a 0x176436f884b822a 0xa3c0138531033e)) (q (w 0x19427f82f30c3a 0x21dc3468817049a 0x10f421c83c7087e 0x1b4c26687750ea2) (w 0x237447183eb119e 0xeb41d783570a12 0x22e417945d9854e 0x1d4421e83d507f2))) (q (q (w 0xebc1ab87690d6e 0x176424682a7075a 0xf8c1ea46b7919e 0x1f8c30e46d381e6) (w 0x1344369843c90ef 0xa9c1ab88cf0d6e 0x36a153c5d9091a 0x187427e45d980ca)) (q (w 0x76411e85830a62 0xa9c3c2850d0a12 0x22e60a8823e8d6f 0x232642485d90ea5) (w 0xa9c35b8781099a 0x5e443381608d6f 0xbbc21e8435004e 0x21243a9806505e6))))) (q (q (q (q (w 0x133c26984d50da6 0xa9c35d873306ae 0xd5e1798752804f 0x36405780251092) (w 0x1e02433c2a71062 0x131c26687830946 0x1bf443386b71192 0x1a3c418824d004e)) (q (w 0x9e15387850e2e 0x1d42153c4a306a5 0x13921a9c753075a 0x115421b46b78802) (w 0x2296452847890cf 0x13c243cc8790405 0x13243c148c9858e 0x131c37d48cd8dfa))) (q (q (w 0x18c00348cf8992 0x3bc22e88c102c2 0x1344369843d086a 0x76424c48e5899a) (w 0x131426183d491f7 0x133c26983d49227 0x216e1d1885a922f 0x1caa150c2a1000d)) (q (w 0xd4a48cc733075e 0x143446843539092 0xd9c01288469093 0x2464472835291a3) (w 0x36c46882f31237 0x246c01348d1804e 0x10d422e81609237 0x23943578277087a)))) (q (q (q (w 0x246c0328067108e 0x22da423c8d1004e 0x22c430048b7822a 0x9d414e885a8c03) (w 0x17e42f348d185e6 0x66a48dc58911cb 0x66a48ec17502f6 0x8c097491f827a)) (q (w 0x24860cd819f027a 0xa9413a86bf11a1 0xa8414642a5804e 0x9d435d87790543) (w 0x1acc3ab82a08d77 0xe8c1d286bb075e 0xa8613a8027054a 0x1792152c1d90479))) (q (q (w 0x1aee2ba86b38c42 0x234641883af1129 0xbcc46880031181 0xbcc48c48c18542) (w 0x10b2150c2a11182 0x17fa460c23f1236 0x1de442d45ff8542 0x9d415a85ff075a)) (q (w 0xd4c01382f305de 0x11fc23142a18542 0x2466297823a8bff 0x63248dc4130905) (w 0x23641a945638ac6 0x42c1fe43538542 0x22c645885e491b3 0x248e2868431031a)))))))) (q (q (q (q (q (q (q (w 0x1bdc35388c71221 0xebc03287128d4f 0xa843888717000e 0x231e0ac86ab8d56) (w 0x1df2475c3af11d5 0xa8442388c711de 0x1df439f88ea918f 0x1dec1d7875891d7)) (q (w 0x161429385651092 0x20a2477c90f117a 0xbb445b832f0426 0x1cdc39d874700be) (w 0x234413a827b04fa 0x13440248027000e 0x1aac26a86a7099a 0x9e42382a111d6))) (q (q (w 0x124013806511dd 0x135435384cd09a2 0x22f2013c2a10d56 0x21242b285270b0a) (w 0x1aac01386c30d9a 0xa8402488c70d4e 0xd4c26684d109aa 0x164c30c85b2804f)) (q (w 0x194033889286a7 0xebc2d9c8f70b27 0x9e150802711ea 0xa841a583ad1195) (w 0x18642d34027804e 0x169e25187628543 0x20ea353c74b000d 0x20a61e286ab873a)))) (q (q (q (w 0x1fda2d9c5b301b5 0xffc272484780ca 0x22f61628084916f 0x81a463c5090d6d) (w 0x110427f48cb8216 0x10c417183f491a3 0x149c29485e50bba 0x5640c885650ace)) (q (w 0x11da171c50d0792 0x18442ee45298882 0x17961cf828c8bbb 0xbb2308c3430519) (w 0x524210429d853a 0xa32475c483090e 0xa32477c37f0702 0x23bc1b448f58722))) (q (q (w 0x62c1f6842c91ef 0x17c42b285e708ea 0x162429885270a56 0x110411f85830b0a) (w 0x5642868509049a 0x149e1ce85e487db 0x2302295c37509c5 0x36417945318a1a)) (q (w 0x60c42140d984ea 0xbca2c2c8a10b07 0x45439d45e780ce 0x199432e80069087) (w 0x22860d082668cbb 0x230613381ef04c9 0x243e0e881d70fe9 0x100408a87ef07e1))))) (q (q (q (q (w 0x3dc00347ef8a12 0x2446191828c81ef 0xe6c492c2d50789 0x1d5a493c281050e) (w 0x2252494c7690762 0x20e407a492b909e 0x99c0bd82629073 0x1cbc1d8872a925b)) (q (w 0xe741cf828d125f 0x1d6c1d8876c9263 0x19241d886469267 0x1b741d886de926b) (w 0x1dbc1d8875c926f 0xf4e1f183d29273 0xde08080370519 0xefa49dc2b70551))) (q (q (w 0x173c2fd493d8612 0x2506126823e927f 0x1f7628787dd09c5 0x1f7c1dd49438946) (w 0xa410f80c0928b 0x133426883d4928f 0x119616d846487ab 0x10aa4a4c1c90909)) (q (w 0xaec01d494b8882 0x122200dc14b0036 0x217c1df42bb8822 0xe34146485f86be) (w 0xe2c47a494d8726 0x23d618e89108717 0x1224241817f08c9 0xdec3e884e49223)))) (q (q (q (w 0xea4a7c4010fa3 0x25460428081002e 0x10d248fc91f033d 0x17c178445b88b6) (w 0x24fe49f85cc92a7 0x14b6102852d0b81 0x144437584550de1 0xdec1dd49558a2e)) (q (w 0x25660e3826692af 0x18ba4adc62f0a1d 0x143c4aec61f0c42 0x9e24b0c4f912bf) (w 0x8041af459d8b3a 0x187427d420187ea 0x25961e3843c92c7 0xfbc28788530bbd))) (q (q (w 0x25922efc6eb0802 0x20041f7485382f2 0x18ac3ed83b69003 0x100417f88008c57) (w 0x17062e785c08fb7 0x2576287895d09fd 0x9044b2c52f0c6d 0x16442be49678a1e)) (q (w 0x143c10286370afb 0x25ae04f821b12d3 0x25b6177802105d9 0x16c179828f1001) (w 0x10044b682f5065e 0x1b7414a87da80b7 0x16e37086eb00b6 0xeda3edc24d0479)))))) (q (q (q (q (q (w 0x202400c473127e 0x84c133496f808e 0x25ce0a6826692e3 0x8024bac1c90912) (w 0x119a100c5bd0bb6 0x10fc372805b10a6 0x58421e405b8dce 0x93436b449d893a)) (q (w 0x173c31384fe8b7b 0xbd41db85db8b9a 0x804287462792da 0x13fc30f86210c5e) (w 0x16f431386dd052a 0x116424e849f078e 0x1b84013889f00b6 0xe8c1ce86f10d02))) (q (q (w 0x1b9c143843f0d46 0x133436f84cf0daa 0x224c1a384c30dde 0x8062be820880b7) (w 0x1bba02dc4cb00b5 0x16e02d89550986 0xaaa24ec05f0c7d 0x1f52155c2ed12da)) (q (w 0xb6c146461f8fd6 0x1b9436d805b0c4f 0x18be3f8850e80b7 0x9e23f5c40107dd) (w 0x1a8c46945978b2e 0x96436b46a38db6 0x214e41d82aa8fe3 0x143a2cdc59b04f1)))) (q (q (q (w 0xd4c13c462b8c56 0x234e4b2850e86a7 0x1b9a4aac61f0dd5 0x255437345df8bbe) (w 0xcbe02f832e92ab 0x1b82469c8d30479 0x259636f83ad073a 0x146437883a70dc1)) (q (w 0x90c13049778a22 0x25ee1a183c492f3 0x1bba4bec3ff0909 0x1b7c14a84c30bbe) (w 0x1fc448a86e7099a 0x18aa48ac4cf0daa 0x1b744bfc2ab05ea 0x16c36d87f1122a))) (q (q (w 0x1b8444f84cf0daa 0x245626684c3073a 0x173c2c589410dad 0xedc34081510b9a) (w 0x1fc41d186f10872 0x227c48a88eb05ea 0x16c372839d0dc2 0x133426786d50986)) (q (w 0x245647a88ea8b9b 0x1b744a0c2950bbd 0x1fc41e382d50556 0x1b7c37386db086a) (w 0x260416a88ea9303 0x1b6c37285cd051a 0x133426786d500b6 0x214a2e6c4c30dde))))) (q (q (q (q (w 0x1b94013893712ca 0x173626685cd0db6 0x25dc37589150dc1 0x1bbc2e685170a32) (w 0x16c36d86e50986 0x214e1e884348b9b 0x1b5202dc05b0b9a 0x9dc36945cd8456)) (q (w 0x5060a087fe8da7 0x7821e9c0f307a5 0x3b409541e181e2 0x12ee1f484ba8257) (w 0x12fa25ec3e90979 0x3cc1eb44bf87d2 0xaa613a82a887af 0x58a0b0c0ef02c1))) (q (q (w 0x3b4097416381de 0x78e07881e2825f 0x77a15cc3e50571 0xfa41fb41df81e2) (w 0x13061f484c087ef 0x1072231c3e708c5 0xf9420f441d87ca 0x108e1f28422883f)) (q (w 0x1082233c3e708cd 0x3c40f5442187ca 0x1ffe079891283d7 0x24ea489c0f3122d) (w 0x3cc1ea491584ea 0x1f5628b87d487ab 0x103a166c26f0599 0xf84258440f87ba)))) (q (q (q (w 0x77607481dc87c3 0xcea229c3df08a5 0x9c419c433b84e2 0x576073815c8673) (w 0x46a08ec0e50239 0x9b414d411b81ca 0xf3607583cc8537 0xf3a1e5c0eb0795)) (q (w 0x8a437943cf81d6 0x17fe1f385fe8963 0x6a23fcc51b0ff1 0x23f449041a98a2e) (w 0x1a9e36886a691fb 0x21ea368c51b1279 0x1464301487b84b2 0x217e1d6885e8c07))) (q (q (w 0x253a400c51b1001 0x148400049178a32 0x629180008a43 0x3d200ac5330029) (w 0x154407a45238a9e 0x153e2a980f48a67 0x4ea07ac55501e9 0x165413c413b8aba)) (q (w 0x9e62cc82788aa3 0x143a159c5a50565 0x18cc28745538c6e 0x152631085488a1f) (w 0x150a29cc5f90a71 0x173c2a545438b9e 0xace2e782b28a97 0x151229ec5910a79))))))) (q (q (q (q (q (q (w 0x16442a645458b22 0x562c880148a9b 0x174a09dc5910275 0x18642cf45558c32) (w 0x156630c85588abb 0x16d22afc6190abd 0x186c29945918c36 0x154630d85508a67)) (q (w 0x15822cac6090b2d 0x17bc2a745618bde 0x9e62f782788a9f 0x14822cbc5c30b71) (w 0x170c2cd45218b86 0x14d62c785348b33 0x1a000c58f0001 0x3ec00340ed81da))) (q (q (w 0x3ce079800681f7 0x1a077c0ef000d 0x3e400340f181e2 0x163e356800681f3) (w 0x1a2cdc6c3000d 0x1b24003459f8d9a 0x16d633f80068b4b 0x1a2dcc6c5000d)) (q (w 0xc08440078c7a 0x42635781088007 0xf2a1e6c2730799 0x9cc1e743cb84e6) (w 0xf361ed83cc879f 0xf3a1e5c3db0795 0x1cdc35f43cf87b6 0x173e13b83d28b87)))) (q (q (q (w 0xae21ebc3e307ad 0x9dc3ff42b98286 0x17be13b89128ba7 0x3ca1eac27707a9) (w 0x9ac2c740f384ee 0x42639b810884d7 0x166a2c7c2d70bfd 0x1d1c2cf459b8e76)) (q (w 0x16963a185a48b3f 0x16e22dac6890b69 0x191400345b98e7e 0x17e612d88ae800f) (w 0x17fe1b9836d0b31 0x1222304c28f05d9 0x5fc07e86198842 0x173230dc8eb11b6))) (q (q (w 0x1b9443245cd84b2 0xc07846218db6 0x18ce46f87d481e3 0x101e20384091071) (w 0xd7231bc62f08ed 0x188231ec4e310a2 0x117c475467f873e 0x12240bf88da88bf)) (q (w 0x239428746ad8906 0x1abe37486eb1296 0x1afe23b88f909f5 0x70c361c0031125) (w 0x98c1328231045a 0x11044ae46c58dca 0x25e2364c6e90dd6 0x110431b46cd8426))))) (q (q (q (q (w 0x68412182648c6f 0x1ffe21f84f88e6f 0x98a31ec09f0c79 0x8cc36148518426) (w 0x25c2432c6e5045e 0x173436b48af8342 0x244e21f84348b9b 0x10f4490c17908cd)) (q (w 0x98249ec4351277 0x86c31e494b8426 0x183e30784e28c7b 0x36a2f0c5990bc1) (w 0x25c06d494f80ae 0x113c226883892bb 0x99c0d0847892cb 0x7324bbc21309ba))) (q (q (w 0x25e6133826302f6 0x17c4305897709c9 0x98a4bbc60b09be 0x18bc23949818486) (w 0x5ec0a381cc9307 0x223c114826304ce 0x1b0e37286c2930b 0xbfc315498784a6)) (q (w 0x99c11886c29313 0x99412a898b84a6 0x10044c6c4790342 0x14942f6498f85fe) (w 0x11e409a84e08bdb 0x10041e54991881a 0x79c0f4849509c2 0x16642ea899101ea)))) (q (q (q (w 0x13e427e844f089a 0x218c2fb837906ee 0x143c4c488bb0f92 0xbfc251863112b6) (w 0x265622084f89327 0x1a024cbc1cb04c9 0x8b4361499981be 0xafc242499b8462)) (q (w 0x72c244499d890e 0x26861098980933f 0xd6c1af80890675 0x72c4c586c49347) (w 0x266432f80e10c7e 0x269626586e69317 0xd4c4d149a78dda 0x16c15682789353))) (q (q (w 0x1b6437189a30b6e 0x71c361405b8dda 0x22c19c49a384a6 0x10d24d5c4950926) (w 0x72c13349ad88ae 0xb9401f82cc935f 0x90c36242cd85d2 0x90c0e5826885cb)) (q (w 0x128c134c4fd0426 0x71443a49b19286 0x26c437886811316 0x208c1db83010c7e) (w 0x256c31a894510c6 0x7164c486eb0dde 0x9a43ee4875934e 0x26a2134c95b10c6)))))) (q (q (q (q (q (w 0x21d414a8269095a 0x1b7c37786d90dc6 0x16fc0e289890dd6 0x18fc17b82fd0c62) (w 0x18d441183b70602 0x262c12a86c4838b 0x1bc44cc865f0d02 0x26243758945038a)) (q (w 0x128c26686ec838b 0x2a4065426984d2 0x84c42d80350712 0x1bbc37286db0fba) (w 0x141a17ec9990cbe 0x1a044c5846104aa 0x9a437882fd0942 0x208c1db83010c7e))) (q (q (w 0x26243758635128a 0xeea0e2c1c50dde 0x13e2134c4fd101e 0x26aa17ec4a31226) (w 0x1ba41e4844706a6 0x22ec43184f905fa 0x1b9c369863112b6 0x1b8c37684a309a2)) (q (w 0xddc1b783790db2 0x1bbc0e2889f099a 0x1344369843485fb 0xf40ae435388aa) (w 0xb9c21584310896 0x158413c82f70592 0x12544d581d90b6e 0x224a13cc6d90dc6)))) (q (q (q (w 0xfbc14783690156 0x135436a827909b6 0x16bc26886e70792 0x18d42ee88bb0d66) (w 0xd4c374863112b6 0xdbc1bc836b0dda 0xdec32f889f06ee 0xbf437886ef038a)) (q (w 0x2ae0e2889f099a 0x1b9a13cc4d1113d 0x1bc413c82c9931e 0x1b6437184251326) (w 0x7141bd865f0d42 0x1bac28785f70dde 0x265217bc6ed0156 0x9e40e242fd8946))) (q (q (w 0x1ba417e86f10592 0xdec32f86ed05ee 0x256c43186ef038a 0x2ac375850f0bee) (w 0x2ae0e2889f099a 0x71615e82c3100d 0x13f213cc36b0789 0x128c340824d12be)) (q (w 0x1b5c37886ed0dde 0xbde16183c48593 0x13fc21f85618906 0x23d4126895b10c6) (w 0x19fc14186e50db6 0xbde17b86ac8b6f 0x2ac37085b70d01 0x1b9a2dbc6d70de2))))) (q (q (q (q (w 0x17541e784cb1282 0x13f422684ad0b32 0x10944ad886309fe 0x9342db86eb0d92) (w 0x1bbc36c86e30d02 0x123436b86df0de2 0x1b84164867f055a 0x10fc24542c98156)) (q (w 0x21d64468262901f 0x223614084130d59 0x19fe055867f0dc1 0xcf42eb83cb0925) (w 0x250c4b285250802 0x684109899108f2 0xf14132826305ea 0x18c43e488bb0946))) (q (q (w 0x93c227850f0bee 0x1a8436c86e30d02 0xb2433f8381055a 0xbf427c80ab0dc2) (w 0x256c43184fd0486 0x1bbc25185b70dd6 0xb2426686f10dda 0x16de0e288268593)) (q (w 0x2ac37083a10591 0x197c11a89ae8157 0x1a0407080df0c7e 0x10f416d89208593) (w 0x1f7c1de467f886a 0x250626386de9243 0xa8616682a110dd 0x197c01a823510e9)))) (q (q (q (w 0x38406f836b0c7e 0x176c1de4035876e 0x132436a42cd849a 0x1a043ed81d90bb7) (w 0x20bc37880ab0dae 0xb2437547db92b6 0x105c4cf498b85fe 0xbfc18086eb0c7e)) (q (w 0x208c05583bd05ea 0x262c01a498f8c6a 0x1a0431a8823131e 0x1b9436d87db10b6) (w 0xd637086ed0156 0xe3e1cb838f0519 0x1ef23edc23504cd 0x120a3dec34305aa))) (q (q (w 0x209c33f498b88ae 0x1314369839f0c42 0x5724c7c0ab006a 0xb2c21685230abe) (w 0x1104127824d04a2 0x209c37586c90d5e 0xa541f783f50266 0x1a0437886a10dc6)) (q (w 0x256c35986310bba 0x1b9c37686e90792 0xd41cf8621098a 0x263c05589410156) (w 0x124a099c0350742 0x1bc20aec6311176 0xe7c1c5455f8742 0x1b6c01a81330d5f))))))))) (q (q (q (q (q (q (q (q (w 0x12fa01ac0ab0dca 0x12e4361413383ee 0xa0c1438620897f 0x250647a88068d93) (w 0x141a4c5c8f51315 0x130c01a498f88c2 0xbd41e240358156 0x17c35180da8157)) (q (w 0xaaa351c0e30c7e 0x1ef44c9c2ed056e 0x1b9436d84c5098e 0x224a4cac0350dba) (w 0x5e40b0496d92da 0x26ae22e85069353 0x26c618480e10779 0x26ce01a896d0db9))) (q (q (w 0x10d421e845902c1 0xdc43ed865e936b 0x171423b83b70342 0x1b7c28787d70bee) (w 0x26de37582f5098e 0x26da4dcc93f08ed 0x1b942e98435087e 0x26f643284f09377)) (q (w 0xc4c23d828d068e 0x5e44b682d71376 0x1b7436d8435087a 0x265437285d3006a) (w 0x38431f49958dc2 0x1bc442d83150d02 0x1b9436d89b70882 0xbd41de80350dba)))) (q (q (q (w 0x1ba437587d70b8a 0x26cc17a83bd0592 0x1b844ca87d70b8a 0xc5614f82ec8593) (w 0xbd4184849d05dd 0x10d421f8801093b 0x1f3c1dd48018802 0x168418285508f9f)) (q (w 0x268a4cac3bd0536 0x268e13382630382 0x139418482130c7e 0x171430586f1076e) (w 0x10044aa87d70946 0x1baa4d9c6e70dd6 0x1b9c01a86dd1002 0x261e12a89869003))) (q (q (w 0x1bc24dbc2f512d9 0x1bc24ddc4a31012 0xd4c21a87ff8ffe 0xedc2e388631376) (w 0x1344400896d05ea 0x1b8437682c90dde 0xd436e86e507aa 0x7a410c896486a7)) (q (w 0x128c27e84f909c2 0xed61da898c9003 0x1bc41da89b70779 0x17c4305861d1002) (w 0x1b6437187d70b8a 0x1b5401a86dd0d42 0x197c1bb837909aa 0x1b9c375840106f6))))) (q (q (q (q (w 0xf544da480189a2 0x1bbc1a988010dca 0xd4e37086ed0592 0x261c121858d0de1) (w 0xbd432f89750d8a 0x26cc4a283b70d46 0x171426880350dba 0x2652351c7d70c3a)) (q (w 0xfc43788013076a 0x1bac2ef840105fa 0xd2c01a86d90dc6 0x18742f885c50792) (w 0xde431885dd0fae 0x1a8c1bd865f06ee 0xfc21dac4d10dce 0x1b5a2efc4090222))) (q (q (w 0x18c445d849503b2 0x1b5426886e70792 0x1bc31f480189aa 0xbb4179831b0092) (w 0x10b416782d302ce 0x14d4225802d0856 0x16842d185510a66 0xfc414780130536)) (q (w 0x200425384db07de 0xddc1bd83b50bbe 0x177435986a306f2 0x1f5c318895b0a6e) (w 0x1b9c1a986e90792 0xd2c26a84d10daa 0x1b7435086d90dc6 0xb2437786e1006a)))) (q (q (q (w 0x12741db40138dda 0xd436e87d70b8a 0xb24009889f0dd6 0x1ffc241402d8dc2) (w 0x137c17a83ff100e 0x1714305861d076e 0xc4c4b6406f8fae 0x1b7437286db10b6)) (q (w 0x1bc25186f102cf 0x1bb43778035005a 0x1b841648013113e 0x1be10989a2805b) (w 0x3d40b2899b1345 0x138c2cc840d094e 0x18fc03788bf09ca 0xc2418283070de2))) (q (q (w 0x26641db82fd0cbe 0x25142e2860b0c3a 0x1b6437186eb0fae 0x13f2169c6e90d42) (w 0xffc48842e585ca 0xb9431187c909be 0x128c37289990cbe 0xedc17a86ed0de2)) (q (w 0x1bb416987df0776 0x59e01a816685cb 0xb4a1a9c975130d 0xd4c362416782ce) (w 0xb40b382e485a7 0x4c44f86ef0dda 0x98a009c6e10592 0xa3c02d402d8456)))))) (q (q (q (q (q (w 0xedc17a830505da 0x18d425685c50b82 0x1b7437589550fae 0xf0202dc48d006a) (w 0xa041554167861a 0x7160e286108593 0x77a172c2b705d9 0x7dc13141df83da)) (q (w 0x2522186c4c107ee 0xc4c14e4353882a 0x11d445784e4876b 0x11043eb85f10c16) (w 0xf0402d86e88783 0x16e37386eb0802 0xd436e86db12fd 0x132c26684c3113e))) (q (q (w 0x112e07086808783 0xf04189859305dd 0x1bc402d80350dba 0x1b7c261889f0dde) (w 0x1b8400984cb099a 0x2574147835e80b7 0x182c2dd805f05e2 0xc2431f806f09ca)) (q (w 0x1b7c01a86dd05ea 0x1bac20084cd113e 0x130c37784cb0dce 0x130c266889f0c56) (w 0x133444f894480df 0xc6c16943138986 0x266432f844b0c7e 0x4c02d806f0626)))) (q (q (q (w 0x4e37080350dba 0x10c202dc0770071 0x182c26f406f82b6 0x4f609e812a85a7) (w 0x11e2189c3150519 0xc2436883c1927e 0xe7c17286208897 0x1b7400986c91076)) (q (w 0xf1436d86e5006a 0x1b7400986c91076 0x4e36d86e5006a 0x141a01ac98704c5) (w 0x13bc146898705b6 0x1b9436d82c30832 0x12e4278449d8686 0x11840e488650d86))) (q (q (w 0x12fa260c4830912 0x261c24385070386 0x11f44328260897f 0x10644c384bf08c2) (w 0xd1c14644bf8982 0x10644c382d50a0e 0x1b9436d82bf08f6 0x1b0c25c85068983)) (q (w 0x12144a481c3130e 0xf141c8884089df 0x154628089bc8a6b 0x8fa2c9c4b70a0d) (w 0x15f410345a18a5e 0xa3416d84828b47 0xa5404f88608c23 0xc0437386d50772))))) (q (q (q (q (w 0x267c31f84c50992 0x26641c386df06d6 0x146437783970cbe 0x216c24e851b0dd6) (w 0x146437786e50db6 0x1454378851b0dd6 0x4c37286db0f7a 0x1abc37743878dba)) (q (w 0x157c37286db0a22 0xe1e1c386e10026 0x1b6c28a86af0dc1 0xb9442d43978dca) (w 0xe5c37886e50db6 0xe2a1c3c3870026 0x1ef41c343978616 0x1b821c3c6e50db6))) (q (q (w 0x1bbc28c85110abe 0xe1e00983870773 0x1bbc37584bf0de1 0x127628c851b0a2a) (w 0x4c24e83c50dc1 0xe7447a449d870e 0x144c37086eb097f 0x1b9436d86f10a2a)) (q (w 0x15422afc49d0026 0x1bac26084ef08c2 0xe1c00986e10a36 0x157c1d0855f093a) (w 0x98a009c0130772 0x5fc283438783e6 0x12760f985068773 0x130618489b90da1)))) (q (q (q (w 0x13be36b82590bb5 0x38413445518026 0x176e28586be8abf 0x18ae36a80a701b5) (w 0x1b5c26982590da9 0x188c3e487d50dce 0x4c28584a309fa 0x1fc436a46a38486)) (q (w 0x1a8c37684cf0d7f 0x1bbc131836b0026 0xcd40fe81dc8d47 0x15bc1e58493092a) (w 0x259429285230bae 0x15be35186ea83fb 0x218c34085bd09f9 0x142c25184e30c1a))) (q (q (w 0x16f6009821306d6 0x197c02f80c301b5 0xc2406f86dd0c7e 0x208c23c83bb05fe) (w 0x139430986150bee 0x84c1b580130a16 0x184e20089a48187 0x16f437686810186)) (q (w 0x183a2dec2650342 0xeda307c50b0946 0x218c41184ff08de 0x1394061860d0c2a) (w 0x84c1b580130a16 0x11be02f80da8187 0x183c37686130185 0x4c2de82430d02))))))) (q (q (q (q (q (q (w 0x1bbc2b7821306d6 0x1b8437886eb0aa2 0x12bc25689648187 0x103420581fc8adf) (w 0x1f54128824f049a 0xbf427c84e309be 0x18b428584a309fa 0x1f242e388630b8a)) (q (w 0x18ac32f41fd8b92 0x87c10c805f049f 0xc244b286dd0c7e 0x11d427282ff060e) (w 0x1a8436c86e308f2 0x103427281350a16 0x87c27241358a16 0x11e22dec50b081a))) (q (q (w 0x184e28583070816 0x12b430981350add 0x13fc27786ef095e 0x17dc43187c909fa) (w 0x1b8c2e585c70b92 0x68428586a10db2 0x4c131824304ce 0x17c06f824e826b)) (q (w 0x18fc36b868104b2 0xedc17f83090dba 0x4c28581350776 0x51c03b8978826b) (w 0x2a4127c0cb01b6 0x1bbc44f837b0cbe 0x1bac13381350aa2 0x30e06186e10de2)))) (q (q (q (w 0x269a09ac5cd0025 0x139427184010946 0x4c28585c90f92 0x1b0c11286be89df) (w 0xedc184863f0382 0x51409a86ef09de 0x84c009850b04ca 0x1b0c0c080808aa3)) (q (w 0x197c36e823100be 0x37c17a82ff0c7e 0x13bc1dd83b701c2 0x7bc34085cd0dde) (w 0x4c285855104be 0x1afa277c6eb0426 0x1bbc1bd865f0452 0x30c00984ef026a))) (q (q (w 0x1982061c6e10de2 0x38434141358152 0x21741bd813489df 0x67209ac3b30e16) (w 0x93427f45518376 0x102c20689648b9b 0x185622684768c27 0x4f2315c1bd1139)) (q (w 0x66209ec01f032a 0xc40e46a3837a 0x1b1602c819c8d7f 0x1ba648f812f033d) (w 0x137a2f2c3430bc9 0x19c17847df8f92 0xf4c24f84d68fff 0x20062dd88d687a7))))) (q (q (q (q (w 0x99a35fc7010d7d 0x8b413148618462 0x1314268885c913f 0xdc4467870a917f) (w 0xb1c4a8491f86f6 0x2ca4aac085029e 0x4ba1b3c02506ce 0xf4449d496d8286)) (q (w 0x48c0cc43d190a6 0x1c1c181864090a7 0x8b411886be9277 0x17e443b88d092f3) (w 0x1aec1034877849a 0x2406480849292ff 0x263607e81b31135 0x158a4cac56d0319))) (q (q (w 0x58a2b1c52902b2 0x20b4374812f01fa 0x26660b487f48dd3 0x266e07780ed033d) (w 0x8fa4d1c2750bcd 0x2bc06d49a591da 0x21e643c823c934f 0x10d2476c8ed0475)) (q (w 0x1fd24d4c43d1352 0x190a087c117021e 0x10fc21c41178356 0x26d647884969367) (w 0x62a3f7c1ab0fdd 0x76410149b78ada 0x4ce28181329373 0x20e2281c8ed0321)))) (q (q (q (w 0x1eba476c4a5094e 0x2b440b49bb8612 0xa9e0ec82a6937b 0x1dea4dfc8df09f5) (w 0x91c11d49c1822a 0x22aa4e1c25903a2 0x7b40f048ab80ca 0x222e15b888a83c3)) (q (w 0x10602080430fe9 0x11e24e2c3c90929 0x270437e49c78606 0x272622c84369383) (w 0x195248cc9190aa5 0xc2cf49cb8376 0x6bc00149cd8f26 0x5d40b149cf836a))) (q (q (w 0xc41949d18332 0x96441949d38e36 0x275e03180da93ab 0x275440e49d9814a) (w 0x1fc24edc9d913ab 0x96c36a47f184ba 0x12c611487f10962 0xc07780ed0331)) (q (w 0x276c25849dd8212 0xb5c46d44b18452 0x3ea16bc4850912 0x1f3c27149df80c6) (w 0x1764033812c8f9f 0x117421c412d81b6 0x51409f819893c3 0x12f61a384bc93c7)))))) (q (q (q (q (q (w 0x27960cf815f1059 0x10da4f3c4611319 0x65a22ec15f08ba 0x1d724f4c145027e) (w 0x13024f5c3010612 0x27b6286850b0356 0x27be34080df0cbd 0x27c633180df0d09)) (q (w 0x245a4f9c8f50911 0x275248bc0e30612 0x96435f49f580c6 0x2bc4ea49f793a6) (w 0x13544fdc0db13f3 0x27fe22a848493fb 0x27f4500c0631039 0x96426a825b0daa))) (q (q (w 0x18c09f812e93fb 0xf3209fc19b0332 0x27ea501c5250bae 0x2bc4194a0593ea) (w 0x1bcc3f889f501b6 0x27a23f8c9fd09aa 0x17400349e982c6 0xc0430149fd80c6)) (q (w 0x8bc11980028c07 0x1afc12e8864940f 0x2826119822f0456 0x19522d3c5a70ebd) (w 0x1f3a505c6590946 0x1c0a3e7c50d0a16 0xb640234a0d8792 0x11e216cc07d0106)))) (q (q (q (w 0x16a42fd82e9055e 0xac03985370a76 0x1ce181850d0a16 0xc406583450189) (w 0xb6c2314031814a 0x118e26583d2868b 0xf0229bc23304cd 0x13043fc84ad0c26)) (q (w 0xf0606e83090abe 0x7cc1a2c3450a0d 0x283e17a82788a77 0xa3202cc059032d) (w 0x67218fc31f064a 0x2722508c01d0046 0xbfc1de4a1382be 0x3f40b189e2942b))) (q (q (w 0x285e200847493c7 0xa0c13d88f51119 0x10462088484911b 0xa3250cc4550a0d) (w 0x24041f74327864e 0x144c22089829203 0x286e16184229307 0x63a50ec1590859)) (q (w 0xdd431e4a1f8ad6 0xac01488388c7b 0x288603082ee9073 0x21fc3c285190f71) (w 0xf243f4850e90ff 0x288e25880c88fd3 0x289639283750cc5 0x135437783750dbd))))) (q (q (q (q (w 0x289e36a865f0992 0x28a606d80630d4d 0x18c32e4a2b86ea 0x9645138a2b01b6) (w 0x18c40b4a2b84b6 0x26f426a80db145b 0x281437d4a2f89aa 0xdd43304a05945e)) (q (w 0x2b43534a2f8e16 0x281451783751456 0x28c612c825b144e 0x28c451580ad0cb9) (w 0x9645138a05145e 0x94c33f4a0584b6 0x281c4e781bd04c6 0x8c4f2882d033a))) (q (q (w 0x131436980db1336 0x132437b87010986 0x289c50284c913ea 0x108a4f2c25904b6) (w 0x268c4cd4423857e 0x4140c1889a940b 0xdbc1ba866a940f 0x19e41b88782944f)) (q (w 0xdec3344a27944e 0x89c1334a2b8eca 0xa0c143832c9463 0x289c51587729467) (w 0x199c1b887509457 0x1df41b88672946b 0x19dc1b88780946f 0x6bc12a82609473)))) (q (q (q (w 0x28f60c189dc9477 0x5ec0fa81470d85 0x288c065826304ce 0x12c41b586d5014e) (w 0x4d44648038947f 0x7d40fb8a23019a 0x12c41b586fd0d7e 0xe41418094826b)) (q (w 0x29c51180cb03ea 0x6bc0dd89d9026a 0x28fc1318267036a 0x12c412c825b06d6) (w 0xb0401c413593ca 0x21d40da81bb1193 0x12c44ec83c504ce 0xa3416083c49447))) (q (q (w 0x1b543648925111e 0x4d451186db0dca 0x279412c825b06d6 0xa044a68826826b) (w 0x5240a1819c93cb 0x52620c82d68287 0x1be2511c23504c5 0x1afa51fc70705fe)) (q (w 0xf12520c1c1038e 0xc7c0e64a4391de 0xe042f24a4591ea 0x1bdc1d886fb148f) (w 0x2072524c0270e02 0x9dc1eb4a4b814a 0x174e1f185d287af 0xf522f7c3e30bdd)))))))) (q (q (q (q (q (q (q (w 0x5fc2c743d587c6 0x4ce1a381328b1f 0x26f2232c3e708c9 0x8a44bc40b18162) (w 0x22fe26988be92f3 0x14a24dec0a71495 0x14442c645298a26 0x293628988d08b1b)) (q (w 0x279a527c0a5129d 0x9c06149e7820a 0x285628d8a148187 0xc243bc51310ed) (w 0x3f40a4403181fe 0x187e28b861e8293 0x26224a1c5111285 0x145c4c849898a36))) (q (q (w 0x25961ef89649323 0x184a260c51b0981 0x14542af461387ba 0x15be1ef856e8abf) (w 0x43a30ac5130c29 0xf74203410f81ca 0x101e06e860287bb 0x3c2301c51712ed)) (q (w 0xebc50a40f18212 0xbf628b82fc92ef 0x263250ac7bd05dd 0xebc4c4498d820a) (w 0xb3628a82cc875f 0xba22b1c5130ac5 0xeb414a830100a2 0x294620086029313)))) (q (q (q (w 0x294e129858d0e19 0x96412d89f50da9 0x6f4528870694ab 0x1c2c4ea8023033a) (w 0x4d426584c30e06 0x36c12c825b0daa 0x90c5294a5194aa 0x141c251870c94a7)) (q (w 0x98c10981f309c6 0x96409a850b14a6 0x141c54a53887e 0x7dc4ea84f1073e) (w 0x294c385822f04c6 0x11e423b89f707fe 0x142c0d081af036a 0x187430585f10e02))) (q (q (w 0x96c36a8a510e12 0x8c05949d584b2 0x2946133819d0962 0x29440de89d50e0d) (w 0x96412d86d513f6 0x29424eaca5501b6 0x1a0a4fdc0db0fe2 0x13bc3204a5181be)) (q (w 0x198425882670376 0x275437e83bf14a2 0x4d4286850b0b8a 0x275612c825b0daa) (w 0x96412d89db0da9 0x1c142e9843494a7 0x1c341e084410e16 0x142c12182530d06))))) (q (q (q (q (w 0x79437f86a50dea 0x10fc0d781b513ee 0x68433080e30982 0x6ec320850d026a) (w 0x96c36a81bd0e0e 0x141c38643c184b2 0x102c20684e30ade 0x84c0f9822f0e16)) (q (w 0x1f2423c83c104c6 0x172c2e4843f0bee 0x198407187f90982 0x190438389f714a6) (w 0x6ec0de81af036a 0x4d4286850b0342 0x1a9437a825b0daa 0x96c36a89fb04b2))) (q (q (w 0x1b5437e89f504b2 0x3521e0c25904b6 0x98a260c0dd0a9a 0x1c34129849d893a) (w 0x17f423b843f089e 0x148c02082490982 0x1bfc35286f50a16 0x1c1c0dd86410342)) (q (w 0x6d44fb81e5037a 0x96412d86d5035e 0x1fe626287028983 0x11e42de84050e16) (w 0x4d428585fd0c2e 0x1b540de87070342 0x233a2dec25904b6 0x21bc2fd82b30522)))) (q (q (q (w 0x4e43858093138e 0x3044a380bd008a 0x16f429e854500ea 0x142c28e84c10052) (w 0x1bfc35286f5026a 0x25c0de87070342 0x13402789f501b6 0x1b540dd864101ba)) (q (w 0x2f2026c25904b6 0x4d401485bd0a8a 0x96c36a81bb0c82 0x2604067402984b2) (w 0x2f405f806b0426 0x13e06e85450a9a 0x15fc27e856f0441 0x94c386844f0a66))) (q (q (w 0x142c10982630486 0x1c1c37f86a50dea 0x6d44fb81e5037a 0x96412d86d5035e) (w 0x14fc2a480d08127 0xac0358093017e 0x1904027862901ba 0x96412d86d50376)) (q (w 0xccc2cc402b826a 0x1bec385835d0816 0x4d428687f1045e 0x6f438386ff0dea) (w 0x1b540d781b513ee 0x34a035c25904b6 0x3d403582630486 0x152403a80450086)))))) (q (q (q (q (q (w 0x2f42a0853f0a72 0x17f423b84790056 0x1340478029009e 0x1a9409a850b01ba) (w 0x6844ea85bb0dfe 0x6f438381bb0c82 0x6bc0da89f703ca 0x1b544fa80db012e)) (q (w 0x183a014c25904b6 0xf443868709049a 0x8c41687030742 0x2cc3858927052a) (w 0x84c3f8822f0df6 0x27dc0de813504c6 0x1a0c06d81af036a 0x96412d86d513ea))) (q (q (w 0x176c10f89648057 0x1c2425183310c1e 0x1c0c011882d07a2 0xd7414a80b3124e) (w 0x1a9437a81350696 0x1cc06d809703ca 0x6840dd864101ba 0x1c3412181bd0e0e)) (q (w 0xa4174802b04a6 0x16a428689f50d06 0x27542dd83c10cc2 0x1b540d781b513ee) (w 0xae12c870b04b6 0xac021c9f90df5 0x96c36a89f501b6 0xa543fc402b84b2)))) (q (q (q (w 0xa4174802b119e 0x27542d4850d0d06 0x179a014c2590cc2 0x4d4286835f051e) (w 0x25c12c825b0daa 0x206c06d804301b6 0x96412d80290df2 0x1b544ed89d50b76)) (q (w 0x27ea014c25904b6 0x96c36a802913ea 0xf241f8402984b2 0x6ec0de893a8057) (w 0x241c37c89fb0087 0xa412c825b0daa 0x12240a68a3c808b 0x99c13288c1090e))) (q (q (w 0x10c32083030e0e 0xbd4022881b00ba 0x96c36a87010052 0x2774361402984b2) (w 0x122424383e50306 0x99446082270087 0xbd4014825b04ce 0x1361298260808b)) (q (w 0x5e40b1404f844a 0x8944ee406b8332 0xa0446d4073844e 0x24e14a83f280eb) (w 0x1bc2059c5d7079d 0x2f621f8461059a 0x33e11382250d85 0x172424287c9116d))))) (q (q (q (q (w 0x27bc37783bf017a 0x84c258822b019e 0xa409a850d0a16 0x99c12d8681008a) (w 0xf941f38484808b 0x3461158266817b 0x12144ce81270842 0xa40ba81830332)) (q (w 0x99405e88c113ba 0x114110c0291462 0x249c1918620808b 0x1fc4113822b0086) (w 0x99c13288c10962 0x10e110802904b6 0x88402180450dc1 0x47c44d404384b6))) (q (q (w 0x133c0f04045824e 0x108200ec01d0422 0x142c134407580ea 0x34401441e18a1a) (w 0x1cc03185c281a3 0xd7c14a889480e7 0x1ca058c0970162 0x664133826502ea)) (q (w 0x1692039c029033a 0x20041af422180c6 0x143428582950802 0x1e9420087b884d3) (w 0x1a9c48b865c8567 0x36c4fe85a50b36 0xe6c1e242cd8a1a 0x249c13d827f065a)))) (q (q (q (w 0x36c02e883101da 0x82c3f8812d059a 0x49c13382130962 0x1cc014811f024a) (w 0x157a039c04301a2 0x4d4286824d0946 0x82e26786ec825b 0xa413282430b1a)) (q (w 0x1004272860d10c6 0x1cc37780430dd6 0x4d4285825b01a2 0x10c26986e68087) (w 0x10e12d80730052 0x99c1328255019d 0x1cc01480430de2 0x141a021c97104b6))) (q (q (w 0x134c014407384be 0x261c067826281a3 0x35a166c1c70382 0x26c05b809d0082) (w 0x37436e829506be 0x253415b865f05da 0x120c48884570c42 0xffc2048a45078a)) (q (w 0x15342dd87c909be 0x183c314861d0c46 0x1bbc36f84a309fa 0x133c26484d50dda) (w 0xd413186f10486 0x4d4286850b0d92 0x1b6437186a10dca 0x18fc36d80d10dce))))))) (q (q (q (q (q (q (w 0x1b0c34081e50396 0x10c0e180cf0392 0x1bba04dc25b0052 0x133c26486ed025a) (w 0x72c31f80350de2 0x70c06781c90d02 0x26c37080290086 0x1324377403584b6)) (q (w 0x172c2fb84790802 0xc2434080e10da2 0x1b8406182cd0c7e 0xa409a850d0a16) (w 0x34437380430342 0x26e12d80350dd6 0x27625186330b19 0x132437784cf0dda))) (q (q (w 0x98c12183a10de2 0x82a05bc6eb0dce 0x1a04378824d0c1e 0x84c11586ef0742) (w 0x4d401a809b016e 0xd612d80d10052 0x26e06d80ad1335 0x1a05bc0671346)) (q (w 0x2252067c0db015a 0x34605b80db015a 0x35e32583030ea5 0x33e067830301a1) (w 0x18c44a8303000d 0x6ec01480b7019e 0x36a05bc043006a 0x9342c640cf80ba)))) (q (q (q (w 0x82e129826281a3 0x11e425187df0be9 0x1f1446687810f0a 0x68412c81350a16) (w 0x133c26980b70086 0x1a5212cc0290992 0x100432787a1025a 0x4b601484cf09a6)) (q (w 0x20b204dc1930135 0x2592107c0db041e 0x1ed425484050806 0x13f436787490f46) (w 0x11e423b82b3025a 0x172c2e385f710c6 0x90c1298259076e 0x4d4286850b04c6))) (q (q (w 0x133c26980b70342 0x6ec0f280290992 0x1ed2096c0350086 0x10d212cc7a10802) (w 0x10043d542cd8bde 0x10fc29482cd0f3a 0x142c23c84770566 0x134c05b80430342)) (q (w 0x842199c0290992 0x18c03381950162 0x10c01481350a1a 0x249c23340b1806a) (w 0x36c10780a7059a 0x166a0cac4d50992 0x16ec0ca80630162 0x94c0f683330be2))))) (q (q (q (q (w 0x11a401a812d04c6 0x4b6081802909a6 0x6d408489cf1335 0x16ec3014195835e) (w 0x166c35380b10802 0x4d44e780f1032a 0xa426484d3016e 0xd40da81af025a)) (q (w 0xe843bc40b18086 0x1f542518869076e 0x17ec2fa88230f92 0x1e4c3cb840108f2) (w 0x143428580b10f12 0x10c0d0813504b6 0x132426784d3016e 0x166a058c12d0052))) (q (q (w 0x100445240f1939e 0x4d4285859b0d4e 0x134c05b80430342 0xa405882130992) (w 0x2c401a820d13ae 0xc35340b18052 0x15bc27f40b78f2e 0x128c3ba412d89fa)) (q (w 0x6f411041358ee2 0x2c40de85a4841b 0x67a107c043006a 0x83c00281250136) (w 0x10c01a8029041a 0xc043e840298162 0xbc201ac50d0a16 0x263a021c19d0572)))) (q (q (q (w 0xdec3e740b1897a 0x1e4c251879a824b 0x128c4e6420d8f2e 0x83400186a7103e) (w 0xf8c00180f2841b 0x1954181875e841f 0x1ecc25187ae8443 0x8cc0da826084b7)) (q (w 0xd2e51786fa8667 0x264c1e0c27505d9 0x100e20084e087a3 0x34c04780910081) (w 0x142c4d8408f81aa 0x23e429440d38a1a 0x14a2254ca4d01ab 0x40c29d44c1927e))) (q (q (w 0x143428589568a67 0xdec18487d28a77 0xb5a29ec50d0a16 0x257c2c6407580ea) (w 0x6d442942d78a22 0x99c0a388748a7f 0xdd404f88a88a83 0x76410245498436)) (q (w 0x15fe01486628abf 0x19a41d883d10ccd 0x199433786aa8b53 0xe7c18945bb804e) (w 0x199433785bb073a 0xf1401345bb804e 0xa742dd85a90b7b 0x1994337839d051a)))))) (q (q (w 0x19bc3558027073e 0x197214ec0270cca 0x19bc47b85a9815e 0xa3415a86690cca) (w 0x9c337839f073a 0xa7433383b10cca 0xe7c33488ef0b7a 0x9c14e86670762)) (q (w 0x10a14ec6650cde 0xc32e404380ce 0xc2dc45bb8cde 0xc07745c78f16) (w 0xbb7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(1,1026919682631073927),(3,9664774160),(9,95663820357678),(10,130868802688602808906743815),(13,109413823348873),(14,6973698022810101866631),(19,1835103),(20,516155),(21,13208386729564038815782),(22,16711647415),(24,101166412406919),(26,2454429082889389475370765016834065),(27,7822338328240803946633),(32,16616688715103144019930474951534026758),(33,9150634513636217192623),(34,614091105974070521880817033383),(38,139100570427568),(39,139100503318704),(44,6494042137350181625991),(45,7379494858986439647366),(53,1067481766359851174),(55,13355924648406880313355),(57,1139544861982531761),(58,5111781311226231937892171847663784),(71,386577385510921004679042064118685341196294),(73,13208337187767973437478),(77,873798944903520427),(78,37783396492999085888569404),(85,15101263953),(88,76473708765689468830515373),(89,224308023345251),(91,1116991675178483832),(94,16175112368),(97,1135039062526509102),(103,11745280145),(104,14020088512500852023325),(105,12987016787979959246865),(106,14056981996249687916592),(107,8265069165717538734161),(108,13893132439),(118,13020487814),(119,13020520582),(120,8486529193589360418918),(121,1859718),(122,14905419600110310195234),(123,13020504198),(124,13020536966),(125,13020602502),(132,107214464712872),(135,2089335797133173826439968242941962),(139,648580472641036335),(141,10847144907794660253702),(142,10847144912192706764806),(146,36574286124851435380408345),(149,819750800968704134),(150,63140926257734355373421967988236812322),(151,1035927981128999046),(153,16443654333),(154,9298249001915302977622),(157,130870057148278909912268808),(158,100067437764751),(159,8486335539904828006570),(160,109962371203209),(161,128104850071694),(164,9298280541963685331113),(174,38689906390261073732845630),(176,11678351531),(177,15704883371),(179,8892357580805304344770),(202,1026919682966675598),(212,13577348635934796931113),(226,76473450479740094625972418),(238,11289668611578937106450),(239,12685066419),(240,37783211944479808920453152),(241,16241836211),(245,12416630963),(254,480499473734255572127530975720889215369245),(256,15975159621249294188566),(261,16980050101),(262,76171477310752275358351477),(263,124806650757288),(272,8929151952371149840465),(295,72543518999077242902093974),(300,9150675058121249792105),(301,9298249016208954138736),(308,2454451367623817491130021256298518),(309,1097795),(316,15101198425),(333,12027664488512367419398),(334,10201325592),(336,454634856505791655805331191643960242651202),(338,11585073226335633498167),(339,309521584070567438007828676663),(340,963883583378350214),(341,8486466158589753491650),(345,9298276032309361516649),(348,136355079839911),(349,1121528813870252208),(356,8486466158589753532610),(358,15839617207),(361,15200693644017212915800),(363,4612231017210527072316),(364,792728102149144712),(369,2332742054721694262400277683683342),(370,119310971953353),(379,76171219020331187833503945),(382,14020088512500852465771),(390,138555110105300),(391,8412670175645416308881),(393,69823878752919930499858626),(394,127007553347785),(399,8412728724089973784721),(403,72846193301957052991029393),(407,72543814259588907627249807),(409,136901815558313),(412,1522263958689046546),(413,1522279351851835410),(418,9335151511563211866284),(420,1474709),(421,9150548930945954291766),(425,132506990731433),(427,1008915177712386126),(435,109413622022295),(451,16443211957),(453,9187505493132019597506),(455,9187505488733100589209),(459,75264044999737504878420162),(471,508960090113040446),(474,132505581248713),(476,1139544858761240749),(480,13960339651),(485,194620672491619),(486,194621209362531),(487,194621209395299),(488,1035947225669828815),(489,614092012594657280800752844978),(490,1859799),(491,16242262243),(494,2454431560583041301546289728946210),(496,13724936103172250435636),(502,2535581007247903430780451618676765),(507,1135043461982617785),(513,113643749955257346237980728),(515,299616551934855015680385949713),(519,13282196226605859799080),(520,1121528814205984944),(526,1117024664621465768),(527,1080992019110232232),(528,1117020816129196200),(529,1117024664621293736),(549,2596428235151942711924780267995153),(552,13429788191944845393964),(553,13429788193594314162220),(557,139103993348301),(558,1139539913509036205),(559,626472622171585122908373622984),(561,614092012926716688526034256050),(562,138554371817644),(563,1135039063399170220),(567,13892763793),(590,139104060145845),(596,4612194984014522056752),(600,12416393279),(605,1135043461982863572),(606,136355885498548),(607,1085492869623062722),(608,13023964328121953026096),(631,819708462119526417),(641,153522700935622380045549748238),(647,233105055793214),(654,14351864145614343323654),(655,2941243),(656,14942159955973048975366),(657,14315123789751604543522),(658,15089887040847405711394),(659,125359426699458),(660,13577366650333239574576),(661,113643749955257344492765209),(662,12654745688531666354198),(663,3547451),(664,32644945174231755872755754),(665,9335133493863080468661),(666,9335174022963675136194),(667,16711549097),(668,3481873),(669,12987052816776978235417),(670,2454458798286699685742532838498321),(671,127005338452137),(672,118759605215385),(673,3514649),(674,3547417),(676,316949223900415307494430392345),(677,3514653),(678,3547421),(679,14794739135668052885538),(680,96218408689806),(681,237503102304318),(682,3187043),(683,8264952085322104832046),(684,3186983),(686,3187015),(687,93695994050526330485137430),(688,1085497267669565641),(689,2535581007247054731934273276076046),(692,166584602312766),(693,2744623),(694,3547439),(695,2535600817311215543840439949131810),(697,3088695),(699,153521491862228812826698629134),(702,3547447),(703,10201063448),(705,1941677),(706,138554573168849),(710,1711436585998639164),(711,130307833077937),(712,3219795),(713,1139544312226742453),(714,14647165200672710262850),(715,3318099),(716,14942313105852063088706),(717,15436136550),(718,15052993570294320398402),(719,16241442930),(720,1950092727538901034),(721,15975159621799385546774),(722,16107225200),(723,9298248997517256466510),(724,118207701770264),(726,3481935),(727,3514703),(729,10066968622),(730,1097756),(731,1139543212648308937),(732,15704572010),(733,810742502202212376),(734,14497218655),(735,3449175),(736,3514711),(737,1876102),(739,1053941280395296874),(742,14020102025498287628317),(743,15705358563),(745,2040035),(748,13892763783),(749,8412589094906856038568),(750,3449191),(751,13208413748962376736809),(752,13318999627365622546498),(753,3383659),(754,1026944424662859970),(755,13893157039),(758,13466573562360965169186),(759,1859767),(763,3481969),(764,11585118287070851620893),(767,122408203798455938494070850),(768,3039535),(769,15200662114420969373776),(772,13960339527),(775,37783396492985339308638264),(776,72846340947968886241296578),(777,2535600816102142132265419658395682),(778,13577366650331427610672),(780,74962293182692813763379368),(781,5111781311226121239412233716990152),(783,36574286196931022201487422),(784,1013422079767593006),(787,1067478470241091778),(789,132505715417263),(790,3383667),(791,202868486029374),(792,230906032537662),(793,14056963983500848717912),(794,235304079048766),(795,316950433158366405036788400176),(798,316949224343168704206558650393),(814,10201645080),(831,138554573152482),(849,132502896591014),(851,16644096120),(853,1026944424126046402),(854,9298244509318241714380),(855,1121521666642092226),(857,3416427),(859,113643749955255696299327544),(861,2974007),(863,819754099772031030),(865,810743601982406702),(866,792729752825897095),(870,11811659833),(873,16242229475),(884,8634112154477668712582),(923,499761),(989,8264925050529462878257),(990,125358889902274),(991,3383655),(992,16174776493),(993,2941231),(994,9150621011627119288416),(995,9150666047626010296409),(996,3449209),(997,3088753),(998,13909421554458692288560),(999,36574286124865179745714208),(1001,2596448045819348736853068325781536),(1002,13872496542763753201752),(1003,227057741840446),(1004,15839617219),(1005,16711549081),(1006,38690090862203211029659704),(1008,38689205319405182097276960),(1009,3383611),(1010,8053997654),(1011,3481959),(1012,316947410622438425180156444710),(1013,13208413754460270772294),(1014,15200693644017212915768),(1015,2454451367624186462040841685164049),(1016,1761343),(1017,91277699689437103546294314),(1018,2028404384168011861222355525255174),(1019,10268819591),(1021,91277847263391892245962766),(1022,14020088512500382261301),(1023,114363102445743),(1025,309521583996834513706558095408),(1026,139104596893867),(1027,1139543212648366288),(1028,139104396075234),(1029,132506990739631),(1030,123709018415257),(1031,1085495067505197165),(1032,132506252411087),(1033,14429659278),(1034,963866537121988686),(1035,14362394710),(1036,1013428123927216264),(1038,12214911030),(1039,16912531580),(1040,309520072913306434918288908317),(1041,3514721),(1042,16174743721),(1043,132506252411081),(1044,1026944424595808450),(1045,3449143),(1046,128654605861006),(1047,3416379),(1048,15033483360),(1049,1097786),(1050,138551150149809),(1051,16912941236),(1052,16617053857904990317674203731435069449),(1053,8412728724089973891266),(1054,9335079445721628926146),(1055,127008023118031),(1056,1139536065151434946),(1057,1035935120370294823),(1058,3481903),(1059,13892788359),(1060,91277699838055891182370830),(1061,13208332681418425950255),(1062,11437814525719537303574),(1063,117656737538127),(1064,1540153),(1065,1040428282691272873),(1066,38689094494803559316766734),(1067,100615582810248),(1068,16979976365),(1069,139103523373250),(1070,9150593984536427307062),(1071,316941969755201819257287737366),(1072,11812544665),(1073,3416445),(1074,1121498023719174190),(1075,1139543212648317098),(1077,113811266068650),(1078,963869287847886934),(1080,16980418748),(1081,1135006073687965820),(1082,118759605084296),(1083,4612194984013112664093),(1084,18740564079058765385973798),(1085,2213875031463086571542),(1086,9298172437973059895374),(1087,138555109933185),(1088,136355549806721),(1089,1117015865105063990),(1090,16980517037),(1091,1135039057694302232),(1092,1548437),(1093,1035947225669755014),(1094,76171219020334487710736585),(1095,12282175624),(1096,13208413754460270542886),(1097,11678040110),(1098,13825523790),(1099,8634085096041432768608),(1100,1117019166458519654),(1101,74962293209726508034556072),(1102,132505715417264),(1103,12617949337),(1104,1507377),(1105,1103485275215413400),(1107,2535600816102068336287974356025400),(1109,127007553347719),(1110,11585037197538614534191),(1111,466993),(1112,2973999),(1113,1116994424628682904),(1114,113809588076679),(1116,1414224295399751739),(1117,3449203),(1118,8006823787225169404044),(1119,127008626122806),(1120,1482928),(1121,76171219020309195453202601),(1122,118761685803158),(1123,113643491664804369251631160),(1124,941344690761965702),(1125,11437733460926311882774),(1126,123153356161078),(1128,14020102025498623565884),(1129,4722789855323505516594),(1130,138551150190764),(1131,15200693644016407478328),(1132,1044962122311188519),(1134,7651246166),(1135,3121529),(1136,8053899350),(1137,7651115062),(1138,3481963),(1139,1008865146845913131),(1140,1053965464549842987),(1141,74962293209726508034818248),(1142,20106946762926914808466907235166257186),(1144,3416435),(1145,123157047533664),(1146,8892357587952331268290),(1149,13651108582383788974135),(1150,8486322025257252348046),(1151,91277847263391892178780174),(1152,35063091988392191936053318),(1153,138554639843497),(1154,977373487780929670),(1156,1116988373153439787),(1157,11208343687),(1158,13651153631026661179442),(1159,16616688732438838669006218255830958086),(1160,9298244509318241878224),(1161,15772434541),(1162,977398780709625990),(1164,38689094494810157191938090),(1165,1085497268072218825),(1166,103915594293390),(1167,819708464468508697),(1168,4722803383715915874336),(1169,264948790594866604011866636302),(1170,15101264077),(1171,1117016417008984216),(1172,125908444364895),(1173,117661569695839),(1174,1507501),(1175,117661570195551),(1176,8412728725189284135007),(1177,1053959974374162527),(1178,963883579619401744),(1179,963883581632667694),(1180,1080981572138434655),(1182,1135039063265132748),(1184,626470506330048875623198916802),(1185,37783396492988639521259576),(1186,4722803383716452745248),(1187,693282995252667918627511648273),(1188,132506990739625),(1189,12617908281),(1190,8412728726838417309849),(1191,10067517575),(1192,62871522110316104501043340),(1193,114363102445713),(1194,8597119583838369095820),(1196,12349415569),(1197,228707009282110),(1198,1163287),(1199,209465555796030),(1200,4722929496601989464126),(1201,15200693646216236204092),(1202,2535581007851665260734022372622370),(1203,4722789855323438333994),(1204,38689094494807957900247062),(1205,316949223531480426020239458329),(1206,1049465169229701254),(1207,7674764365755724210318),(1208,1441849),(1209,15637807273),(1210,16174940329),(1211,1585329197751590944),(1212,101716369547318),(1213,15101239504),(1214,132506990280809),(1215,13392615451480048320534),(1217,37783101309060161110409278),(1218,1080964527561056400),(1220,100949106403997718168330257),(1221,596758131887771846590951170242),(1222,9150670557827942441133),(1224,113652604392412726822567977),(1226,15975159617400802197518),(1227,16174776465),(1228,16616688737389691836617105506075492358),(1229,106664373108870),(1230,132506990485680),(1231,132506722107537),(1232,499769),(1233,13893132463),(1234,1364624775980736554),(1235,14429569159),(1236,15772434606),(1237,1139544861915447469),(1238,132506923581645),(1239,16174743697),(1241,15771975789),(1242,1878064824006098994),(1243,15975159617400802197542),(1244,93695994050526330485137446),(1245,8929305058264664907793),(1246,10268893238),(1247,13909421561056567590972),(1248,8486511180284925698087),(1249,11585118260682304167978),(1250,13651113095330943262770),(1251,111225898279992691517685777),(1252,1085496717980573866),(1253,1089968428347703312),(1254,1089970077414260850),(1256,1053946228466114726),(1257,98967590600762),(1259,11745280135),(1260,11745304711),(1262,8412526042313250930856),(1263,106664776032399),(1264,139103992914090),(1265,128655277023401),(1266,8892357587951592947865),(1267,9335169526511208620205),(1268,8633909488645945237646),(1269,1080977166776803345),(1270,279807093454690238819551412241),(1272,83569393745953),(1273,72846340947976033335263408),(1274,100067303350335),(1275,819754099772031039),(1279,1139543212648366256),(1280,100067303350326),(1281,282281160255261575416230772770),(1282,113811198689414),(1283,74962293182682366792278184),(1284,1121498023719174207),(1285,9298248963432396005392),(1286,8486321992267675230262),(1287,15100223569),(1288,96768768532615),(1289,1085496717980590253),(1290,1026940025945211022),(1291,111225898316026438285582384),(1292,1139544862318485692),(1293,1117024664621359272),(1294,13355929156955920621615),(1295,12359597778953730048014),(1296,114363102257297),(1297,16711647385),(1298,1116976276444995642),(1299,1117015863091470423),(1300,136351187124344),(1301,1117015867252736089),(1302,117659489394774),(1304,12282364073),(1305,1080981022584717456),(1306,7896134288640320413774),(1307,8634085116382599127127),(1308,8929233021562488823895),(1309,139100570378413),(1311,8855364996965891448886),(1312,819754100107386934),(1313,8412728725739174199490),(1314,4624946526731039330177480918401192),(1315,1026944424662982850),(1316,977381181073514550),(1317,100065827020854),(1318,1711436585461702716),(1319,10268844167),(1320,819708462119526425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261153,get4 s2261153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d63ab80031129 0x17ee3ac81150df1 0x17f600980290dad 0x180624a86010315) (w 0xfd410483590931 0x1f9c41588bb0c47 0x45411d85890b0e 0xf2435186c302b2)) (q (w 0x3bc2cd88670b8e 0x424107824301da 0x9544e981d90052 0x211c1cc463f84a6) (w 0x120c0e583c30656 0xf941f380bd09e2 0xa141f482890516 0x95412984c70006))) (q (q (w 0x18fc4e6432b84c6 0x131c43684c50986 0x95412984c90d7e 0x1bca195c32b04c6) (w 0x14da1ccc02904ba 0xcae195863f8392 0x274c50e811512fd 0x1a8c1e488651412)) (q (w 0x3b42cd80ef013e 0x16ec08489cd10da 0x118400185c70d7e 0x84c1f3843f08aa) (w 0x8cc11a822b045e 0x131426384c30656 0x197c03984848cbf 0x1ce19584eb09ce)))) (q (q (q (w 0x45450e86bb0405 0xcae0ec825d0792 0x103c168833f0bc1 0x126424a82af026e) (w 0x62c1f883f50862 0x21141e481590656 0x23c42bc88e50fce 0x4540ec82030aea)) (q (w 0x2f44ee440f84ba 0x1786028875e89cf 0x251232fc5191241 0x1e0433b851906f6) (w 0xc4184681804e 0x16d407080068d43 0x38406f86388d4b 0x1b0e01489b88d77))) (q (q (w 0x7c364c1630335 0x1a863bc86a08d9f 0x1b463c480030b35 0xb9e0c6856b05cd) (w 0x1e8a36ac9b70aa5 0x143a36dc70b022a 0x266236ec0290a26 0xf60c7818b007a)) (q (w 0x822371c02911a5 0x59c40346e783ae 0x1e401c44bb8976 0x4543ce40798582) (w 0x63c3fd87050dd7 0x1bc62208a1c8ddf 0x1c4a3e8c1bb04c9 0x70413247df8052))))) (q (q (q (q (w 0x200614a82e88ff3 0x201e28983030c6d 0x47240dc097019d 0x360c5818d001a) (w 0x11d4182816b08a1 0x2574103411d88f2 0x86410b8524860b 0x11d426e84fa88a3)) (q (w 0x148c2ac800c89bb 0x15660a88438801b 0x10b2432c05d0339 0x11442ce486791ca) (w 0x110443386dc90d3 0x16862d0855290cf 0xf12437c4570871 0x22e447e48a58632))) (q (q (w 0x214a454c02901b6 0xc2c164485382c6 0xdf4088856e8593 0x231c270820708ea) (w 0x142430685750be6 0x247446a437d8802 0x22a22f9c26504ce 0x17dc41789c7102a)) (q (w 0x144c01486dd12b6 0x22de4ec8816902b 0x277a1bec82f06f9 0x25c1be48b98e5e) (w 0x205445c80db1152 0x1cb43f2821b0802 0x12340d086fb0d6a 0x6bc43684cb0ed6)))) (q (q (q (w 0x1dbc0dd8649036a 0x22dc3348029037a 0x934346437d8e2a 0xdf638a837d102b) (w 0x22a63a88847102d 0x9c3b283091241 0x276442748cf8a26 0x1a3412686e31152)) (q (w 0x21b2427c5130e2a 0x22a60da81af1172 0xffc0fb838b09e1 0x86c4e382630ee6) (w 0xbcc2af87510426 0x161c2fb882b073e 0x25c1b3823d0b12 0x1a3412688a901b6))) (q (q (w 0x1da44278669119e 0x19240d080290e5e 0x6d40d7886d0376 0x7640de876f0a26) (w 0x1c5437d837d0ee2 0x13cc51685f286fb 0x1a321bec37d0be7 0x1924397c66901ba)) (q (w 0x17cc1be81bb116e 0x17ce20a89fe86fb 0x32406280191209 0x216a00cc1ef03ea) (w 0x7c4b6484f933a 0xf8619f83e09153 0x27ca45bc0490335 0x28ac3ee4417882e)))))) (q (q (q (q (q (w 0xa415248b9804e 0x234e03382ee854b 0xc2434680e10cbd 0x192401480270eca) (w 0x1dcc0de876f0376 0xdf43ba87150742 0x5344ff89e291b7 0x100a477c267029b)) (q (w 0xebc3a848f78a2e 0x1dac091819d00ce 0xffc4a4876f0802 0xeec2e487c909ca) (w 0x19a4515821b01be 0x1414436868d10c2 0x9c014825304aa 0x9943b987650a32))) (q (q (w 0xdf43ba86fb0e2a 0xdf43ba83a111b6 0x95429b886c8b93 0x954436475184a6) (w 0x1d440da886c91b7 0x98a3a8c25304aa 0x6bc43688f9845e 0x17243a882650666)) (q (w 0x1b8a1bec37d0eea 0x227431345c983ae 0xf3450e4627890e 0x1d464aa848a879b) (w 0x227610c810d0405 0x23f63f1861d0b19 0xfc2482c1a70c91 0x4344874907879e)))) (q (q (q (w 0x245e0a981570226 0x2402b8905121d 0x1d9c39680db102e 0x81c04b89058d6a) (w 0x63c0d082670426 0x86c05286689277 0x36c04b8207102e 0xa40ac8918927f)) (q (w 0x3c1e783f49233 0x864228890f0bae 0x12406d8097040e 0x132c3b5893b0052) (w 0x5640ab8153122e 0x15b42be85dd047e 0x154c31886e3105e 0x1ad43b3872d12b6))) (q (q (w 0x1dcc288848d0052 0x1bec1be86df0eea 0x12449f493b8e2a 0x2114415884912ab) (w 0xa411f85890b0e 0xa443c4957822a 0x235405288b290f3 0x84c43c8905102e)) (q (w 0x1c540d0826504ce 0x1b7c37d876b022a 0x2cc2ef487986fa 0x2ce0eb890f0002) (w 0x15e443d80090fce 0x36c49f8097102e 0xa435a87670e5a 0x2cc00488168bbf))))) (q (q (q (q (w 0x159c41785dd047a 0x177c024818f0aca 0x255c0ab815310f2 0x1094265876b022a) (w 0xa435a87670e5a 0xdf436f8773091a 0x177e49d87150df6 0x36c13380971099)) (q (w 0x21360c580490342 0x642424c1151092 0x212446e484d909a 0x16242c388451056) (w 0x177c3b68159047e 0x1c5437d80291276 0x20541be86df091a 0x209a2efc7150eea))) (q (q (w 0x20bc11f48498716 0x564014884d0aea 0x21e61c583c4909b 0xa922efc4c30bbd) (w 0xa92482c565105e 0x1dd437d877111fa 0x24ee3ba88150ee6 0x241442689a90ed9)) (q (w 0x1dc41f581150da6 0x1c5436f85df0df6 0x24ec26c88e106fa 0x1dd440a87150bbe) (w 0x27fc3b745df8e2a 0x12541f08498902b 0x1294044833887c3 0x256c47884950932)))) (q (q (q (w 0x8fa19cc5970052 0x100440a423f8052 0x63c1f981a107fe 0x27fa008c00b0022) (w 0x3c3b7818f0342 0xfc41fa83ff0802 0x81c22885d7079e 0x55c0a980b30022)) (q (w 0x1d9c396876d047e 0x2ce08a80290d6a 0x1fd2252c0291159 0x55c0a982170022) (w 0x8ec44e82030412 0xa435a87670e5a 0x7640594011822a 0x1774252876d0022))) (q (q (w 0x1724417856d0afa 0xa44ad85530c62 0x2ce12988da8023 0x4410bc4cb0ed5) (w 0x129c24a40118a32 0x165e2ea80f50796 0x442e4c2a50ee1 0x1c54014895b105e)) (q (w 0x177c1be86df0df6 0x1d943b98519004e 0x1dbc0e489fe8023 0x164a3fac3ff0802) (w 0x1dbc059886d08aa 0x27fa3fac4010fea 0x10043fa876f0386 0xa44aa47f587fe))))))) (q (q (q (q (q (q (w 0x20bc26185c8902b 0x146c37d802912b6 0x9c3b280730ede 0x4600887150bbe) (w 0x62a2e4c1d90dc5 0x5b6014816d02a6 0xa411c88150321 0x241a11cc1150ee6)) (q (w 0x1fd624684250fea 0x1fd43b6815912cd 0x8e410184510bae 0x15b42be85dd02da) (w 0x1dcc28c85530c62 0x9c01486b50ece 0x1c5426181150eca 0x1b7c37d80110bbe))) (q (q (w 0xa44b3423986fa 0x15f442886c28feb 0xa43b985190aa6 0x157414d48158486) (w 0x47417f83070bd2 0x47628d83f308f2 0xf42c080990445 0x2c08e84050a9e)) (q (w 0x2e0f48115031e 0x2c01ec1a104c1 0x82410987f502b2 0x17742f8816d0d86) (w 0x18c43eb856d0afa 0x1cc3b7851b0aa6 0x1dc40ec881509b2 0x1d9c39681150472)))) (q (q (q (w 0x1bec38a80290d6a 0x177c279837d0dbe 0x441218765004e 0x2c40a88dc8017) (w 0x1bec01387650022 0x14644b340998e2a 0x4763b881d90052 0x125c2eb84a70a49)) (q (w 0x165c19c80890796 0x226014895b11e2 0x1484044885112d1 0x5640ab81530b2e) (w 0x85c3b881d9023a 0x23c404c8113021a 0x1cb43b9851912b6 0x1c5401486b50ece))) (q (q (w 0x9c1be86df0df6 0x2c00882430eca 0x2e005876b098a 0x1dba008c3430c4d) (w 0xe8400540898386 0x564006400b8bbe 0x2661908326801b 0x219a08ec1590475)) (q (w 0x7bc28341538792 0x5360dc814c82db 0x5b2022c0450331 0x17b4229416d83e6) (w 0x1fec02480da842f 0x1f5a111c56d0052 0x106c14642398052 0xc8635783c48537))))) (q (q (q (q (w 0xc9e29a83251081 0xce60ac89a50ff5 0x8421bec3251019 0x660f680ff0032) (w 0x89c43680b30ff1 0x2ca108c00b044a 0x8441318267038e 0xdbc18087608423)) (q (w 0x212a202c3bb077a 0x5ec2084497852a 0xdbc32b44118306 0xe2202c4050776) (w 0xbfc32942c7858e 0x1ec22aec9eb0c8e 0xef41dd830906de 0x34e0fe80d28b03))) (q (q (w 0x176a0fec5130efd 0x45442a45db8212 0x45414a87e88bbf 0x22e04581dc8bdb) (w 0x77608a8a1f1001 0x1eaa313c003000d 0x184c23c46b59212 0x24e08a80928dbf)) (q (w 0x1d723f4c29507e9 0x16d240ac75b0882 0xc2d2484d8006 0x219e13b89a890ab) (w 0x176a44ec1830909 0x45401548ad82e6 0x2c612a80b091b7 0x1eb43d380730f55)))) (q (q (q (w 0x24161b787dc91c3 0x1eaa483c9890c85 0x24263ce87a70806 0x1c7439084030e49) (w 0x954129820e9277 0x40c1298344927f 0x146c28a87b292ab 0x1c840ac87a692af)) (q (w 0x259e0d5865892bb 0x73244fc253113d 0x140a4b6c0ff0206 0x45c390450382b2) (w 0x1d740d58646822f 0x26061cc85fc92ff 0x9824c3c3e70869 0x11541a9498f8386))) (q (q (w 0x21563c788549327 0x1d824ccc2950f3d 0x1c924d8c66706f6 0x193431349b786f6) (w 0x196c071863a8c4f 0x37c42646bb8d76 0x9543fc49b98b76 0x26de4db8662939f)) (q (w 0x1f1a4eac1c70a6d 0xeec1de89b105fe 0x89c41247c78766 0x199c06f868a904b) (w 0x19d406f869893b7 0x16ec06f869293bf 0x4d427e49b99372 0x2c209ac7750ee6)))))) (q (q (q (q (q (w 0x1b4c40440b18206 0xbfc3f049eb89a6 0x1d7c180865493df 0x1ecc4a187ae93f3) (w 0x1c9c0ac87ac93f7 0x1ad40a987b093fb 0x1ee43da87a30f56 0x27ec3d841538e4a)) (q (w 0x263e12a898e93f7 0x27fe084800301d9 0xd1246bc7d711ad 0x9544d543b98772) (w 0x282620088d69357 0x7324d5c4bd1355 0x1b7c23b4a1f82fe 0x6ac31789c68dbf))) (q (q (w 0xc240d584788c5f 0x96c4e24a2d8802 0x2582517c7af0f4e 0x3bc21e4a3d8882) (w 0x2136349884c94a7 0x19243b788cf0ee9 0x233e1d9894506de 0x1b4c52ac1851351)) (q (w 0x251252bc4cf09a6 0x296635d83b31456 0x125424985710115 0x874128862d0a9e) (w 0x1f3c0f085c5043e 0x1c941e484a30a76 0x1c7c38e86850e46 0x198c35487190e4e)))) (q (q (q (w 0x28ac35d8a590052 0x134c52b84d50992 0x22e1d981fb099e 0x1c520f0ca370ed9) (w 0x1a3210ec66306e2 0x10f210fc65b06e2 0x2b44a7449382c2 0x1a9c01482d68a77)) (q (w 0x153e2cf8833103e 0x153a2b8c2630486 0x20cc40f85b5049a 0x277c1d789da8a9f) (w 0x15c23e7c9450c5b 0x14ec2b8c4cf0992 0x6441a408b8116 0x20d6053826304ce))) (q (q (w 0x22c41a8a4f0ae1 0x15c601489448117 0x9924efc0291065 0xea44ec1c3113a) (w 0xee03e80810582 0x100403ec02911ad 0x1a9c41985a50103 0x128c0924a378b36)) (q (w 0x198c39387230e4a 0x1aec4a281258052 0x84c1d984d51456 0x133c045822b0452) (w 0xa44f8812494b3 0x153e29d854e824b 0x22c11584cf14b2 0x195c02887608117))))) (q (q (q (q (w 0x17862f086548457 0x16a203cc01700f1 0xa411e45a98152 0x9060148240847b) (w 0x223211dc0290475 0xa43fd488d850a 0x3c63c480f08ff7 0x14ca400c3b11001)) (q (w 0x1cc058453383de 0x26ae08189aa8163 0x724c5c2891315 0x9ec4f2401d803e) (w 0x1506118854093cb 0xb224f8c517142d 0xa419c42c984fa 0x285e28b8a2c8673))) (q (q (w 0x158a44dc0bd1135 0x38c01a45638052 0x14f6071853c806b 0x105a00cc1ef0031) (w 0x3a448b44178506 0x177e12e85de922f 0x1f4a10bc3df042d 0xfa425d43df8a32)) (q (w 0x1bbe01486ee8977 0x243a225c51b0895 0xa42d040e981d2 0x16061d685808b43) (w 0x27a22f6c3b10bd9 0xeb420247d381fa 0x101628886de875b 0x2602047c0dd011d)))) (q (q (q (w 0x9f44c546df8a1a 0x260614289e4921f 0x4722afc0290abd 0x9ec20b411d8052) (w 0x18de2898636882f 0x17b2008c0bd0021 0x9740ee45ed84ba 0x262e4d6867e83bb)) (q (w 0x1d743ac85a70fa9 0x1ec4517879e8b4f 0x1dbc12d852a935b 0x19724f2c6750f62) (w 0x176a4f4c5b501be 0x285c3214a2d82f2 0x17dc390871d0e4a 0xeec4a285cb0052))) (q (q (w 0x102c20688ec8b97 0x112c29e81650886 0x198c4e981ab13da 0x1aa438c87250c86) (w 0x1c7c390870f0e46 0x134c2e5444b8052 0x172e083885a8a7b 0x14f613381c70a79)) (q (w 0x274c2e381590b41 0x94c121853d11db 0x14f6045826304aa 0xdac51580a7049d) (w 0xd2442b424f84ce 0x99c0e381470d76 0x154a42bc26304a6 0x171c05380290446)))))))) (q (q (q (q (q (q (q (w 0x14f442b89b913a6 0x94c12a81a1049e 0x22c1d9826304ce 0x112c4a24223830a) (w 0x28742478240849f 0x1f84235852f0d66 0x235c0ac855312b6 0x27342e38029120a)) (q (w 0x273c42a89d3016e 0xecc515824f0422 0x190c07186628423 0x1aec4e789b8849f) (w 0x89c11282290422 0x84604582230426 0x842111c5ef1351 0x724476421194ae))) (q (q (w 0x263c133824304a6 0x15c44e9444b84c6 0x8a45158225044e 0x22c10889eb0896) (w 0x8a444289b90766 0x27ac2258227044a 0x22e264808b0422 0x82a108c1c71461)) (q (w 0x133c045420b844a 0x11043be408b89aa 0xa412682d68897 0xcc40e983dc891f) (w 0x57424a84470892 0x239425183c9143a 0xf7631888bb0a1e 0xf24216818707e1)))) (q (q (q (w 0x25740d58650830f 0x61c3eb444782b2 0x27c42f887bf0bc6 0x8a441a41878882) (w 0x15c629d88308a7b 0x1df4121891309f5 0x137c10983dd04c6 0x1ae43988a2b1172)) (q (w 0x1e0c3c284a30eca 0x8e430e860b0052 0x1b4c04587170ef6 0x14f4269808b0f02) (w 0x61a1eec08b0ae2 0x25ec1cd41878802 0x249c196853d878a 0x1dbc0c3876c8ae3))) (q (q (w 0x95a2f1c7750ed6 0x98c133817b12da 0xbf23dfc1850edf 0x90c16b40d581aa) (w 0x68408b82650052 0x279411c860a906b 0xdd403e48578e42 0x1f633d87270566)) (q (w 0x61e38e81870e3d 0xdd433980ab0a51 0x1b743ee85f706d6 0x1f425181870052) (w 0x20d44b3407d8bc6 0x61442b815300fa 0x287c0b9843880fb 0x289438a40ab839a))))) (q (q (q (q (w 0x5d40c1843a82a7 0x1f4055826511aa 0x1b4c0c283dd130a 0x1f63df82270426) (w 0xdd4014825911ad 0x1dc43da87230f5e 0x1efc109807d0cee 0x1f62698185130a)) (q (w 0x223c06d807704cd 0x1f203bc0a70452 0xdd43ee407d8a9e 0x83405b886d0052) (w 0xe2055c9d30b76 0x223c06d801700ee 0x1de41280a71302 0x76056801d01b5))) (q (q (w 0x61e29e827b01f5 0x1d3c3a582d70e8d 0x20cc014839d11ea 0x5ec12b8107030e) (w 0x98c133801d0486 0x134c44d418780ee 0x2ac0e182650306 0x1dc0c38213044a)) (q (w 0x1f61ee807d104a 0x61e46b89430565 0xace10982270155 0x1f21eec94d0789) (w 0x12c087407d8992 0x111436a81db03a6 0x1df40ac89190ff6 0x21144f8843f059a)))) (q (q (q (w 0x143c325877b0be2 0xa410884d30fae 0x1e043bf87170d42 0x22c39887830eee) (w 0x99c0d082630486 0x82c13182550742 0x1004006421180fa 0x1df42538845081a)) (q (w 0x26ac45c850f11ae 0x1a84515802902ca 0x1ddc3c0877f0e2e 0x6841d087830d72) (w 0x84c113822904ca 0x82c0fd808b0422 0xe84350400d80fa 0x89c0068255059b))) (q (q (w 0x1f4105808b0422 0x221404582cc801b 0x1f4006820b104a 0xf6c501400d8992) (w 0x110437881a90ffa 0x22e181880080fb 0x25420d4c3030ac5 0x32108c3c5117a)) (q (w 0x1f2c3ea400d899e 0x26fc3ea42cd93e2 0x160418484c0888b 0x1ee43d887ab0cae) (w 0xb32253c7830ee6 0x1df43bd84410946 0xb363c287810efe 0x130638a836f0e2d)))))) (q (q (q (q (q (w 0x61e46b818704b1 0x9663b583750ce1 0x196c33b80d10cf5 0x1a34126813481a3) (w 0x187406883750eea 0x1a12068c0290fae 0x1aa438b864301a6 0x1c8c39087190e1e)) (q (w 0x1c5a069c0290e4e 0x1e143c0868f091e 0x34e51580d3119e 0x110451284a30889) (w 0x1c9c39187210e3a 0x1c5a222c71f0e2a 0x226a092c029024a 0x93432d407580ea))) (q (q (w 0x84c11280aa8a9f 0xb32055c1af036a 0x34e51580d30d76 0x1a7433c80df094d) (w 0x1b4c33f80d30f06 0x62069c1bb0342 0x98c00cc257014e 0x6bc26980d30452)) (q (w 0x23443d540a78376 0x27ec30e81870f72 0x90c36984370fae 0x28ac09281750306) (w 0x34c093819881a7 0x95c109822902ea 0x29c460826504ce 0x1ffa053c00d0186)))) (q (q (q (w 0x169c29e83c5056e 0x100430189c705ea 0x1eca061c60b0be2 0x272069c7af0b1a) (w 0x1c8c390871d144a 0x27601487150e4e 0x1f5c30f80c31415 0x6ec3eb861d01a6)) (q (w 0x98c0d08243013a 0x342fe84d30156 0x123c38e40a7814e 0x29c3d287a10d2a) (w 0x289409a40a789a6 0x29c061c95f01a2 0x2ac1318243013a 0x27600685fd09a6))) (q (q (w 0x98c04e801d0d4d 0x7600685fd0156 0x2761e288c90199 0x98c0d781bb0031) (w 0x7400685fd0452 0xa421b84448033 0x61c4fd401d8da6 0x60c0ba801d0186)) (q (w 0xaca00ec2570486 0x29343d540a78452 0xa43eb861d086e 0x743dc87b10e4a) (w 0x1b4c053818302ea 0x84c13282431182 0x134c00c82670452 0x6f446084e68033))))) (q (q (q (q (w 0x11200ec8250bfa 0x9942fe818302ea 0x6400e81050386 0x90c5264019801a) (w 0x684306826510c6 0x76200880309ca 0x1dfa00cc4cf0031 0x6ac32740458f76)) (q (w 0x100436840a78f3e 0x2ae42a820d09c2 0x62061c1ab0351 0x1354006401989aa) (w 0x1ffc2fa400d8bfa 0xbd43f5828f052a 0x17c431884790bba 0xf2411c80290802))) (q (q (w 0x171c4e98855016e 0x6840da89cd10da 0x28ec105826701e2 0x10da068c00d0032) (w 0x17dc4f8843f0136 0x215405b80290a1e 0x6840da810913a6 0x344105826701e2)) (q (w 0x3400c8a3b0da6 0xdd4040409b899e 0x274c42a80b70da2 0x89c42c85bb10da) (w 0x26c10982250452 0x662040c00d0032 0x6d408f809b82c6 0x2dc1b786a081a3)))) (q (q (q (w 0x130439240d390da 0x47e0da826681e3 0x342040c4d50101 0x133c4ee86d31012) (w 0x6f44f380bd009e 0x134c00c8081001a 0x66c0bb803a801b 0x20617f8800809f)) (q (w 0x2632068c45f0519 0x1414427412588b2 0x68421f889a824f 0x36c0318222826b) (w 0xe843b14177815a 0x24e44bf83ed030f 0x9340c341a9804e 0x4d42984187804e))) (q (q (w 0x6a441281870672 0x1d6434581590792 0x90209ac7130ebe 0x914417810f03b6) (w 0xce416585650492 0x5641e489230ff6 0x10fc298418785c6 0x24e411382431136)) (q (w 0x6840d5826704ca 0x1a341e48159030e 0x1dac39687670e2a 0x24cc09a83b111c6) (w 0x124031893702ee 0x2b426481fb01b6 0x134c267853b126a 0x2292056c0ad0bb2))))))) (q (q (q (q (q (q (w 0xd444804135942a 0x13540564177869a 0x61e1f18986815b 0x9a0d4c0671409) (w 0xec43b042238742 0x5dc31942298ee6 0x110427c84010792 0x16e42cd859f0946)) (q (w 0x207c2d288170d4e 0x88c33f80ad0a12 0x5de26a84cf0da6 0x5da056c0ad1255) (w 0xf9430d41778992 0xf4440842238d5a 0x13540bb8027062e 0xf941f3848282ef))) (q (q (w 0x13540bb80ac848b 0x1d2c14640ad89a6 0x5de1c183810f2e 0x1e2c05588df05f9) (w 0x1e3c3cd87930f2e 0x2ae0838101020a 0x84c10d88750539 0xe7c14682c10786)) (q (w 0xa72124c027073a 0xdac4a684e30436 0x157a159c0270a12 0x14406142cd8ae6) (w 0xbf6057894e8187 0xd360568a490df1 0x1cfc3a7801d0b35 0x2ac2f280050b4a)))) (q (q (q (w 0xe841b585090446 0x186200ec027073e 0x26a421e89750326 0xd9406d801d0cfe) (w 0x86c1ea84cd09a2 0xdfc1d0839f02ee 0x760138385053a 0x33a055c5bd069a)) (q (w 0xec43b141778152 0x88e49489308327 0x199a055c0270156 0x1794013435186ea) (w 0xd962de80ab0782 0x16f41b2801d0e01 0x211c2e1401d815a 0x16f41b2828b0736))) (q (q (w 0x16f200ec01d0156 0x2ae00e80270702 0x1dd2145c0f314a5 0xec434541938326) (w 0x5f402343658d1a 0x1dc41d8875e82fb 0x9ec159834c87db 0x18a2159c2850502)) (q (w 0x24dc27f85fb0b46 0x4424181bd087e 0xd34056850d0a12 0x218c09644458b7a) (w 0x231c2a4860d0222 0x93422289390802 0x1ca435887590e26 0x132c00583b1013e))))) (q (q (q (q (w 0x9ec056850d0a12 0x86c161836b055a 0x16f41a6880d053a 0x9c00e83650452) (w 0xec4389412d8156 0x218c27e824d0016 0xfb425182b30c1a 0x14242de8365025a)) (q (w 0x64c114801d015a 0x4b601383a10156 0x7609683150039 0x7405583d10259) (w 0x20e200ec027078a 0x24605f80c10122 0x2b437d83b10df1 0x1a0c2fc86f28157))) (q (q (w 0xe0c11140c18e0a 0x9c00e83c50722 0x88e1e082aa825b 0xe441c1812d098a) (w 0x76013801d078a 0x2064064814b00f1 0x9c1e180a91026 0xf0c1b4412d803a)) (q (w 0x2312159c01d004e 0xbd43f740d981b2 0x12fc0134315803a 0x20842da434d803a) (w 0x207425183c90e22 0x1d2c39f87470b36 0x1c821e8c0ad000a 0x2b438386991042)))) (q (q (q (w 0x1ebc268879f0792 0x96c1a687a7099a 0x13441e8834d0f62 0xd343d9425b899a) (w 0x1c6a12dc25b0e9e 0x13443c4811505c6 0x6f4326862100a2 0x1e3c05e87930652)) (q (w 0xa243ab87010f16 0x9c266825b050a 0x167a12dc01d015a 0x22cc46a42e3899a) (w 0x24221a6c26704ca 0x354382871f059a 0x2b4284834d0342 0x128c234801d05ea))) (q (q (w 0x92406a8704859b 0x68400e82f5059a 0xb8c35380ad069a 0xacc04b80af0152) (w 0x96c00e8527056a 0x1334268802707a2 0xacc057881e859b 0x740138527056a)) (q (w 0x170a159c2cd0e9e 0xa14144832d05fa 0x7412d84690566 0x149a12dc0270742) (w 0x9c18883c301b2 0x1ba206cc25b003a 0x1b9403380db015e 0x13443c483c9062a)))))) (q (q (q (q (q (w 0x1e3c32684cd139a 0x4143cb87010f16 0xc6406c81070202 0x2b4013825b062e) (w 0x1d6206cc4c7003a 0x2c1d88375114e 0x24e412480ad053a 0xe840c9839d11ea)) (q (w 0x2ac01382f51266 0x132c00e8929125e 0x7aa124c0d90452 0x21d41fb849f015a) (w 0xf0c26585cf0492 0x24bc49485270582 0x9c06c83a1073a 0x4a44954249803a))) (q (q (w 0xff406a81ab126e 0x9241eb83ed09ae 0xafc15a8939126a 0x64c29388f5063e) (w 0x24bc49982291252 0x7406c82f5015a 0x356013839d0742 0x9263c787430519)) (q (w 0x16d444988770e21 0x144d1874f0e7e 0x14242e6871a84b7 0x235413242b38882) (w 0x14a40d082cd84ce 0x1a4c15986250bee 0x1aac082878b0f36 0xc5c188824904b6)))) (q (q (q (w 0xb541d0839d01aa 0x35600e82f5004e 0x1aaa124c2a70e25 0x9c18b878f0e86) (w 0x284407c42a7803a 0x14dc49b85b30bea 0x12a40d081ab1182 0xd9449c8935049a)) (q (w 0xbd41ce88f5063e 0x24bc01380d5003a 0x1c4c06c89291266 0x36400583b10326) (w 0x68425440d5815a 0x1a4c12b824d04ca 0x4143c5879b0e36 0xf0c12d8829020e))) (q (q (w 0x9c153801d05ea 0x35601383a101aa 0x231a06cc4cd125d 0x24e43ac84010f9a) (w 0x23d41d8821b06ea 0x2ac494800b0452 0x142426680d90996 0x7417a80ad004e)) (q (w 0xec410d824881b3 0x64c005822907da 0x19fa055c0ad0156 0x2ac1ea89a9037a) (w 0xe741a681a101b2 0xa7401380d5015a 0x23d42e9867e8157 0xe74263892f1252))))) (q (q (q (q (w 0x35400e80270156 0x3664d189a88157 0x24f413b83e30a4d 0xc4418b830b01aa) (w 0x2ae00e80270156 0xda41a4802101f5 0x2a446280db025a 0x860558027070a)) (q (w 0x31c06581f10691 0x149c1608895014a 0x2ac00e839f129a 0xec4494892f004e) (w 0x8605680210016 0x31c06581f10129 0x9dc1f186aa8157 0x841858317127a))) (q (q (w 0xe8406a801d004e 0xad41b4401d804e 0x14443d94021865a 0x86c33940278a2e) (w 0x144428987b0815b 0x14a439b8a4c8197 0x4542b4819081ab 0xb6c475412d803a)) (q (w 0x444103419385aa 0x5d40b041f18432 0x92601387b88453 0x14da12dc44b0efd) (w 0x8c408f429d836a 0xa9e19283c4823f 0x1d82159c4551339 0x2da16ac7530a32)))) (q (q (q (w 0x70c16dc6a10a32 0x14643be42e38392 0x742fe81590d6a 0xc460e1848a8617) (w 0xc4218ac3811081 0x32c124431188c2 0x193c08a86408197 0xc6609486c48493)) (q (w 0xd963a985150ec5 0x1d8c3ad88150859 0x96e12d878486d3 0xec63cf81150e0d) (w 0x7f64ab81fd0f09 0xd6a1e8c8fd0479 0x741df435b803a 0xeee00e83ba877f))) (q (q (w 0xeda1dec01d0779 0x741af43b7803a 0xd8600e836086bf 0xba21aec01d06b9) (w 0x7417542e9803a 0xfb600e894485d7 0x25a21fbc01d1285 0x744b54445803a)) (q (w 0x116600e87d68897 0x154a22fc01d0fb9 0x74318448b803a 0x129e00e895a891f) (w 0x143a260c01d0c69 0x7431e44e7803a 0x143600e87f48a13 0x8e2150c01d0541))))))))) (q (q (q (q (q (q (q (q (w 0x740094239803a 0x143e00e87e08027 0x572298c01d1305 0x741ef415d803a) (w 0x152600e892087bf 0xb9a2a9c01d0c3d 0x744b042e7803a 0x15a600e85fc8ac7)) (q (w 0x1b8a16bc01d05ad 0x744034573803a 0x168e00e865e8b03 0x24622d3c01d0db9) (w 0x7431b45bd803a 0x179600e86d48bc7 0x7722efc01d0bbd 0x742d041dd803a))) (q (q (w 0x17f600e87c68b43 0x28222e4c01d0b91 0x7451e4619803a 0x187e00e862e8c37) (w 0x235a310c01d146d 0x743e74625803a 0x3600e800c8c53 0x27ba00cc01d0031)) (q (w 0x1cc3db401d803a 0x18be28d85150f5e 0xaac18b83910789 0xc5c3a384c7098a) (w 0x1e4c3a385268557 0x1d1c3c983208c63 0x42c35180128643 0x12141ff83f30126)))) (q (q (q (w 0x142c0e1818302ea 0x7743764633852a 0x273231ac1a1037a 0x18cc31a88c10c7e) (w 0x1e8440085ab0bba 0x13243f284c50e12 0xbd4155875f09b2 0x18d413245ab8642)) (q (w 0x1f9426287090f42 0x1d7c26c85ab0992 0x16ae19082f50556 0x18fc132891d1399) (w 0x14400981bd1182 0xca432a85ab0092 0xaac3af850b0642 0xc864d281908557))) (q (q (w 0xd722d5c5c106bd 0x1c72296c50b0a5a 0xaaa319c695049a 0x120427842ab8986) (w 0x98c13383c50266 0x244231ac2ab091a 0x99c0de83c31352 0x174c31a84e900e6)) (q (w 0x7e00f812e89d3 0x209c44e81090a4d 0x13b4119822f09d6 0x1440ee412f89d2) (w 0xc5c32680130eae 0x6840e581bd05ea 0x2f412287690e02 0x131c262812f0f12))))) (q (q (q (q (w 0x2772097c50b0992 0x66a274c233045e 0x21ca275c1991152 0x8bc276c8550a26) (w 0x441e246358466 0x18f602b859e8c6f 0xdbc2608823076d 0x2942cf465b8a32)) (q (w 0x1a6c06f86770cbf 0x8c411689cc8d47 0x38431e86548d8b 0x1a8e35180db0d36) (w 0x4236ac917040d 0xa439146dd8392 0xc7e1ce831e8dc7 0x1a6c06e86550e8e))) (q (q (w 0x1e4c35187810cee 0x166417c84768dcb 0x94413280f50342 0x12b44b284ff0486) (w 0x1874206840b095e 0x1164312845f0be2 0x3438486e30436 0x1b2c3a287910f6a)) (q (w 0x1b941e2836b0d5e 0x1a8c3c087470f26 0xbe63af86770d36 0x1edc35183a10f01) (w 0xc9c3db42f985f2 0x1e4c28b85130f6a 0x1b9635187810e8e 0x1b9417c805f0269)))) (q (q (q (w 0x1a8c3c087470f26 0x19dc34d80dd0caa 0x27340c08210826b 0x265c46083c50dba) (w 0x4d43d781cb0652 0x19dc34d80dd0caa 0x4d635187810e8e 0x27606480a50139)) (q (w 0x149a17cc8470b3d 0xd2406346dd901a 0x1e4c03c87bd0693 0x4d407e81030e8e) (w 0x1d1c3c986dd01b6 0x197c09a86a30f02 0x197c09a46e5826a 0x222403d809c8cbf))) (q (q (w 0x1ee1e2854110ea 0xf142a0807910e9 0x31400b805a813b 0x312374c9cd03ea) (w 0x1ba407f8147012a 0x36c04e8393071a 0x1b1413382630cbe 0x4d435187810dca)) (q (w 0x1d1c3c9885a813b 0xe360ac850c826b 0xb9200cc4c90031 0x18bc3da42e5857a) (w 0x128c295462f8a32 0x243c20a80d08a57 0xa1e1408287063a 0x21232fc29b1281)))))) (q (q (q (q (q (w 0x266a351c17b0302 0xf243c046e58006 0x4540ec86008dd3 0x15ac0c846018a16) (w 0x127c2f784628ad7 0x5c40b5823e88c7 0x5c6153884082d7 0x31a2f7c2bf09e1)) (q (w 0x209c4204095812a 0x1bee3ec873e818f 0x1bca38ac28f11b1 0x1bbe377871d0bbe) (w 0x1ca622a87d910b5 0xa4e1e7829307dd 0xd8239bc5130ec5 0x26d425343618b82))) (q (q (w 0x2c29d88168ecf 0x1d94070868c8a77 0xc23b5c53b0c92 0x145c04447758462) (w 0x2263b9800d10da 0x14ec324888f0e5d 0x51e1138267028e 0x1dc26480cb0031)) (q (w 0x2cc34680dd0cd2 0x1dac29d8649028e 0x89c11280888033 0x641328263005a) (w 0x105424440198016 0xa0c15e8094805b 0x22647284e680ef 0x1104289845912c5)))) (q (q (q (w 0x66c00f8198812b 0x2ce18782ee803f 0x27120a3c3090779 0x12e41a242258942) (w 0x11643f642278206 0xef62d784c0857b 0x4f61fe813d05e1 0x144438683a11105)) (q (w 0x25cc24244b98e16 0x14ee01486f2890b 0x63c0c88447022d 0x145c35b8702888f) (w 0x51445646498e16 0x1c32334c26504c6 0x145425c870700e6 0x132c1eb83fc8d6f))) (q (q (w 0x36c03388b48e5f 0x14542a4476b80ce 0x1dae3b5881c8ee7 0x1efe12685130b41) (w 0x1efc3e3c3a10e19 0x5440de87070de6 0x20740118a11033e 0x13023dfc0db0d06)) (q (w 0x1f2e14a85ab8b56 0x1ada3dfca010f7d 0x7438346b78a36 0x37c508891f037e) (w 0x26f4341881d0cc2 0x1dac37c805d01b6 0x14ec3df86fd0d6e 0xc0435b850e837f))))) (q (q (q (q (w 0x1efc37e81bf0c82 0x1ade3b586f90a76 0x1bf23b5c9d91039 0x1982277c7bf09de) (w 0x13bc35b891f0ed6 0x1efc37e81bf0c82 0x13be03189a6837f 0x32a35bc4a30ac5)) (q (w 0xe44065476b8742 0x18c0cf47bf8a4e 0x1f361688216833f 0x122a044c0890861) (w 0x141423247cf8ada 0x80424547d78306 0xdb41b988688403 0x141c250855309c2))) (q (q (w 0x2394217825b0886 0x1f1422c84e70c16 0x5e444d877f1102 0x3f40a8817502e6) (w 0x1ddc35c873102ca 0x133c37e84c30f06 0x132c3bd84cd0eca 0x226a0b9c77d0052)) (q (w 0x21fc44084610386 0xdb626584c301fa 0x2c643f80b11101 0xfdc222834f1219) (w 0x28740e1825a8887 0x12f425385070d66 0x5fc38b81030162 0x1f763be848d02f6)))) (q (q (q (w 0x23c441585dd0c45 0x1fcc08a85650ace 0x23343bd876503b2 0x1f7426c84c5098e) (w 0x6843be871702b2 0x125c14783568c47 0x4543f3804907ea 0x1bf43b284e70bbe)) (q (w 0x133c266836d0ef6 0x68431187810996 0x188e014871686af 0x134c26786e90ef5) (w 0x214422187848dd3 0x1e0c25e87650a0e 0x1c5c26284d103b2 0x40c24683c90ef6))) (q (q (w 0x129c47886e90dfa 0x27c40e1877e8887 0x1e0c3bd87f30852 0x110c3c084c30996) (w 0x68427385f7108a 0x1ba437e817f02f6 0x1df4370862306ae 0x13141e4877a82f7)) (q (w 0x5ec1b680b10f02 0x188c370877d06ae 0x5fe132817b835e 0xd5e26985c90df9) (w 0x42c0cc84a50dc1 0x1f1441787e707e2 0xf243bf84a709ce 0x2c41ab877b1136))))))) (q (q (q (q (q (q (w 0x12340bd877d01fa 0x5d40c182430052 0x25f446d40b182fe 0x162412a87e703fa) (w 0x76437085bd023a 0x1314466801f0ef6 0x5d405884d90992 0x3f40bf82430306)) (q (w 0x2c638b817b0efa 0x7c408ec3551121 0x17fc4e180f50222 0x1f9c30c882f0afa) (w 0x129c2458531059e 0xa40b985a710a2 0x5940a881750e2e 0xdb43bb86b90e62))) (q (q (w 0x1d9426786fd0f06 0x1f143be877b099a 0x2c43c084cb0986 0x2244304875281eb) (w 0x14c43f382f50126 0x1b84311811509ce 0x5ec07e80f5003e 0x133c37e878306da)) (q (w 0x1df43bd84cd0eca 0x1e0426584c30f8a 0x10a40c840f58162 0xbcc17a804908e6) (w 0x22443a9828f05da 0x21143f3809307e2 0x188c08a84e70bee 0x214415e41738dc2)))) (q (q (q (w 0x201425087170052 0x1e140b9801f02ea 0x5ec07e87c501ea 0x1bf4261878306da) (w 0x1dec2668765099e 0x1df405887810996 0x124473819081eb 0xfcc3a9828f05e6)) (q (w 0x14720b9c1150126 0x148c04380a3007e 0x81c101812d085e 0x1c5c42881590ffa) (w 0x1f9c2be81730812 0x122c30e86b3108a 0x45422c84a709ce 0x1e1400f86e10c46))) (q (q (w 0x118421f818302f2 0x1d9407a877f1136 0xdb43c1877b0dfa 0x130c26584cf099a) (w 0x59407e80b10f02 0x1df43bb86b90e62 0x764286408782f6 0x18e410d86568163)) (q (w 0x1ebc15587b481eb 0x2120b2c5130a22 0x7cc4e64085808e 0x5ce1328263028a) (w 0x1bea008c7bd0021 0x29c2c0417b88aa 0x1e743d2879f0c9e 0x7ce44b877a82ff))))) (q (q (q (q (w 0x80e41e83970a69 0x35e2ae80d70efd 0x1ad418585190e2d 0xb540398364857b) (w 0xb561e0872a859f 0x1762185c1bb04cd 0x179c0148833004a 0xd5e04f835e86ab)) (q (w 0xd543ef436586e2 0xd56014825d0dae 0x14ec28584c90019 0xd8c445435586aa) (w 0xe5e13a82f286c7 0x1d721dcc4b30771 0xe8444043f38e6e 0x2dc28888728813))) (q (q (w 0x5960b287b68853 0x195a217c87f0019 0xb6a221c64b0a32 0x1cc41288850416) (w 0x14443b0420b801a 0x12960de826688e7 0x27ca259c3170489 0xdbc1dd429b8536)) (q (w 0x12f620c84888777 0x16e22ffc3e71459 0xa1420b46d7949e 0x1ba612e87f2882f) (w 0xd520a3c51b028d 0xa42814035806a 0x14ae288852a8a07 0x2442008c0bd0021)))) (q (q (q (w 0x9144754731848a 0x1d96438885a8e6f 0x262a134c26906a9 0xa040c9445b88b6) (w 0x197e080865e8327 0x1b92143c289050d 0xb0403b41098212 0x186e289861a80ef)) (q (w 0x13a372c51507d9 0x374048404f81fa 0xd8e01283628123 0x186231ac6350195) (w 0x97409646198a2e 0x64e1448192825b 0x1ada143c27d050d 0x146c00e42898a22))) (q (q (w 0x13e0d8804e803b 0xe118822d0005 0x118e2318277093d 0x10ba35bc3a10ef9) (w 0x2204006420b8416 0x144400420b8416 0x32c17b820a885f 0xbde14684bf001a)) (q (w 0x1d3c1cf839d0f36 0x341d080cb0a22 0x5e444d47dd8416 0x1e5c3a582f68fbf) (w 0x32c1cf839d0fba 0xbde105800d0742 0x1f762938011104d 0x14443a781bd0c6d)))))) (q (q (q (q (q (w 0x440e184928fc3 0x1d3c47a87e1078a 0x1b4c1ce85110f36 0x32c17b84cf09a6) (w 0x1e6e105800d0742 0x440e181bd0925 0x23d426786d3078a 0x1e6c3cb839d0e96)) (q (w 0xe8406582f709a6 0x195a006c20b001a 0x992105c6590a22 0x1c9a17bc1af123a) (w 0x1c92249c7250a22 0x32269c7210a2e 0x144329400d8992 0x1a7c28986988f37))) (q (q (w 0x22e1de808a8fc3 0x7a1dec21b08bd 0x208c26047ed82be 0xa541ad45fd8bfa) (w 0xbb635582ec86b7 0x1d723f7c31705dd 0x3438447f39332 0x6ec117804c8feb)) (q (w 0xd0c3de8610809b 0x1fee006800a8c23 0xd74381809f0ce1 0xbfc390435b86b6) (w 0x29400b80da8ffb 0x6e60dc84bc9007 0x3ee06d80a501f5 0x12f61b784cd0ff5)))) (q (q (q (w 0x344bc834b0c91 0x6ac0ee434b8426 0x120420f464980a2 0xf243f5441f857e) (w 0xdc0424481852a 0x5642d04037838e 0x197e1d3865e810b 0x1a6434e85530d29)) (q (w 0x286c21183c4900b 0xa6408c83f48847 0x55c029812c900f 0x1b9e05086e680a7) (w 0x1c722b1c5150ac5 0x1c12406c71f0792 0xdbc2874815941a 0x20660ac86e8902f))) (q (q (w 0xb961a182e50519 0x1b421a1c37d0a4d 0x16820a2c145045a 0xb1a410c573122e) (w 0xb0c408414f829e 0xd72163c41d0842 0x1454470441d8b82 0x11ac14444218a32)) (q (w 0x11ae22c85c5076e 0x92c00684510d05 0x92e33e86910d0a 0x103430981e70b2d) (w 0x128c28b84e10806 0x16742cc824b089e 0xb5c14488bb089a 0x1a1c33e8691091e))))) (q (q (q (q (w 0x92e251861b0a2e 0xddc1bc84590c16 0xde6347869d0a2e 0xde422c846b05a5) (w 0x1a7425185170d1e 0xcc4268868c85a7 0x14942eb83cb02ba 0xa240f4844f0c26)) (q (w 0x1a1c33e869105ae 0x4e4251861b0a2e 0x154c28b84e309be 0x116430541398946) (w 0x145c23488050272 0xf209cc69d0946 0x138401ec4790426 0x90c28b840b0562))) (q (q (w 0x100401e84028563 0x264429185550796 0x19f434883c505ea 0x1d9c0ae81e70a2e) (w 0x113c158824b067a 0xa242f8860b0486 0x4e41b5845905ae 0x1a7425185170c36)) (q (w 0x474312403d85a6 0x100410c81f10222 0x47628b848b0afa 0x90209cc0af0d4d) (w 0x144328415d82a2 0x104427541e78eb6 0x1f7c27541f182ea 0xac625f8a428497)))) (q (q (q (w 0xb4e2f087cf0319 0x67a189c86f0625 0x28e43f2419f8252 0x18bc37183ed0d02) (w 0x23e4334433d8f02 0x1e0410187b686f3 0x145c31785130f6a 0x20a1e5c7470f26)) (q (w 0x254c02f82670036 0x100e371848a8037 0xf32205c3950a81 0x3a4290816b0baa) (w 0x434025850d03ae 0x179440c818d0226 0x1c243c887450d96 0x14bc2b68159001a))) (q (q (w 0x1b8c27388e50806 0x20844d084448097 0x15b40c6818f122e 0x208410340e98916) (w 0x99413382430426 0x15f407481a102d7 0x15f40b540e98916 0x2742a4416b8916)) (q (w 0x1d421e6c6e30c5e 0x20a201c1830302 0x72c133814b0c7a 0x100c017859e8107) (w 0x230404189cd0d46 0x27e43d781cb132e 0xb741e682f505fe 0x20e4c08526805f)))))))) (q (q (q (q (q (q (q (w 0x6ac3d4855905a5 0xf1432a80c30b0a 0x25341be87b702ca 0x1b8c1cf85270742) (w 0x1d1c04187af05ba 0x81a061c7230f26 0x434312813b0176 0x12bc256856f0c26)) (q (w 0x9342e681a109fa 0x149c156869b069a 0x1edc3a286cb0f5e 0x129c431848b0afa) (w 0x1b8c39183a102ca 0x1ed410d87930e8e 0x30c33b800d0e12 0x2ee376802f0f02))) (q (q (w 0x27c22586d505a5 0xd343b881a10396 0x1e443a2839f0562 0xe840b2848b0afa) (w 0x1e4c3a386e30e46 0x3438487b50436 0x1e0406180bb0cee 0x2ee37682dd005e)) (q (w 0x30e1cf88490a4d 0x6ac2ef84c50f41 0xe2c15386550bc2 0x1ebc0b2839f0a4e) (w 0x2ec3c987470186 0xb7400687090742 0xbe376802f0f02 0xbcc05dc0650b3d)))) (q (q (q (w 0x1d7c4d486d307f2 0xf2c025413b805e 0xb4e3d487230356 0x12a19ec0b50679) (w 0xe8400881650342 0x1ebc19e8317078a 0x274391874705a6 0xbc3af813b0f52)) (q (w 0x25544e640118dda 0x7040e387b702e6 0x8fc0b585f90486 0x129c04b869b105e) (w 0x1d1402f83cb01b6 0x3438486e30f22 0x12e3d787a902b2 0x12c18d81cb0035))) (q (q (w 0x1d7c39186ed0276 0x4432a80b5005e 0x4417c86768023 0xd7a008c02f0ebe) (w 0x81a00dc29506de 0x16442ad402f8436 0x1e02025c11b0676 0x284a04ec62f02ca)) (q (w 0xbfc3b9411b87f6 0x5ae1ba83568277 0x95c07e8175003d 0x3400882651182) (w 0x8fe159872882e7 0x26ea169c99d0ec9 0xbe600889cb037a 0x13ac0bc84e904cd))))) (q (q (q (q (w 0x1e4c24482bb090e 0x1d7a19dc00d0022 0xcec3d782ff1442 0xbe417a80110caa) (w 0x23042ff433b879a 0x6e415d848709d6 0xcec18487af0912 0xf3417c82f50022)) (q (w 0x60c4e641b9801a 0x121c4fc88c1132e 0xbe43af82ff0f5e 0x50a15dc3cd05ea) (w 0x1ebc24482bb00ba 0x443af89f905fe 0x50e1e682f905ea 0x1dc41b7881b0b55))) (q (q (w 0x1ebc44887a10546 0x42c14782b90912 0x44030819d05e2 0x1b8c317848f0bba) (w 0x6e43da82f905ea 0x1222151c143079a 0x195418487af0086 0xbe40dc81430546)) (q (w 0x10e00883cd05ea 0x1e020a1c3eb11b9 0x81a0dcc043073e 0x75c206835d0096) (w 0x17042be84ad052e 0x117c2d584450c4a 0x27c10d84c10916 0x253417286770ebe)))) (q (q (q (w 0x1b8c3a3879306d6 0x10c3c08011030a 0x12e28b814307d6 0x184c2b781ad138d) (w 0x13f42e684ad095e 0x169c25385f710c6 0xc9434d8655049a 0x20a4293875f055a)) (q (w 0x34384804b078a 0x1d1c3c987450d96 0x1c8c02187810dc6 0x13143da85170372) (w 0x1e041d087b70f5e 0x46c0cc404b8086 0x714063411b8366 0x17cc4e641ad8752))) (q (q (w 0x12c00881bd04ae 0x6cc0af811a8367 0x12c00881bd1182 0x4402581bd04ca) (w 0x4413289d10097 0x46c09480ec8237 0x234a08dc0110e8e 0x16042f1875f05ea)) (q (w 0x1b8c13182530f6e 0x272c0d0804b0f52 0x6bc4e681bd0f5e 0x6ce008811b036a) (w 0x232c1fe41b98426 0x16ac245828f0afa 0x108c04f83750a2e 0x1b1411786770f6a)))))) (q (q (q (q (q (w 0x1ebc4e681b90366 0x6f40da81af0e12 0x10c3c086e3001a 0x12c1eb81430022) (w 0x172c3db404b8236 0x6bc3d789cd0bc6 0x1d1c0d081bd036a 0xbd43d480110dc6)) (q (w 0x12c09a81728237 0x2104232411b8236 0x122424384eb02f2 0x443a38793037a) (w 0x7ec02580430f02 0x2ec17741358236 0x90c3e880d50442 0x11642f8861d149a))) (q (q (w 0x1e4c42087b7013a 0x1e0400886e30e8e 0x1ebc08d87a90086 0x92c03a409d826a) (w 0x6f435684170536 0x2ee141828111ea 0x1b8c10d82790c31 0x12c3d080430f02)) (q (w 0x10c1e287808237 0x1ebc08d87b4826b 0x4402581fb0176 0x27414083dd0cee) (w 0x1e4c3a380430f02 0x46c1c581348237 0x10c3c0809d0502 0x35208dc7930e8e)))) (q (q (q (w 0x2ec3d7811b05ea 0x443a387930f6e 0x7ec02580430f02 0x18742f8809d0f52) (w 0x1e041d086e308b2 0xe840b2409d8086 0x27604e80430f02 0x12c36983a10cfd)) (q (w 0x27402187810646 0x1e043158826813b 0x1862008c0110086 0xf1433b836b0436) (w 0x1ebc43c87b507ba 0x1e4c140809d0022 0x10c3c086e30e8e 0x1e02008c04b0f42))) (q (q (w 0x1fd400880430c62 0x75419a84988023 0x17a42f5851d0b2a 0x4dc2368453042e) (w 0xabc01f800f02de 0x15b401581910bca 0x23c427387e70916 0xf2404482d1094e)) (q (w 0xfe0288638801f 0x252021c24d05ad 0x153c27e404b8946 0x19ec28884590c3a) (w 0x25633180290cf2 0x128c04ec4cd0021 0x131c33c867b012a 0x9342b940958742))))) (q (q (q (q (w 0x1cc33a40bb8a26 0x46e28c851b0cf2 0x19ac35d82fd0cb9 0x145408d867a826b) (w 0x1c1c28d86fc8237 0x46e08d866a826f 0x192c3bf86490ea5 0x35c370877b0dfa)) (q (w 0x257428d88e88287 0x5962b482bd00e6 0x30a0b7c51b0841 0x5bc3be878b0e7e) (w 0x5bc35b41738f4e 0x1ad428889fd02f3 0x1eb20d9c18502e6 0x1df40d985130742))) (q (q (w 0x14544fe41b382de 0x5640c281650e2e 0x14443a541658366 0x40421441b98e9e) (w 0x11cc3b141d5820e 0x13c420f83c483af 0x7ee13182670266 0x85e32c85130ca5)) (q (w 0x3438685130e0d 0x144c06187208443 0x1c4438d89fd0926 0x6ce0d981590742) (w 0x92e350851510e5 0x1d0a0b2c1b302c9 0x1e620d9c74f0a26 0x1c2a13cc78d0a26)))) (q (q (q (w 0xa5e00687070a2e 0xa6e3bd85150f49 0xa8e33d85110cf1 0x236a0b7c16f0ef9) (w 0x1c32157c6e90f86 0xae600686fd0a2a 0xfd426383590015 0x23c400683c90932)) (q (w 0x20ac10485dd0aca 0x45428586e90ace 0x1c34288870a8577 0x98c00681ea857b) (w 0xb46285857683d7 0x1e7a0efc00d03bd 0x7aa17cc7a50a26 0x3415e41df83be))) (q (q (w 0x1c5c28c872483d7 0x1c5c28a8726857b 0x21fc0e481488613 0x1ba445786c28293) (w 0x16242c388451056 0xc8e08a81d90476 0xc8c19ac4c30021 0x90c15c887f02ca)) (q (w 0x131414d42b98612 0x21fa14dc87f0572 0x92a15cc29b11f2 0xa6c43f84190f82) (w 0x2274125429b8572 0x52615c829b0292 0x1f6c4608a070851 0x230a125c3eb10c2))))))) (q (q (q (q (w 0xa6e00682371166 0xae638086f70185 0x3414d82ab0646 0x7bc121814902ca) (w 0x1c4438d80c28537 0x92c0a4829b0926 0x14443d1424b84ce 0x1cec061429b8f4a)) (q (w 0xcee26283098f12 0xd32125c1490496 0x2f40dc800d0106 0x92e13281490496) (w 0xae219dc33b0291 0x340a4833b022a 0xae600682b88677 0x13c438883910c21))) (q (q (w 0x98c12181f70646 0xc8e11781070556 0x21cc4e984f50c01 0xabc21683ff0646) (w 0x159435982ab0792 0x5cc184850b0316 0x11a4262833b0572 0x5240d081c30392)) (q (w 0x15820b9c1650496 0x52425f852708ca 0x92c0e181d50372 0x5ce1d0814982e6) (w 0x764015851f0475 0x1ccc28c874a8317 0x95412982da8497 0x21c41da828c8557)))) (q (q (w 0xaac12583a3074a 0x5240398173059e 0xae624684d6855f 0x340a48073055e) (w 0xa7c09583fc855f 0x59c14688ab0826 0xabc1d183a510e2 0x614006848d07ae)) (w 0x1cc155824b059e 0x95c14902e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(1,1026922431410020487),(3,9664774160),(5,14362787926),(6,183),(7,95792299224248597953014906984616354941461959855620130),(8,1982578),(9,11677450286),(10,130868802688602808906743815),(12,14362001441),(13,103367622153040725921095702),(14,4169401058206027333664),(15,8486322025807343861928),(16,594276508784283039207630487696),(19,138554572284025),(20,516155),(21,13208386729564038815782),(22,1085494517749383337),(23,93696215411453014768295958),(24,101166412406919),(26,36573843402993666351112209),(27,64080743203950997588484241),(29,53198934853679317580349574),(30,9150148073742861320220),(31,5608458760187908653071),(32,16616688715103144019930474951534026758),(33,4612231017208379564061),(34,8855446057364291846193),(37,37783396492999086156791868),(38,1139547607070531729),(39,6457139632106493821062),(41,38689426612764127604891659),(44,6494042137350181625991),(45,7379494858986439647366),(53,1067481766359851174),(55,13355924648406880313355),(57,16980582641),(58,623996742093032377854448730280),(59,941362835119874198),(60,114910240563337),(61,8302007714605008560281),(62,34714767716475112885402438281566097306805923577890),(64,100949475365906288218857486),(65,1085492869622939801),(66,576519580202524719),(67,128657894252640),(68,4722848421910810181674),(69,316946806011882599434980302862),(71,47189622254751099203984625318077014022),(72,25577393810344079191474197003519500690074068238353),(73,108202698242195238399959087),(74,123709487775768),(76,8892357580805304238225),(77,1053939081573400742),(78,1761394),(83,8855473062466562695215),(85,972894078013456520),(86,8633760840166997958711),(88,576523978181894186),(89,8412670174545031864462),(91,1116991675178483832),(93,563012079788113949),(94,16175112368),(96,11585609220666350288943),(97,1121528813669064898),(99,9335137994166656237762),(101,138555110064257),(103,11745280145),(104,5132063720829625326867595944067266),(105,74961665921321318558793817),(106,14021182889409192484944),(107,1080987069696835665),(108,129207784562883),(116,2596396037224834575969367095427086),(118,13020487814),(119,13020520582),(120,1117015867252219962),(121,1859718),(122,9150269686871960772624),(123,13020504198),(124,13020536966),(125,106664775852174),(132,8412526041763293757582),(135,2089335797133173826439968242941962),(139,1080943079298834479),(141,123155503915032),(142,886401642303803698613202640937),(143,11745435801),(146,9150670557278186627245),(147,9335137994164575641776),(149,72846414464683567462596655),(150,4722830383870988599310),(151,136905372737665),(153,16443654333),(154,1008924524231794712),(155,1080987068086100022),(156,136353871487096),(157,4612194978516896825376),(158,574474002033364376239985836209),(159,8486335539904828006570),(160,109962371203209),(161,4868347825001918953402195382108247),(162,8486335537155780321382),(163,1585329197751205905),(164,1135039612953042991),(166,1139543209292456105),(167,128102769434758),(169,1117010365533331514),(174,172634801659954),(176,11678351531),(177,15704883371),(178,128651517878315),(179,8892357580805304344770),(181,12618117929805699014681),(182,139104060121269),(183,128657893892202),(184,9335079445721628819601),(185,1085496168157290543),(187,118209245290641),(188,139103925444714),(189,1139543212648063082),(190,13691658381),(191,5111761502069724527670798754234415),(195,1925349),(197,2332742055024220779640721947050022),(201,136355616964813),(202,1026919682966675598),(207,127005338452103),(212,13892968582),(214,9335137998015148335298),(217,138554572824705),(220,138555109695617),(223,12215246902),(226,76473450479740094625972418),(234,1135043460908548225),(235,1135043459364692046),(238,255041945181199821217651351566),(239,179),(240,8634085150470546735193),(241,16241836211),(243,8634004047191259602959),(245,138555109154870),(248,616566985941785177053134708909),(249,8634112177563386011744),(253,75264561531093965398802600),(254,138554573062273),(256,4722645736286467702806),(257,9335174022963675128002),(261,1135043455203942416),(262,76171477310752275358351477),(263,124806650757288),(264,68009751991583457846370444),(267,1135039057157431312),(270,963853889651286074),(271,963853889651286044),(272,138554572283958),(273,1035945575999725768),(274,13651694059682874056754),(275,9335174029561348718773),(276,12685000875),(277,9150512881256066572303),(284,27717009467),(285,1414163272303001642),(286,172627352576050),(287,1139543212648333488),(288,172627285393450),(290,16175112400),(292,8486322008206566809616),(293,136354475827329),(295,684626314707550241),(300,8486466127797655748697),(301,9298240005718076661856),(308,299615645461891783584133873686),(309,1097795),(316,138554572284005),(323,76473708761182573151494313),(324,563016481593196606),(325,15772172422),(329,886472062269703259057531052105),(331,136355549028406),(333,1135043460975304806),(334,16711540905),(336,55497419007051623021921723318199173186),(337,1135043455740813336),(338,1414193508939948087),(339,123709555286161),(340,963883583378350214),(341,9335169517162608263297),(344,8892357587952532553922),(345,1139543212648112304),(348,1117019165787865203),(349,41374838084402929211204843158548897834),(350,136354475286586),(355,9150634525732053311656),(356,1035951623716331725),(358,16912875692),(359,1085490669324083278),(360,319405457126469769663181275150),(361,9335137998562622144688),(362,13960241230),(363,563016481592819772),(364,792728102149144712),(365,9150593965844059193473),(369,9150670551227517247617),(370,1026940025945292994),(371,198094285300995605387404460046),(372,1504246261309030414),(373,1504245711217672206),(374,1026944423991754946),(379,11745468558),(380,1135039062928793702),(382,14429593735),(386,11437620870935627620390),(389,12349464721),(390,138555110105300),(391,8412670175645416308881),(392,1139543212446843053),(393,4888642616122395453820420648091818),(394,9335079445721696100546),(396,1040428282691068039),(399,1026944424125939857),(400,18740564079053816711135246),(403,9335174022963675021457),(405,284758853980834193189330411567),(407,72543814259588907627249807),(409,136901815558313),(410,2039922),(412,3947873480190300905486),(417,1026944423118971025),(418,9335151511563211866284),(420,972876485827412104),(421,931005871429888219675993448502),(422,1135043457754464408),(424,7600743172038122463310),(425,132506990731433),(426,639039),(429,846820506821127387566534443087),(432,1932092074401251350),(433,126458401448087),(434,12618009843414642122777),(435,109413622022295),(436,896344759624742151614636867626),(438,133605696577665),(444,136904500019371),(451,16443211957),(453,9187505493132019597506),(454,576519580135342127),(455,9187505488733100589209),(459,13893132430),(460,12214329391),(470,871584748658430967627746304032),(471,508960090113040446),(472,8855473083357954695207),(475,1585337444088873040),(476,76473745663680669208248497),(477,12987084355170791514144),(478,38690090862199910749888537),(479,12987084341976047943712),(480,13960339651),(487,194621209395299),(488,4612231017208245346354),(489,614092012594657280800752844978),(490,1859799),(491,16242262243),(494,8412728721890614984857),(495,36574286124865180886564896),(496,921139219441970303187357696050),(502,576514084523458592),(505,1135039061318180942),(507,4612231017210124419128),(514,61147023406922231373257586619848196130),(515,299616551934855015680385949713),(516,139104865878145),(517,136904298537113),(519,163354646046384696539016463816118745096239),(520,1121528813870096557),(526,1932092624492707862),(529,1117024664621424808),(532,9298276004824792498305),(535,100949106358957873603928081),(545,1117015862554927120),(546,4722645736836559159318),(547,747788327911271342719979798542),(549,38690090731581227435180057),(552,123617129618052973334986786),(556,27717009470),(557,15772434637),(558,1139539913509036205),(559,4722911482202137542712),(561,9150684072475384004786),(563,1135039063399170220),(567,13892763793),(576,886401642377635721902182555727),(578,132506990280873),(581,28992077886),(583,28186771518),(585,138555109154874),(587,108202661326189092844003375),(590,139104060145845),(594,16174743727),(595,27918336062),(596,4612194984014522056752),(600,12416393279),(601,132506520920271),(604,136351656714294),(605,5030644245473768577275681973067970),(606,133598783742041),(607,1085492869623062722),(608,28723642430),(617,136355549028410),(622,63145794043468081231188187460934246448),(627,28455206974),(628,9187505471139035340972),(630,9298239976027773534337),(631,14429839495),(641,32340979549720044529565710),(644,38690090862199362336251929),(646,70372704010282),(647,4722803380417380991008),(654,14351864145614343323654),(656,14942159955973048975366),(657,14315123789751604543522),(659,125359426699458),(660,13577366650333239574576),(661,113643639274792352479641625),(662,319415129713762427550740922390),(663,3547451),(664,4612194984016132833342),(665,1139542662825058485),(666,9335174022963675136194),(667,16711549097),(668,3481873),(669,12214329398),(670,9150598488137800417432),(671,127005338452137),(672,14496899225),(673,3514649),(674,3547417),(676,576514083986587680),(677,3514653),(678,3547421),(680,96218408689806),(681,4464634545523806371902),(683,8264952085322104832046),(684,15839617067),(686,1080977169931051089),(687,11437499272096421175318),(689,563013732344275006),(692,1425454),(693,12359597778403638689806),(694,3547439),(695,2535600817311215543840439949131810),(696,614090803336724210853124178064),(697,70372771192882),(702,3547447),(703,10201063448),(704,37783101309046415067316241),(705,1941677),(706,138554573168849),(710,1711436585998639164),(711,130307833077937),(713,1139544312226742453),(715,549957784193497929607120731413282958934050),(717,15436136550),(720,70372771192874),(721,544988886594994208),(722,16107225200),(723,233104854622267),(724,14429642776),(726,3481935),(727,3514703),(729,10066968622),(730,1097756),(731,1139543212648308937),(732,15704572010),(733,810742502202212376),(734,4722848401019082522671),(735,3449175),(736,3514711),(737,1876102),(739,1053941280395296874),(740,576523978249035831),(741,139101644275893),(742,14020102025498287628317),(743,15705358563),(745,2040035),(748,13892763783),(749,1026919682631098536),(750,3449191),(751,4722830383871055749134),(753,4612194984014522073136),(754,4722645732437975711782),(755,13893157039),(758,316947410622438421332469669935),(759,9187577545777718304952),(762,927840490828922958),(765,8486430115490425069607),(766,614090802635468669987397812256),(768,21436154476303134535663187721095340074),(769,15200662114420969373776),(772,13960339527),(775,37783396492985339308638264),(776,8892375604000443662530),(777,2535600816102142132265419658395682),(778,13577366650331427610672),(780,4464621029226359275576),(783,38689795660246588066226193),(784,74962256289163979581489208),(785,15033172031),(786,4722911475605067776056),(787,810742502202146832),(788,72543149920053637432410174),(790,72543149920036594397986849),(793,126452226637885),(794,1135039059909247105),(795,1085491219214647472),(799,16712081577),(804,279805581928444819058503049233),(813,544988887064903742),(815,76473450479738444486033577),(820,125356943507627),(848,1008905284121591904),(850,79173830582305),(851,16644096120),(853,1026944424126046402),(855,1121521666642092226),(857,3416427),(858,1117021362126258219),(861,83572548182049),(863,819754099772031030),(865,11437499272096421175334),(868,1053939081573400718),(870,11811659833),(871,8633868956249298886791),(872,1035926881885814886),(873,16242229475),(875,128653129293930),(877,9150620988537844391975),(878,1026944424058831001),(879,12215238719),(882,563003285641347104),(883,93694961032858202682998803),(885,8634112112688173015079),(887,747786514375139141256332304398),(888,109412398870107956040917039),(893,15839289450),(906,1044962122310148135),(919,1053969871657287846),(920,1135039612953886928),(923,9150670557827942711496),(946,139101644275900),(949,136355549814913),(951,1135039059842154640),(953,563003285104476192),(954,11342651527),(973,8855085735304879267855),(989,8264925050529462878257),(990,125358889902274),(991,76171182099821443254075521),(994,9150621011627119288416),(995,123707272953910),(996,3449209),(997,38689426653311919024750614),(998,307042983687451524422865059874),(1000,12617900177),(1001,1053944029375701134),(1002,13872496542763753201752),(1003,15906717885),(1004,15839617219),(1005,16711549081),(1006,1085492869622939824),(1008,138554572283932),(1009,3383611),(1010,8053997654),(1011,3481959),(1012,13208332681419566997542),(1013,13208413754460270772294),(1014,71032878224385271357874344),(1015,132506252337294),(1016,1761343),(1017,8855473096552094556231),(1019,10268819591),(1020,12617883793),(1021,1753174),(1022,1080917242319331386),(1023,114363102445743),(1024,12322888959833724805134),(1025,10268778631),(1027,13208332681419566800903),(1028,139104396075234),(1029,132506990739631),(1030,1053968764360220730),(1031,1085495067505197165),(1032,132506252411087),(1033,14429659278),(1034,8634112154473641828406),(1035,38690090776630969282052128),(1036,91277847448039477437923375),(1038,12214911030),(1039,16912531580),(1040,316942875637788182250130890791),(1041,3514721),(1045,3449143),(1046,128654605861006),(1047,3416379),(1048,15033483360),(1049,1097786),(1051,16912941236),(1053,8412728724089973891266),(1055,127008023118031),(1056,1139536065151434946),(1057,1035935120370294823),(1058,3481903),(1059,13892788359),(1061,13208332681418425950255),(1062,98967590600732),(1064,1540153),(1065,8634116654778761445545),(1066,1080962878159519856),(1068,16979976365),(1069,139103523373250),(1070,9150593984536427307062),(1071,316941969755201819257287737366),(1072,11812544665),(1073,3416445),(1074,96768768655505),(1075,15772180654),(1077,113811266068650),(1078,963869287847886934),(1079,132506923409578),(1080,16980418748),(1081,1135006073687965820),(1082,118759605084296),(1084,9187505493131415617730),(1085,2213875031463086571542),(1086,9298172437973059895374),(1087,138555109933185),(1088,136355549806721),(1089,1117015865105063990),(1090,16980517037),(1091,1135039057694302232),(1094,9298244509318174744777),(1096,13208413754460270542886),(1098,13825523790),(1100,1117019166458519654),(1101,9150670557827942449320),(1102,16175136941),(1103,16980025497),(1104,1507377),(1105,1103485275215413400),(1109,127007553347719),(1112,2973999),(1113,1116994424628682904),(1115,96768768688143),(1117,3449203),(1119,127008626122806),(1120,1482928),(1121,76171219020309195453202601),(1130,138551150190764),(1133,108203104088588605979025455),(1138,3481963),(1143,1139543208688476329),(1144,3416435),(1145,123157047533664),(1147,13872496542763753201720),(1149,13651108582383788974135),(1151,91277847263391892178780174),(1153,138554639843497),(1155,826987471372606326464984858671),(1157,11208343687),(1162,977398780709625990),(1163,247607957310063223079140941863),(1165,1085497268072218825),(1170,15101264077),(1174,1507501),(1181,931005871798895127404382470200),(1183,139103456174248),(1187,693282995252667918627511648273),(1188,132506990739625),(1189,12617908281),(1190,8412728726838417309849),(1194,1139544862251368629),(1196,12349415569),(1202,2535581007851665260734022372622370),(1207,7674764365755724210318),(1208,1441849),(1211,1585329197751590944),(1212,101716369547318),(1213,15101239504),(1215,8855364976073895190575),(1216,132506252288153),(1220,100949106403997718168330257),(1225,1139543212648358057),(1226,15975159617400802197518),(1227,16174776465),(1229,106664373108870),(1230,132506990485680),(1231,132506722107537),(1232,499769),(1233,13893132463),(1236,15772434606),(1237,1139547061408850093),(1238,7505115550093248009750285254524978),(1239,16174743697),(1240,9150512885652569923662),(1241,15771975789),(1243,1116976276981882938),(1244,6641602578040524382241),(1246,10268893238),(1248,8486511180284925698087),(1251,111225898279992691517685777),(1252,1085496717980573866),(1255,16979959953),(1257,98967590600762),(1258,16711491729),(1259,11745280135),(1260,11745304711),(1261,927825092632231969),(1262,8412526042313250930856),(1263,1097791),(1264,139103992914090),(1265,128655277023401),(1268,83571877093409),(1274,100067303350335),(1275,819754099772031039),(1279,1026919682631073959),(1283,74962293182682366792278184),(1287,15100223569),(1288,96768768532615),(1292,1139544862318485692),(1294,13355929156955920621615),(1297,16711647385),(1298,1116976276444995642),(1299,1117015863091470423),(1300,136351187124344),(1301,1117015867252736089),(1305,1080981022584717456),(1306,7896134288640320413774),(1309,139100570378413),(1311,8855364996965891448886),(1312,819754100107386934),(1313,8412728725739174199490),(1314,4624946526731039330177480918401192),(1315,1026944424662982850),(1317,100065827020854),(1319,10268844167),(1320,819708462119526425),(1322,15772434479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb416d84b707a5 0x340ef84cb099a 0x5cc0a480730496 0xa340958010851b) (w 0xa7c09e84888257 0xe8c42d81670826 0x14041e9413d801a 0xf4a146c073001a)) (q (w 0xa342438167068e 0x92c00684cd0996 0x59e0e4810100e6 0x454121818b0579) (w 0x26741ff88990eca 0x34441894906a6 0xa360e480730496 0xaf4195813d1131))) (q (q (w 0x10fc3eb82610426 0x34441816f051a 0x72408080730496 0x4ac0b383d70022) (w 0x77c0a48173059e 0x724132412b82ca 0x110c0288320827b 0x454125850b0132)) (q (w 0x12120b3c00d1106 0x12d424f41738392 0x122420d80d1051b 0x72408080730496) (w 0xa340b340d187d6 0x1cc0ef816501a2 0x173c0a481010256 0x4f412182bd07d6)))) (q (q (q (w 0x2262068c14900e6 0x52403980d10996 0x140c38a82e881a3 0x99c0a582d882cf) (w 0x59c02480510886 0x226420a802d05ea 0x16b4472842d0792 0xaf40ec823b0b12)) (q (w 0x3403988830486 0x10b2016c1c901fa 0x4541e481911162 0xb409e414b8a16) (w 0x10fc068801107ae 0x5bc095816502e6 0x92c3b2402d8292 0x4f603980d18556))) (q (q (w 0xaf410981d905a1 0x2264397810b04c2 0xaac00688830296 0x5bc0b2813d056a) (w 0x59e0a4802d00e6 0x226408a856b1001 0x44266800b0996 0x220c285858f02ce)) (q (w 0x4ac0b282f5001a 0xb6a0b3c14900e6 0x59c16981c3093a 0xb403982ab0496) (w 0xb409e82bf0292 0x12dc24f413d8292 0x24c1ff831105b6 0x159c2ee84cd0016))))) (q (q (q (q (w 0x4540a581910022 0x59428585cf1132 0x220c0b7812b03be 0x524039802d001a) (w 0x764120414b827a 0x20bc26582bd0022 0x12240d0818d0aca 0x220c0b2850b0826)) (q (w 0x4f40a48073001a 0x92c42d414b8296 0x9140a5814900e6 0x72c221413d827a) (w 0x172a0a5c05104ca 0x70c16d824b1236 0x180415e416780e6 0x22641e485070942))) (q (q (w 0x34441816f02ce 0x164c00881650342 0x4f421f81c305b6 0xb4155812b0296) (w 0xaf20b3c14900e6 0x12840b9c49503b2 0xbd417384270a0e 0x23c42c9801102ce)) (q (w 0x70c0c682db0aca 0x5bc0b2850b0342 0x4f421f800d1106 0x4ac01682ab0296) (w 0x10fc169814900e6 0xb4155814b027a 0x4ac0a480730496 0x42016c1490742)))) (q (q (q (w 0x146c38b412b8996 0x144c3d3413d8e42 0x131c06541498f5a 0x215428d86a082cf) (w 0x9860e081c70483 0x98613085370481 0x1e7a146c1d90575 0x1d7214fc77b0a36)) (q (w 0xa7a157c7530a36 0x4f415dc28d098a 0xee400881a102ca 0x5e413283a1005a) (w 0x5e41d0813682f3 0xce20bcc02d001a 0x6ac10186f900a2 0x1c1c37983270c82))) (q (q (w 0x1c0437b81370e0a 0x5e4121802d001a 0x68c10a87cc826f 0xa342078431085a) (w 0x194c262829f0792 0x594363878d0e82 0x4c40b784d9005a 0x146c3dd82ba8263)) (q (w 0xb40b281850262 0x684430413182de 0xb40b2829f051a 0x4c408d84c502de) (w 0x76411d858911ca 0x441d0813d0482 0x13cc01681650986 0x5e412982550486)))))) (q (q (q (q (q (w 0xb41304131826e 0x4c40bc825304aa 0xa34238818a827b 0x1c4439d818b822a) (w 0xb40b287430e7e 0x1c6c0c587888347 0x68c193878b0f1e 0x5e4121802d02ca)) (q (w 0x131409e8131026e 0x12dc4aa4131866a 0x4c40168408826f 0x4420782f88263) (w 0x9c06584c3098a 0x4c40a482790442 0x6ac08b802d0e82 0x9e016821300d2))) (q (q (w 0x4c40fe81b30f7d 0x131417c413d805a 0x1440b3800b03ba 0xf1417a86ab07e6) (w 0x8840068027027a 0x41406581fd0366 0x1dbc01681310c6a 0x4c40348185005a)) (q (w 0x40408284ec804f 0x32c357813d820e 0x4c401681b303fa 0x130c26281fa8293) (w 0x32c31a814902cb 0x526016813103fa 0x8d40c0831f0421 0x52449687f90382)))) (q (q (q (w 0x6cc0138217027a 0x4c401681fd0196 0x32c013821713aa 0x1c9a013c02d0262) (w 0x219a016c7210a26 0x4f2098c027030a 0x93404741498742 0x1694016854d0012)) (q (w 0x1d043d985b1034e 0x192440081dd0d8e 0xbd441d83f300a2 0xe441538879042e) (w 0x149c1cf839d0fc2 0x9e417c84c70016 0x13140a483a10442 0xb60978131001a))) (q (q (w 0xb4098866f0185 0x18e43248666825f 0xc9c101867105ea 0x19d444384c50a6a) (w 0x198404a800b025e 0x34098802d0cde 0x10a411b892c805b 0xa3c176412f801a)) (q (w 0xf1c24b83f503ae 0x132c3f2829b093e 0x7dc24981d90022 0x73c109821b04c6) (w 0x41c2858209040e 0xb40f582a30372 0xac2098c5dd1056 0x134406581b90326))))) (q (q (q (q (w 0x159c098809f0016 0x7ac1518107001a 0x1fbc0eb4131805a 0x4c40c7804900a2) (w 0x23040d081cb0416 0xe8401680cb0a16 0x145c0bd87428263 0x526212874b0372)) (q (w 0x25ec48d84d10735 0x52425f802d078a 0xa6c083802d004e 0x59e01681eb022a) (w 0x5e60eb887d05dd 0x5ee0e583290c6d 0x5240bc80510416 0x1240138469005a))) (q (q (w 0x11ec23e863682f3 0xf1415b853c8303 0xff426888c108fe 0x7ac0ec84928317) (w 0x5a417d80908327 0x374020808f00e2 0x150c2a5818d0d3e 0x15e42bd8539108a)) (q (w 0x14b410283370662 0x82c0eb809f0326 0xc4c0d0836b0016 0xf144bd8a43133e) (w 0x524006850b0c6e 0x7ac01381e5020e 0x1e643a6802d0546 0x11fc46040418022)))) (q (q (q (w 0x62c219804100e3 0x115c0bc84cb0302 0x524288821b02ce 0xa8c01380e50216) (w 0x45414d8113021a 0xe84016813103d6 0x1a7427b808e8083 0x15d42a588f1092a)) (q (w 0x27c0c982050af6 0x290c4cf800b0416 0x7ac083800d0a16 0x1c43ca87490f72) (w 0x8f43f1854682cf 0x1a741218493011e 0xf0c4cf820b04c6 0xb43ca87490546))) (q (q (w 0x23c03883c4811f 0xf1c0b3821303fe 0x39408581490316 0xa6c089810d0546) (w 0x10409881eb022a 0x9c22b802d0742 0xb401381490302 0x7ac08a829b0256)) (q (w 0x1061d0802d0262 0x9c0c281610871 0xb43b580410206 0xe8449684288083) (w 0xb40068041046e 0x4040a487dc8083 0xb406581c9004e 0x197a016c3a10082))))))) (q (q (q (q (q (q (w 0x61c4204041850e 0x1dac0a4802d1302 0x5240414071804e 0x23e016876b004e) (w 0x23c098c10503a9 0x1ec3ed407180e2 0x1c411a83951446 0x8bc120402d805a)) (q (w 0x295401340718466 0x131426186d300f7 0x22044c980d0811f 0xb4047887f004e) (w 0x15b42ac818c81a3 0x52c0d0850b0c0a 0x34420984bb059e 0xb6c2c983470496))) (q (q (w 0x1154438823f0386 0x9c4c982ab1432 0xb4047888110fe 0x340b9888281a3) (w 0x164c0088a190942 0x21c411f81c305b6 0x21fc22a89930556 0xb40478881004e)) (q (w 0xf1c40440d181a2 0x2204013887f01a2 0x49a068c02d011e 0x24fc0e483e30496) (w 0x23c43f807b1102 0x164c1714149805a 0xf8c3698149047e 0x21fc22a80d100f6)))) (q (q (q (w 0x9c016808f1102 0x6f412582d2804f 0x142c01380131102 0x1ac36780ec805b) (w 0x6f405e823f0496 0x9c009802d08c2 0xb61d088810a16 0x4a035c073044d)) (q (w 0x1ee285802710b2 0xccc03d82270481 0x1cc28580270026 0x10f203dc3a1005a) (w 0xccc117820f0bb6 0x142c0138013005a 0xb6131807b10e2 0x1ec016815f13c1))) (q (q (w 0xb628580270026 0x1ee01681270811 0xe8403d810105b5 0x1ee016825304aa) (w 0x95403983a100e1 0x1ea038c267005a 0x1c401685050fb2 0x1ee24d801080e3)) (q (w 0x902047c8610235 0x3460de81b50742 0x142c013801300e2 0x1c6016825304aa) (w 0x142c01380d10025 0x346016825304aa 0xb4155814d0949 0x9c00983a11102))))) (q (q (q (q (w 0x49e263811b8a16 0x10c443582cb055d 0x181c28e815b02c6 0x157c072821507c2) (w 0x201c19b809f10f6 0x9c404781270016 0x239441588bb0932 0xa942c485870fce)) (q (w 0x136412184f3001a 0xa7c1e481d901a2 0x142c0138013098a 0x904261801102de) (w 0x46c1d0807304aa 0x1c6038802d04a6 0x23e00680730971 0x6d40478537052d))) (q (q (w 0x4c00680710d7e 0x94c12a850b004e 0xa744e94071805a 0x9c009825304aa) (w 0x23e01680710a16 0x6d404788ef09a5 0x954129807113a6 0x142c0138013005a)) (q (w 0x1c6006834c805b 0x9c00981bd10c2 0x23e01680cb0a16 0x32c0de88c1025d) (w 0x142c0138013005a 0x6e40988083011e 0x23e016887f0196 0x18d435780cb82ca)))) (q (q (q (w 0x6bc0fe81b3027a 0x9c00981bd036a 0x346047802d0a16 0x142c013819b0025) (w 0x46c03180f88237 0x4c0d982670c6a 0x344016850b004e 0x13a4208801e8237)) (q (w 0x3413382650c7e 0x46c06880bd011e 0x34628580270026 0x18d413381b50195) (w 0x142c013801302ea 0xde401681fd01a2 0x344047802d027a 0x9940ba84e88197))) (q (q (w 0x2f4068808f04ce 0x142c0138013037a 0x18d2065c0cb0237 0x46c132826702ea) (w 0x1aba068c0d1005a 0x32c0fe813d0366 0x4c06881bd011e 0x9e016850b004e)) (q (w 0x2592016c3030c91 0x6ec3ed408f8432 0x34459834a8197 0x7640c4820081a3) (w 0x46e013825d0162 0x49e12480510bf5 0x46a097c79b0eb9 0x46e02480db012e)))))) (q (q (q (q (q (w 0x42098c4cf0021 0x127c008413d896e 0x52e24683d68293 0x420afc027077d) (w 0x9c2724165896a 0x5be013847682cf 0x13fa0b9c02709f1 0x9c23a4179804e)) (q (w 0x61e01384fa8303 0x13f20c5c027076d 0x12340f14193804e 0x69e01384788347) (w 0x217a0d9c48d0da5 0x9c1f641b9804e 0x75601384448383 0x11620ebc0270895))) (q (q (w 0x9c22f41dd804e 0x796013848a83c7 0x129a0f5c027091d 0x9c26041fb804e) (w 0x7fe01384e683fb 0x1432100c0270a11 0x9c11c4205804e 0x846013850e8417)) (q (w 0x271a099c48d0265 0x9c2a44215804e 0x836246820c842f 0x16f210cc0270ae5) (w 0x9c2f24221804e 0x8e601385de844f 0xeb211fc0270b41 0x9c2f64241804e)))) (q (q (q (w 0x92e013893a8493 0x187a12ec0270b91 0x12344d54261804e 0xa1e013862084f3) (w 0x1892146c48d1359 0x9c2e64297804e 0xa7e01386288537 0x1bba096c0270259)) (q (w 0x118c00842a3804e 0x2c601380b08557 0x222157c0270f95 0x9c1dd4089804e) (w 0x22e013808a856f 0xe3215dc0270bf9 0x9c1de42bd804e 0xb3e25e8010857f))) (q (q (w 0x212029c02700a5 0x9c4104085804e 0x3a601380e885a3 0x3a169c027102d) (w 0x9c26e400f804e 0x4609b8010804f 0x5e209bc0fd1185 0x100401542db887e)) (q (w 0x1c7446d86f28057 0x7438942e38e3e 0xaf200ec7210e2e 0x12840f142e783b2) (w 0xe8437e42ab8556 0xbb606f86e485d3 0x19843208a4f1039 0xbe606f82ef81c2))))) (q (q (q (q (w 0x14ec341836b0382 0x1c0435742fb85d2 0xbbc37243098dee 0xdac18486fd05da) (w 0x14ec17d870d0d06 0x98c121858c85db 0xfdc0ee82130c3a 0xbec38682ed0e16)) (q (w 0x2192176c36b0a76 0xba2091c123036e 0x29020dbc66114a2 0x25e4133826304a6) (w 0x38417442ef939e 0x1a0c0db82ef0c82 0xba61e38148836f 0xbbe34182f90df9))) (q (q (w 0xbbc37b87010685 0xbee1cf82ee85f3 0x1bdc380831f10f1 0xda184c2fb05de) (w 0x8dc293839d064a 0x99c46083091166 0xbe417786f70e02 0x15c40e42f985f6)) (q (w 0x5f4162807f0613 0x1c0429382a7064a 0xbe417d82ef0dee 0xe403c87f680ff) (w 0x8d41e288750582 0x36a01cc40b072a 0x190406e8661137a 0x1b720bec68300fe)))) (q (q (q (w 0x37433086f70e02 0x1a0c177807f0c82 0x149c52580768583 0x150403c8875045a) (w 0xb043de817d05de 0x37433087010dee 0x1de341807f0c82 0x62a03cc1a50a51)) (q (w 0x14411c407f85ea 0x62e40c877a82fb 0x1c5a0d2c0290e39 0x84c0ea424f849e) (w 0xb1612982630583 0x18b2177c00d036e 0x26e401b830f0132 0x1a1401481d905de))) (q (q (w 0x6dc00c821f013e 0x37c3448693001a 0x16d204cc2830502 0x273c04c821f85fa) (w 0x1a4c344885b01be 0xb04133409981be 0xb143504283838e 0x1c5c01481d90506)) (q (w 0x340db8019013e 0xa0e1d08099139e 0xa0c160c2fd1061 0x1fa04cc3a10132) (w 0x14dc01b88231456 0xa944dc858b038e 0x340db824304a6 0x28ac237829e806f)))))))) (q (q (q (q (q (q (q (w 0x16ec0ea822f012e 0x98c4cb81c70426 0xdc2bf866b04ca 0x198c0ec83a3074a) (w 0x264332866b026a 0xe8400681b7139e 0x19ac06e868e806f 0xdc03fc6bb0c96)) (q (w 0xc13140378742 0x1df410c82790486 0x1b8405582e7071e 0x20c44ec80a50066) (w 0x1ccc1d1885b074a 0xdc38b81d90ef2 0x213204cc00d036e 0x1a9210cc62701c2))) (q (q (w 0x95412982190062 0xc604c803704c6 0xa0e34280e10c85 0xaf434b80e10ca1) (w 0x9e42b4828303b2 0x8d4116821910b2 0x6dc04c80310462 0xc61d08037001a)) (q (w 0x101a04cc2530d41 0x1c5c32186630946 0x1c9439386850e26 0x8062518200836f) (w 0x1bf438b809f0abd 0xbbe45d81ea858b 0xb6402382810281 0xc640ce804f0076)))) (q (q (q (w 0x93c180815e8077 0xa432183550e2e 0x94c0b681f8808f 0x67c0ca83fd0866) (w 0x23406d8a110252 0x27d441981a3036e 0x151414784a1017e 0x17440dc83df07fe)) (q (w 0x93c0238301006a 0xd5416e871b0c86 0x198c10d809f144a 0xa438b86f30e4a) (w 0x174091803a806b 0x11340b9403b8376 0x9442a288630122 0x183c19886170c1a))) (q (q (w 0x1c9c25182010a56 0x1c6439083a10d0a 0x27c51286a90e1e 0x1c94331821b0ff6) (w 0x11e01486430de6 0x11c0de81ad0699 0x1c6c3fd803b006a 0x20ca01ac0290e22)) (q (w 0x131401a803b93b2 0x20da023c0290ad2 0x752027c26303ee 0xcd4109871b03b2) (w 0x13c411a866f013e 0x2c046c3e907ca 0x2462648701098e 0x414080810713ed))))) (q (q (q (q (w 0x2462648091017f 0xabc3ab83c30445 0xdac1ca866f013e 0x2c38080bf0122) (w 0x131426384c90da2 0x4140808285020e 0x1a4c021871a8123 0x40443980910f2e)) (q (w 0x1c6a0a0c107020a 0x4144398693049a 0x4a0b6c1070202 0x10bc2b44173885e) (w 0x6f417a864d0eae 0x1cdc05e83290966 0x1b4404883e7050a 0x6560838101020a))) (q (q (w 0x11444b285d70525 0x1104309811d089e 0xf640ca878f0c32 0x4ac36887350d7a) (w 0x1c040838101020a 0x16b40f585dd0262 0x12b4257817903fe 0x1e5c0fd88630326)) (q (w 0x4742b741958122 0x193208ec7350d7a 0xbd419481bd02e6 0x12cc3ab80bd078a) (w 0xdac1b9811d0f1e 0x5b40bc8193032a 0x7fc2ee88630b5a 0x2443cb81eb03f6)))) (q (q (q (w 0x41409586d110e6 0x4c438081070202 0x214447b411d8282 0x4a098c0910f2e) (w 0x19343ab81bd02fa 0x2f419484b30342 0x1f24098878f0e6e 0x83416b81eb0486)) (q (w 0x134404e87010da2 0xa1408e876909aa 0x21cc048879707ce 0x24608381050202) (w 0x24405ec00d017d 0x293c2e140918742 0x40408389b90432 0x2fe0488779020a))) (q (q (w 0x27408ec0d30381 0x4140808107066a 0x972098c0910ef2 0xfa428381418486) (w 0x4c4006870107ce 0x232098c71b017e 0x2443bc821106d6 0x41c08284c710da)) (q (w 0x23626487010202 0x1e3c17f82230ead 0xbd40488779050a 0x131c04682f5048a) (w 0x7a4047408d898a 0xddc47b858d0ac6 0x7ec2a987c910c6 0x1cd435e820d03d6)))))) (q (q (q (q (q (w 0x414080813110e6 0x1e3c1838797020e 0x2443bc82f5048a 0x23c04e8222811f) (w 0x41408082850da2 0xbfc3ab808d020e 0x1de417a82450f1e 0x134408e408f8122)) (q (w 0x4040488779011e 0x1c040468107020a 0x168c3cb408f801a 0x23c0488779011a) (w 0x7f2046c0bd017e 0x49c4ca408f86c2 0x216a048c22703ca 0x23441d40bd811a))) (q (q (w 0x406046838a817f 0x712082c08d1299 0x2343554107811a 0x49e04689dc823b) (w 0x176a098c08d1489 0x23418a416d811a 0x5e6046852682e7 0x5c2084c08d0211)) (q (w 0x2340634171811a 0x6560468a42818f 0x27fa0cec08d0cd1 0x23410141a3811a) (w 0xe0468002835b 0x2ca0dbc08d0c21 0x23404140b3811a 0x30e04680c28107)))) (q (q (q (w 0xac20dcc08d05c9 0x2341bc41c5811a 0x7e6046832683d3 0x21e2100c08d0685) (w 0x2341ee4203811a 0x2360468a46841b 0x230443080870d41 0x76409589c08447)) (q (w 0x4c0ac8221044e 0x1df411181a1037a 0x1bf4347824d0052 0xb9c0954223801a) (w 0x89c128c9c1048b 0x6840de801302b2 0x3437e80290efa 0x94437e42818e2e))) (q (q (w 0x9460148013001a 0x1a82017c09f005d 0xbc335886101f6 0x2c19a80870f06) (w 0x1bf40148733013a 0x90c0424087801a 0x1b0c366822081f7 0x23fc024808703b2)) (q (w 0x20ac009877d04a2 0xa40f2856d03d6 0x49a009c00d0dfa 0x21e460826713c6) (w 0x22740f88223046d 0x230413285570d42 0x278c0098185001a 0x99c14087170026))))) (q (q (q (q (w 0x42c18240138502 0xa40f5882b105a 0x23cc00686fd0e2e 0x98c0da80988447) (w 0x84c04cca3b04ce 0x90c01342518446 0x84c13382630342 0x7742f8861d004f)) (q (w 0x9443c2877f04b6 0x188c00982230f06 0x13c41b180da8503 0x19c0fb87ff098a) (w 0x35c35082f507fe 0x6ec0d785e30302 0x99c13181a1036a 0x188c0ee85f10502))) (q (q (w 0x1e14009877f04b6 0x1df4111821304a2 0x1d609b80748303 0x9bc2b481590111) (w 0x7de387802904e6 0x16bc0a888b705d5 0x9bc13681fd0112 0x9cc47d408984e6)) (q (w 0x946177822384e2 0x96e38780290256 0x1cb4138826d011d 0x36c031826a811f) (w 0x23e04e808f012e 0x1814297815d0879 0x6cc38781d90446 0x7fa047c25b011e)))) (q (q (q (w 0x4541fa815d8fce 0x9cc136808f0db2 0x1c3a047c25b0e72 0x222047c08f0052) (w 0x1cf40de870f0052 0x10fc4054089811e 0x23941f7842b07fe 0xd540f581ff0bba)) (q (w 0x9cc137826d0112 0x96c39c808f0e7a 0x226047873d03ee 0xcd439c87eb0e91) (w 0x574139826d0256 0x7de0148250811f 0x1d040fb8029011d 0x1bd2044c70f0112))) (q (q (w 0x162044c089001a 0x5d40b640598362 0x5b607e87ec811f 0x27da0d8c4b10949) (w 0x22144608267029a 0xd320a6c00d037a 0x7de0de800d0186 0x22720ffc0fd04ad)) (q (w 0x7fc4fb823703e2 0x6f413288c104ce 0x1b7c0d8814d001a 0x6d44fb414d801a) (w 0x98c13382530363 0x7a20f8ca3b001a 0x6cc21e82b904a6 0x343f88399008e))))))) (q (q (q (q (q (q (w 0x86c04f826883ff 0x6d4430866302a6 0x9e402389f7034a 0x1b7c1cc800b0e4a) (w 0x1fc4379814d0e42 0x11e0ff800d0052 0x1b7c0b6853713ed 0x11740d841b5801a)) (q (w 0x11c26281b3036a 0x11e00686df03fe 0x3436f81af0361 0x14dc42c89f68363) (w 0x6d60d8800d0dbe 0x3f451d84b1046d 0x214c0d240fd801a 0x54c10d809f04d2))) (q (q (w 0x3f44fb88610cc6 0x2c0d881b50e4a 0x1bcc0a687210dbe 0x11c00680290fe2) (w 0x3f4023853281fb 0x3436f81f1029a 0x11c2548726808f 0xa439083550606)) (q (w 0x119c21a40fd829a 0x1c7c26281b308b6 0x6bc0dd864301fa 0x98c13382430342) (w 0xa4023814d0dbe 0xd436f4047801a 0x1c840a982690e3a 0x27c392821b029a)))) (q (q (q (w 0x1bcc3f8800b0cc6 0x20b201ac029001a 0xa441989f50252 0x1c7401a80fd8dbe) (w 0x1c940a9821b04d2 0x27c0a68721008e 0x1bcc3f8800b0cc6 0x1c72023c00d0052)) (q (w 0x1c940a9826901fa 0x198c04f814d0e42 0x3437987f10016 0x3f601480470426) (w 0x27d4419890b032d 0x6c44fb826502ea 0x1b7c07e822f0466 0x3f6023800d0052))) (q (q (w 0x8cc0d8816d13ed 0x3f401a84c5045e 0xec00686df008e 0xd600680290dbe) (w 0x54c134403b8256 0x25c057821b0016 0x1c844ec80db0cc6 0xec38e86f3029a)) (q (w 0xa401a83350e4a 0x3436f89df00c6 0xd620081668053 0x39407587e90d81) (w 0xa40ae83f08077 0x18e01481e4808f 0x8ea07ec37102bd 0x45401741298486))))) (q (q (q (q (w 0xa40c7414d8052 0x57e014818c82bb 0x81a0b3c0290321 0xa4104418d8052) (w 0x64601481c0831f 0x7520cbc02907ed 0xa40eb41a58052 0x6d601481dc8363)) (q (w 0xeba0e0c02903c5 0xa40f541d58052 0x77601481fa83af 0x14820f1c02903f9) (w 0x22400041e58112 0x7ae044851c8003 0x25920f8c0890541 0x2242b741fb8112))) (q (q (w 0x7fe014821083fb 0x14c2087c089021d 0xa410b42078052 0x84601485808413) (w 0x89a10bc089122d 0xa430c42238052 0x8be0148260844f 0xa5a119c0890809)) (q (w 0xa414f423b8052 0x96e014865a84a3 0xa22130c029088d 0xa415742698052) (w 0x9b6014877284d7 0x22a0bfc02902fd 0xa415d408b8052 0x9c601482be84df)))) (q (q (q (w 0xb42139c0290dcd 0xa401e42818112 0x22401480e8807b 0x4ee014813a81d3) (w 0x3e0448029001d 0x12a044c02905a5 0xa4048404b8052 0x10e01480428123)) (q (w 0xaaa00ec0290039 0xa401742858052 0xbe0068a408053 0xa8a035c25300d5) (w 0x4dc48142898ada 0xa4e126823e851f 0x107208ec11d0789 0x9c40d281e30922))) (q (q (w 0x1ba14bc21b013e 0x38c338406f8596 0x86c33340e38c9e 0x7ac291429f8ec2) (w 0xa8648581a883d7 0x2182155c05d0aa1 0x54405842af8392 0xe84149881e8563)) (q (w 0x9342da42938b6a 0x54414942bb847e 0x4f40ce42939066 0x3440e80b10292) (w 0x8fc1028243039e 0x54441982930756 0x3bc13e827f01e6 0x19d43f9816a81df)))))) (q (q (q (q (q (w 0x37c10f86ba827b 0x1b0c05c818e839f 0xc2c2b440b983b2 0x9744d081a4831f) (w 0x45405c420583b2 0x73c09a40b98afa 0x25433541358766 0x374160864a812b)) (q (w 0x73e09a80950d1e 0x18a0b9c17302e1 0x274268859b0172 0x25400680771066) (w 0x1a1205cc2fd026a 0xb1a10fc64301ba 0xe0c0db81c9107e 0xc5c40886370702))) (q (q (w 0x194c06e8698836f 0x3d4113864e847f 0xdac1c1883f0cae 0xdfc08e40f5878a) (w 0x3d607a80bf817e 0x1a54113c21b044d 0xdac1c1883f0d3a 0x3d406e80bf078a)) (q (w 0x3403b81b7047e 0x2e40e78135012a 0xf40958694817f 0x1440d5869f0472) (w 0x1a2c04e8031098e 0x2e400680770c76 0x10c32b40bf817e 0x27401884c70cb2)))) (q (q (q (w 0x2e410f80bf01ba 0x71205fc135012a 0x2fc11f808d124a 0x2e40e78135012a) (w 0x191406e8688811b 0x4d404a808d017f 0x37434f408d8172 0xc5c16a40b98cb2)) (q (w 0x195a07ac2dd036e 0x66a06ec69d01ba 0x1407781bb00ba 0x4d404a80bf036f) (w 0xf205fc08d0ad2 0x1c40de823f0086 0xdc05c84c701ba 0x2342b4821f013a))) (q (q (w 0x66a04ac135012a 0x1740b988d502ea 0x25418587d10376 0x73c0468569017e) (w 0x6ec2638070811b 0x1a7c01e8698812b 0xc6018809c807b 0x13440d082390b35)) (q (w 0x27412e824304ca 0x33c17e85691066 0x2a400680770062 0xc604688130092) (w 0x3141c4880300b5 0x230413181f50192 0x8b407f80a91026 0xa24031405b811a))))) (q (q (q (q (w 0x6840d7843d0ad2 0x2e60068265033a 0x20cc0ec824d07a1 0x8d4353881f0b6a) (w 0xc404e805b106e 0x2fe046800d00ee 0x60c44d825d0495 0x2e4109824304be)) (q (w 0x13441ea81b50c16 0x97205cc0490946 0x2e4392869d049a 0xe141a440b9906e) (w 0x1e14070869e818b 0x31417e80310cb2 0x16c40980bf002e 0x67200bc08d0152))) (q (q (w 0x2e400140c58452 0x204c41b8231046a 0x27402d80bf002e 0x3403b808d0062) (w 0xc61188958802f 0x194406f86d70ce5 0x171a02dc69701c2 0x236157889f110a)) (q (w 0xc043ad88470b71 0x1b5c328805b03fe 0x121c17a826c8173 0x230413285c70306) (w 0x2343d682af00b6 0x2940a78482817f 0x32406682f5087e 0x1a5c0fa826d0536)))) (q (q (q (w 0x70c2e3822d04c6 0xabc36b805b017e 0x6d430e808d0f5a 0x2340a387a6811b) (w 0x6d405c85c506d6 0x1c7c36b865100b6 0x2e60658568811b 0x170417a860906c9)) (q (w 0x1c1402d81e303fe 0x784006876d0ce6 0x2fe1d9808d098e 0x27c13584c50f39) (w 0x1c141d9876d03c2 0x1d6c0468673001a 0x64205fc4c7017e 0x2fc3d5837b00b6))) (q (q (w 0x5b202dc08d0ce6 0x1c4a046c00d035e 0x10f205fc72112ee 0x3940b340c981de) (w 0x3c400e40cb81ce 0x25dc15b8760819b 0xf3c00085d6819f 0x1c9415b87168003)) (q (w 0xadc06787b081bb 0x554224842c819f 0x2f615980bc81cb 0x5e2073c7fd0e25) (w 0x6042b440ff854e 0x51e17a81fe826b 0x26a0a7c39302f1 0x2b43d5409b82ea))))))))) (q (q (q (q (q (q (q (q (w 0x5561a88760815b 0x1c441cf81b90239 0x5b614b866282cf 0x3fc0b9c39102f1) (w 0x16e02d877c8307 0x4540d0894b0319 0x47c368419d9032 0x73e08f85f4835f)) (q (w 0x882000c0eb0001 0xd2075c1d3048e 0x1d643b0829f02aa 0x1406440358eba) (w 0xdac07f86428193 0x47416481b882ab 0x198c01487248373 0x6ec03841d3822a))) (q (q (w 0x1cc20f0c2010306 0x30c1d0853d0586 0xc5c04180f5023a 0x7d60e5807081eb) (w 0x1c8433182270e49 0xbdc364421f8e3a 0xa2a030c0610376 0x11bc02f82f3004a)) (q (w 0x89e0ab80b08443 0x29417e821d0321 0x228a114c7171066 0x994131819d028a) (w 0x21412181490ff2 0x342e7822905ce 0x16c031857d0ada 0x11bc04b80610ad2)))) (q (q (q (w 0x8740a3414583be 0x20cc05282fd1156 0x51409582e70e2e 0x16c030856908de) (w 0x2940d440618442 0x15a42d985e706ce 0xd9c179414585ba 0x3cc42385d900ca)) (q (w 0x340a281851352 0x19c150882c828b 0x3f417a82f080cf 0x2bc33180fd8ff6) (w 0x211c2ec8065004a 0xb3c14241479066 0x84c40c87a3013a 0x90c13282630342))) (q (q (w 0x78c4118147010a 0x19c2b480630ada 0x67609581df028a 0x1c5c00980450315) (w 0x78c4118146808b 0x15a402d82e70e2e 0x6720a3c14500ce 0x51c0a2805b066a)) (q (w 0x15a40a3812b008a 0x15b40a2805b00ce 0x212a030c06100c6 0x504131400f801e) (w 0x212a0a3c6c30426 0x62e406871d0c12 0x1162b4804500b5 0x88c0d080fb04c9))))) (q (q (q (q (w 0x3f433040fb82b2 0x17640328025015e 0x3437e881d108e 0x9603081e31046) (w 0x2fa030c9770e41 0x35a032c1e31046 0x2be137820902ee 0x22542d980a51361)) (q (w 0x4e609c8a2881fb 0x16a44eb89770b49 0x78c41180fd06f6 0x266a07ec139030a) (w 0x7fc06b805d05fa 0x225207ec2b901fa 0x6762d98a35014a 0x6a62d289d90ce9))) (q (q (w 0x6141b8819d12ee 0x1344ea8108833b 0x6740ff80d700ba 0x216407e84c70ff6) (w 0x940f18823001a 0x17ec4bb83b0809b 0x1940a3804d0ad2 0x78c03188230afa)) (q (w 0x20c2026c025001a 0x84c0d2809713ae 0x51c4e085690132 0x1c5c0ec80630afa) (w 0xa2a026c00d009a 0x764094406589de 0xae405f80fd83d2 0x3421e815100ca)))) (q (q (q (w 0x14bc0f188230366 0x1e920cec02500c6 0x4542fd83b10276 0x6742b480bf028e) (w 0x15f40f18823001a 0x136012804d00c6 0xae40a8812903d1 0x27042b48065087a)) (q (w 0x15f40d9800d028e 0x1c5c0ec80630a5e 0x6f4166404d809a 0x20244d480bf811a) (w 0x582026c04d0366 0x72062c0c50206 0x2764353401d936e 0x35c0ff80891456))) (q (q (w 0x208c06741038556 0x4a63fd80cf83c6 0x5ba09dc9d71065 0x15c08b81619366) (w 0x20ca0cec0db1066 0x131409441a5814a 0x4a6012804d09a2 0x31445080d702c1)) (q (w 0x1a8408f80310462 0x1fec0d8866b113e 0x1e0c3bf84d104f2 0x82c2f881d9098a) (w 0x2ec34741618e2e 0x1dfc0ec81610f0a 0x13401281290e2e 0x83c1c38a188253)))))) (q (q (q (q (q (w 0x22144c98809127e 0x208c06e87fa83ff 0xdbc35340dd83c6 0x1c2110c191043b) (w 0x88e12081cb149e 0x1fec0f188230442 0x7fc26884c5004a 0x8f2114c04d0252)) (q (w 0x18c297868f049a 0x1e1438b823183b2 0x13409481ff0452 0x45409d8568809b) (w 0x1c9400e802b0152 0x15a200ec71d0e42 0x177400e82e7015e 0x94026805b03ae))) (q (q (w 0x15a200ec00d0572 0x208c030402b85ce 0x131c00e406183c6 0x21640a08344803b) (w 0x12ac0ad81ea815f 0x2bc3b1836901ca 0x125424c84a1066e 0xf2408881190ad2)) (q (w 0x1ac40ec82e7028e 0x15f438987590eaa 0x1acc0eb88bb00c6 0x25da088c7fb03ba) (w 0x6a208cc1e31046 0x15a408c87f306ca 0x1fec088806105ce 0x78c2e0805b003a)))) (q (q (q (w 0x287200ec04d004a 0x27040ac86f1001e 0x6043bd81f30ad2 0x1ddc38b86b90efe) (w 0x75c2ee805b001a 0x13400e81dd0d66 0x7626880cc801f 0x40a030c4d1001d)) (q (w 0xb9c0a385690216 0x16c00e80630afa 0x13401280610ff6 0x3e00784c5001e) (w 0x3c38b81810055 0x20ca007c04d00b6 0x72c407401d89de 0xc0416f86430856))) (q (q (w 0x212c1ff820905ea 0x3400e856905c6 0x77435981d70bba 0x99a015c80d0e3a) (w 0x18600681bd027e 0x1c4c009802b00b5 0x15a404b813a8057 0xac3fd82490036)) (q (w 0x16c389871d0e4a 0x6e00981e30b82 0x6f4030809b04c9 0xb9c0a385690216) (w 0x18c2be805b0036 0x230404782648037 0x1fea015c1bd00c2 0x1c4c38e8249098e))))) (q (q (q (q (w 0xb9c31f802b0ad2 0x6c31f802b0ad2 0x6f4043401b80b6 0x131426880dc810f) (w 0x5d40cc401b8036 0x42c0de808704ca 0x6c17381470ad2 0x6e02d80630afa)) (q (w 0x3e007804d004a 0x1ec0e4893f1431 0x1ee04e87fa809b 0x23e0078025019e) (w 0x15a433589d91061 0xa54049816b0137 0x1d4c3bd809d0ff6 0x33e08f8556819b))) (q (q (w 0x1dfc3c187c50199 0x75c2e085dd011e 0x23e007802503c6 0x6ba066c89f039d) (w 0x61406740dd913e 0x273c01886a0819f 0x3444f80cf0286 0x2254527876e8063)) (q (w 0xcd404740cf846a 0x23e007812b001e 0x13605e804d1011 0x208c11183350441) (w 0x2743fd833503c6 0x94007808f009a 0x40048830817b 0x454029849704e6)))) (q (q (q (w 0x19ac157802b0ad2 0x17042be85dd02d6 0x78c03181d7052a 0x1c5c3bd87530f06) (w 0xcd40958425017a 0x3c047809d0ff6 0x45407d4009804a 0x274c3688569017b)) (q (w 0x2214157889f0056 0x40c51581908207 0x4ac039805b013a 0x1c4c2fd80fa8253) (w 0x3e412b413b801a 0x265c0e5826703de 0x1fec01282230482 0x274411813f866a))) (q (q (w 0x23c009812903c6 0x189a004c00f0012 0x6fa007c257132e 0x46437c4013801a) (w 0x94047c6fd0e0e 0x26a20adc00d0012 0x6420c0c00d037e 0x1bf40c081b3117e)) (q (w 0x21740c84181801a 0x1bf40c08335013a 0x23a0c0c00d0012 0x82437e408f801a) (w 0x72c184896e8323 0x3417a83010c82 0x1bf41d28191110a 0x24047800d0df2))))))) (q (q (q (q (q (q (w 0x10c341408f804a 0xaf20c8c00d0e16 0x3ec075810f03b6 0x20542b480e500de) (w 0x18fc262802b0e06 0x774359800d0dfe 0x23c386815b0322 0x60402d86f90de6)) (q (w 0x1be00680250012 0xcd4385808900f5 0x1ee00686fd147e 0x208c04e82b70ff5) (w 0x1ec039870b03c6 0x4fa044c00d0dfa 0x22403d86fd013a 0x240f1882300de))) (q (q (w 0xe5a004c00d004a 0x9f413d83c1065e 0x9408c872a804b 0x9600487430e66) (w 0x15a4095884301f5 0x91439d406f9346 0x16c0ac812d00f7 0xbcc2b48049028a)) (q (w 0x2438882751346 0x3bc13b843c8113 0x6c004808f800a 0xeaa00dc089004a) (w 0x9400d843d0252 0x9fc13e873301de 0x6e0048277000a 0x572012c4410535)))) (q (q (q (w 0x1a5402881ab022a 0x22634586990c76 0x6f4006828f003d 0x7e0a881590ad2) (w 0x37206cc27701b1 0x1bac0a340e590b2 0x3ae031857d05ce 0x1be388806f0e7d)) (q (w 0x1c74392840105c5 0x177400680eb0e42 0x79c130410f83ae 0x466031856d01f6) (w 0x19ca094c153043d 0x6a096c7ab02d6 0x3640d6413f8742 0x8bc0aa87d481b3))) (q (q (w 0x1c4c2b484010946 0x74393871d0e4a 0x161421b401d8e42 0x194062839f032a) (w 0x100404940658366 0x1c8438e87250e26 0x3403282b882ab 0xa2a032c1b30192)) (q (w 0x56e2b480c993b2 0x17743fd812902aa 0x5ac31c418183ae 0xa5409e8401042a) (w 0x18541a081f0827b 0x934181826b0326 0x1ee434e8657013e 0x4f433c87950f62))))) (q (q (q (q (w 0xd415681a1052a 0x784064857100e2 0x17042d787fb084a 0x187430585f103c6) (w 0x19404e8181036a 0x55c0484191828a 0x11c14c897f0002 0x177420088910126)) (q (w 0x15f408a827303ae 0x28c00a404780c6 0x200411c800100da 0x4bc3298053092e) (w 0x454139875d0fe6 0xb432b40158afa 0x18c00a80470ec2 0x75c2ee81e30b5e))) (q (q (w 0x9ac0518000802b 0xdac016c053092e 0x5410080ff006a 0x6442b4811504e6) (w 0x15f43fd8425001a 0x17740da860b00c6 0x19404e818103ae 0x251c0fe4047828a)) (q (w 0x68404f827102de 0x19c412c8303055a 0x324327857100e2 0x19404e87fb03c2) (w 0x6d42f881e30a86 0x1d643d186c10f3e 0x6c02387a5028a 0xa040ae406d827e)))) (q (q (q (w 0x24e32780a700a2 0x3fe3c380630ada 0x12b40af82e10465 0xa413881d1042e) (w 0x9640d081b102d6 0x3fc10080710ce2 0x1e94319806d0ad2 0x1b043c387a30eb2)) (q (w 0x17c40c080470f3e 0x6d42e0856d0afa 0x2743fd81e300c6 0x6c09f814500ca) (w 0xc340ef81488053 0x194014827704fe 0x252014c01b027e 0x841e2406582ee))) (q (q (w 0x860548385124a 0x69c036ca0f0475 0x6d42f884010436 0x2a62c18466812b) (w 0x3fe033810f0ad1 0x1eac3d380950ce5 0x21204ac11501f6 0x2543ce87a50c66)) (q (w 0x53c09480710342 0x274033811d0ad2 0x1204353408581fe 0x6a444a85b90b36) (w 0x1774087856913b2 0x81a07fc0b503ae 0x55e200812f8606 0x207c44a85b90d4e)))))) (q (q (q (q (q (w 0x2d44ec81a9000e 0x55408a811882bf 0x75c2ee815f0ad2 0x276426d82868233) (w 0xc0c2b48027040e 0x193c0bf8441030e 0x1d643ce87a50c66 0x1fec08c879f0f46)) (q (w 0x18742f882010042 0x16e2010c085036a 0x1c40f8895025e 0x19409c84ef0802) (w 0x43c0ec8569051a 0x6d4305809d003a 0x7604281d71176 0x1ec43dc82110cad))) (q (q (w 0x6ec2b44065827a 0x6840328095025f 0xd414a812d00e2 0x170400e87fb0252) (w 0x6d430585f103c6 0x12a00ec021010a 0x77c142404b8c66 0x86c025809d04b2)) (q (w 0x1e8c3ce87a50ce2 0x76010801d0f3e 0x1104103802700d9 0x1cec3a7873f0802) (w 0x187400e87430e96 0x6c01481b50be2 0xe0c08e4021827e 0x4cc2f740278372)))) (q (q (q (w 0x80c0f4832d11aa 0x2341cf843d0202 0x5f2014c1b30306 0x12e3898643022e) (w 0x15a4032c115028e 0x9c031857d0052 0x10ea036c3350306 0x314053816f087e)) (q (w 0x17c40d980290ad2 0x9c3ac8303036a 0x1b43cf81830c9e 0x2a421d4027866a) (w 0x9dc002827d01de 0x5cc08e4027804e 0x21618180d480db 0x1c9c389871f0c86))) (q (q (w 0x4443ad40958e42 0x2004024882c814f 0x29c1cf820305ea 0x131c2b4810b0ff6) (w 0x78c2d780eb028e 0x1b404a80630afa 0x6d42f8861d0306 0x25c42af4095804e)) (q (w 0x84404f81a10153 0x1e743d2864f0ce2 0x1fec053871d0f3e 0x1b419a84c7012a) (w 0x18c2be81830072 0x2143224039804e 0x268c0db80858e56 0x1d3c39f80bd0ad2))))) (q (q (q (q (w 0xe438887430e76 0x9c0da85f10c3a 0x8600d813f0042 0x16dc083831d0e6d) (w 0x198a04ac455018e 0x1c7c1358103013e 0x53433940a78e26 0xfc33340c78f56)) (q (w 0x8ac2be87fb029a 0x21bc11c8063038a 0x1c42b480c50342 0x5140bd808303ee) (w 0x57410b81b0807f 0x7140d087fb0122 0x20c437867100e2 0x1e1c38e80c5001a))) (q (q (w 0x5ec32780510f46 0xfc031856d0eb2 0xfe0a280bf0ad2 0x2fe09f80210036) (w 0x2b410d801f0cc5 0x62406d8097031a 0x24415186b50092 0x15a403881f50342)) (q (w 0x15f42b6808303ee 0x7e00680f500c6 0x4540e980fb018d 0x7a048c0630afa) (w 0x4fc010801b017e 0x2f421e873e817f 0x1cec07780610ad2 0x31e13b80050e22)))) (q (q (q (w 0x30a05fc021017e 0x6c01080bf018e 0x2fe0b687248043 0x31417a80a50339) (w 0x324106828b0ad2 0x54c05f40c78e42 0xe7c3fd80c7017f 0x2aa063c1b50be2)) (q (w 0x28cc19680a50066 0x804082820d0516 0x6c4021867a8067 0x2ec3dc40ab83b2) (w 0x31c0ec80ab0f62 0xe7c019803d0ff6 0x51409584d10742 0x2ae05f87fa8067))) (q (q (w 0x15a205dc1210ad1 0x1742b440bf837a 0x31e0c281cc80bb 0x15a2064c5e70ad1) (w 0x27642b440d59336 0x4063e9856881d7 0x15a2081c19b0ad1 0x49c2b441058332)) (q (w 0x4460c28130820f 0x15a208bc8590ad1 0x1f442b44121824a 0x4260848568824b) (w 0x15a208fc11f0ad1 0xbdc2b44127837e 0x4c60c28142825b 0x15a2091c1230ad1)))))))) (q (q (q (q (q (q (w 0x2642b44133833e 0x16602c85688133 0x15a209cc1f70ad1 0x2342b4413d8a7e) (w 0x4fe0db8568811b 0x15a2009c0130ad1 0x61406240cd819a 0x1160c28044818b)) (q (w 0x15a2067c185019d 0xaac2b4406180c2 0x19e03385688287 0x15a20a6c1a90ad1) (w 0xac2b440af815e 0x37606e85688057 0x15a2072c0e50ad1 0xa742b440298052))) (q (q (w 0x21e043856882a7 0x62077c00501dd 0x95410c4019802e 0x57644f826510c2) (w 0x3b405d8253020d 0x2ee0a18125025e 0x35413580a5144d 0x200402480db012e)) (q (w 0x35607280e2814b 0x52052c0a50031 0x18c025857d028e 0x1a2a00ac115001a) (w 0x166a025c64701c2 0x37c34a40e5949e 0x38434a40ed8ce2 0x242c14541078c9e)))) (q (q (q (w 0x57e0a1805d011e 0x22542d2821d03a9 0x5b600c8a4f1062 0xd413981470059) (w 0x4a4305857d0bba 0x4540da806303ae 0x5c0af816d1456 0x514212801b0032)) (q (w 0x16bc0528034805b 0x640da81e30c16 0x5406b808f02b6 0x109400d8019005a) (w 0xdbc0ea4015828a 0x1dec3d1879f0eb2 0x51400d8019002a 0x28c02a80e8802b))) (q (q (w 0x14c24b83db0002 0x45413981d70bba 0x132000c0630afa 0x3422a86fb0572) (w 0x54212801b002e 0x2fc09082cc805b 0x3dc07c800e806b 0x230403480db00ae)) (q (w 0x15f4031400f8396 0x84c0078097031a 0x241a026c1cb04ce 0x12c0f185af0002) (w 0x43a9404b8032 0x14e00d80190e2e 0xd408a804d0096 0x5c006808f0572))))) (q (q (q (q (w 0xb400a84250036 0x3940384035828a 0xb400a81070396 0x5600d80350ef6) (w 0xb64e7808f0175 0x5419a81b314a9 0x12e07280ec806b 0xd4016404d8ef6)) (q (w 0xd606689da805b 0x124084889f0d75 0x54c00c80351002 0x19ac10982c4806b) (w 0x6400680990062 0xd406a403189e6 0x35c04683350062 0x15f4032403180e6))) (q (q (w 0x384044403580c6 0x4c419a80350c9e 0x15b4006802d0062 0x78c2d780630afa) (w 0x6c00c8073028a 0x54407e402d802a 0x18c21e824f0a5e 0xcd404785d302b6)) (q (w 0xc600d801502be 0xd9406d81a50cc5 0x1c4c04082950092 0x276a01ac7170e42) (w 0x51c0298001019e 0x16fc031857d006a 0x640f185af03ae 0x274a000c1150036)))) (q (q (q (w 0x174c46081471392 0x45400081cb066a 0x15f40628145084a 0xb402689d500c6) (w 0x600d80150062 0x51c38b89070e25 0x18c2be8115066a 0x51401881e30b5e)) (q (w 0x400a801b0032 0x54083877a802b 0xda000c01b0002 0x1c7200ac01901fe) (w 0x174081402d806a 0x100406e4031825e 0x53405b80d30c06 0x1fc06b80b5023e))) (q (q (w 0x6d400a80110062 0x5c08b808702c6 0x4600d800100ce 0x5605f828f0055) (w 0x2304080816d046d 0x19c097805d031e 0x1aea018c015001a 0x166a01ac0190232)) (q (w 0xc401a80e301d6 0x19c09a8011002a 0x1a92008c01b0002 0x1b42018c6bb01d6) (w 0x45c05781d9044a 0x54c015806b066a 0x16201ac1d71176 0x23544f481750046)))))) (q (q (q (q (w 0x174092818f01b6 0xb401a80310172 0x78c01585bf0b5e 0x64008815303ae) (w 0x6c033813500b6 0x59405940118002 0xae402f806f0292 0x8e2e7800d03be)) (q (w 0x3ec05e804b1381 0x4008805b001a 0x29c38e402b8036 0x1774015815501e2) (w 0x6400b802303ae 0x8e00080110036 0x1b6c4e0836f0381 0x12840278213031a))) (q (q (w 0x44031857d001a 0x62a015c01b0032 0x524173810f0636 0x11bc04b81df0056) (w 0x8c0eb85dd0b9e 0xae000805b0022 0x1e9417f807900f9 0x2f436d89c10762)) (q (w 0x34016810f01f6 0x16fc0da861d0be2 0x78c2d781dd0d66 0x1774015813b0076) (w 0x16c008802303ae 0xae00d80190002 0xb612482e70e39 0x99c03a8137140d)))) (q (q (q (w 0x8c01581cb132e 0x211c41940238002 0x166a015c091017a 0x6401580e3108e) (w 0x262405e86428057 0x4ec08381e30b5e 0x18c2b680450056 0x4400d80190046)) (q (w 0x198a011c00100b6 0x20cc342884701be 0xb9c19a402b8e2e 0x16c00880230056) (w 0xcd2015c01b0002 0x8c015813b005a 0x64000805b0022 0x4b40d140018036))) (q (w 0x4bc02e81431182 0xa0c38b40118246 0x23c0ad86ba8047 0xae00d80010022) (w 0xac3c181b10135 0x4401181d90032 0x1314000812b0036 0x238002)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436873783),(1,101716369547399),(3,9664774160),(4,15033974816),(5,14362787926),(6,183),(7,1135039610268860561),(8,15503335470),(9,442414),(10,1135039612953870382),(11,1761313),(12,704545),(13,15032836128),(14,623996742056138889710318141495),(15,623996742093032377857737244727),(16,15435489312),(17,129207649099822),(18,14020088508102268641309),(19,76171514195263463985258551),(20,41875732781498410997806073765264515118),(23,98967925956662),(24,79171347136545),(25,74962256311735310542716983),(28,76171514195260714870390839),(30,1135043461646278684),(31,623996742093036881457364615223),(32,76473708761182573151404201),(33,563016481592795165),(35,5111781310923926677995073634623543),(39,16913440952),(45,15705309290),(48,132506587578414),(49,432),(51,15705169966),(54,136904298848450),(56,138555109539992),(59,12214255649),(61,7194712129985906663471),(65,132506252230809),(66,940945658633230394276306624619),(69,4169428079254035374094),(71,1925315),(73,411100980745677977742440131821568889643055),(74,76473708761182573487202498),(78,1761394),(84,11437774022460217679894),(85,9150548914450796593207),(86,9150638986442740015159),(88,63225878470698),(94,481941788937347119),(95,16174686254),(96,11585609220666350288943),(97,136905372737730),(98,1400879),(99,8855234387083904811055),(100,13893156910),(101,166029410197518),(104,931005871429888219674651271222),(108,1139547610694820047),(114,126454106038374),(115,1080977166776803386),(119,1597611),(120,1117015867252219962),(121,1859718),(122,1085496168157929666),(130,96768433111086),(136,557137098458473517507490938927),(141,517946396431998991),(142,123709555335362),(147,12214255662),(149,1892466),(153,127005002620974),(154,128657893621806),(156,9298244504367888793646),(158,127005002899502),(159,13087416366),(160,103911566827575),(162,1925327),(163,1396179110363324454),(165,15705333875),(167,123709622337689),(171,37783396483988588098871313),(173,129205636636718),(174,9334845218953754320929),(176,5132043911975644906831697928781879),(179,15101190202),(181,12618117929805699014681),(184,1139534415279964305),(188,15101132994),(192,5030631863957349616187823280832567),(193,136904298741905),(203,563016481593032760),(206,7464521016393336169491137196146735),(210,10268893242),(211,1657386792259289136),(216,544983387359035417),(218,413),(235,420),(241,428),(242,1823976541990764550),(252,1139547610023477393),(253,309519165997517732022256468002),(255,139104396075239),(256,123708078497937),(258,63225878470678),(261,3383355),(263,124806650757288),(275,517946396431998987),(279,508963937799495697),(280,8264704358203661967415),(285,66527433523256),(296,1080977170467922008),(300,8486466127797655748697),(301,66526963753040),(302,63225945612343),(308,68727597850732),(312,544999332492271641),(316,1139547060938580083),(321,79171347234849),(333,1711436585125765149),(338,1414193508939948087),(340,963883583378350214),(344,94015962177591),(349,73675668152362),(365,208923115102268),(371,517972784979566639),(372,134152364900451),(374,119309226369078),(410,2039922),(429,846820506821127387566534443087),(529,1117024664621424808),(663,3547451),(686,1080977169931051089),(687,11437499272096421175318),(694,3547439),(702,3547447),(715,549957784193497929607120731413282958934050),(723,233104854622267),(731,1139543212648308937),(736,3514711),(793,126452226637885),(850,79173830582305),(861,83572548182049),(923,9150670557827942711496),(954,11342651527),(995,123707272953910),(1011,3481959),(1013,13208413754460270772294),(1020,12617883793),(1049,1097786),(1090,16980517037),(1094,9298244509318174744777),(1101,9150670557827942449320),(1117,3449203),(1162,977398780709625990),(1239,16174743697),(1319,10268844167),(1322,15772434479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x8c09a80110061 0x672008c0010036 0x2ac0738721034a 0x2952011c1b50be2) (w 0x25c06d805701e6 0x50413182130abe 0x5c06281610046 0x4ac0ff80630afa)) (q (w 0x4400d81450002 0x31c3ba86a48057 0x58401586bb02ba 0x514008827903fe) (w 0xae00d80010256 0x65c10989af0505 0x1c5c39287270046 0x51400880c501e2))) (q (q (w 0x6c00b80010256 0xd3c12840238056 0xf1c1078499045a 0x9943fc843d038e) (w 0x195a016c1d71176 0x157c016855d04b6 0x3840a082630426 0x18c2be81d9007a)) (q (w 0x25c054402d8032 0xa007c00f0396 0x90c13282630386 0x3c35d86a5054a) (w 0x14bc2be808f005a 0xe062814500c6 0x8c00182310f09 0x6c000812b0022)))) (q (q (q (w 0x293c41940038056 0x28411381e4801f 0x426280028047 0x2ac00782828007) (w 0x16c00b82e70e2e 0xe00d80110006 0xe001812b0001 0x600184c50001)) (q (w 0x403b86f70011 0xe1d08001801a 0x53c05681970f55 0x1cfc08e806d06d6) (w 0xe400e40098f5a 0x2007c00101ea 0xb9c004401182ce 0x3c000812b00ce))) (q (q (w 0x2600881450006 0x1cfc06480bd00f5 0x51400482750e22 0x394049815a8013) (w 0x3e3c380630ada 0xa4420681fb0535 0x5ac0e8823b067e 0xd6c0d8821b04e2)) (q (w 0x18cc00782590ce2 0x1e943ac879f0d2a 0x11c0c086c10f46 0x5c0008009001a) (w 0x187400180210032 0x3e0f185c1036a 0x40078095007d 0x19b42cb8678801f))))) (q (q (q (q (w 0x4340b4809f0046 0x97405882050226 0x46c0ec81470196 0x134409c80ab0016) (w 0xfac212800d0106 0x22ec031857d0ada 0x4ac01981ff03ae 0x412007c00f0002)) (q (w 0xe840134011817e 0x3c26280010186 0x7c00e400f811e 0x5e0018001001e) (w 0x18400381570e85 0x1cec3a780bd027e 0x1c44395873f0e96 0xc00b800501de))) (q (q (w 0x4aa003c00f0012 0x1c8400bc44104d2 0xc39387250e3e 0xf1200cc00f000e) (w 0x13441548915056a 0x4f4099842307fa 0x1eb4021803c8037 0x42c00d82e70f56)) (q (w 0x18c2be814b028e 0x1c00180090562 0x6600c8001001e 0x6600c812b000d) (w 0x1c001888d02f1 0x66000800f0032 0x51c173810b0021 0x46031857d0562)))) (q (q (q (w 0x1d3c3a580170e85 0x5c008812a802f 0xc00c87110e7e 0x1314003c00f000e) (w 0x400380030072 0x4600380010186 0xaea00bc0850e85 0x1d3c00b813f02b2)) (q (w 0x2438880050006 0x6d430e85f10e7e 0x182002c00f0022 0x14262873b017a) (w 0x4407787110e7e 0x1902002c00f000e 0x1c3400981710356 0x17c417a8043034e))) (q (q (w 0x1bdc176820b078a 0xba2003c00d0d06 0x98c02787eb03da 0x1c40688295005e) (w 0x1bdc04e82010016 0x182c38685a70fce 0x4c1178641036a 0xc00086f3000e)) (q (w 0x1c1c20081450df2 0x3400287030e16 0x1cdc088889a800f 0x115402085b7074e) (w 0xb6c21c4009910a 0x1c3412681b50c3a 0x1c09380c50012 0x434186f70de6)))))) (q (q (q (w 0x1f1a003c00d000a 0x9438640098086 0x1a0c37987070006 0x3e0da861d0e0a) (w 0x46002800d000e 0xc38680c10029 0x1c031852f0022 0x22a001c00d000a)) (q (w 0x131c320800b00a2 0x7e400980078df2 0x1c0c00086f701b2 0x1400687070006) (w 0x60c00380288017 0x1c0c00086f7028a 0x1400587070006 0x30c0018335001a))) (q (q (w 0x3400280010dee 0x34002800f0006 0x1437b80030186 0x1bca001c001001a) (w 0xc09586830012 0x1c2c000800d000a 0xc2628005001a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h55 h59 h61 h79 h80 h95 h96 h101 h105 h109 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have good : Claims4 f s2261153 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1358,Z2652,Z3835⟩,⟨(R Z403 u80 80),(R u98 Z1735 98),Z2904,(R Z3943 u78 78)⟩,⟨(R u82 Z909 82),Z2020,(R u110 Z3220 110),Z4043⟩,⟨(R u82 Z1119 82),Z2254,Z3585,Z4138⟩⟩,⟨⟨(R u65 Z127 65),(R Z1416 u32 32),Z2697,Z3875⟩,⟨Z528,Z1781,Z2965,Z3981⟩,⟨Z949,Z2053,Z3325,(R Z4061 u93 93)⟩,⟨Z1182,(R u110 (R u109 Z2358 109) 110),Z3644,Z4155⟩⟩,⟨⟨Z249,(R (R Z1473 u13 13) u61 61),Z2755,Z3901⟩,⟨Z590,(R u98 Z1838 98),Z3017,Z4005⟩,⟨(R u82 Z999 82),(R u34 Z2131 34),Z3436,Z4095⟩,⟨(R u96 Z1222 96),(R Z2461 u46 46),Z3722,(R u96 Z1222 96)⟩⟩,⟨⟨Z336,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2794,Z3923⟩,⟨Z792,Z1965,(R Z3093 u59 59),Z4025⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z2196 u59 59),Z3522,Z4112⟩,⟨(R (R Z1286 u73 73) u93 93),(R u34 (R u18 Z2561 18) 34),Z3799,(R (R Z1286 u73 73) u93 93)⟩⟩⟩,⟨⟨⟨Z88,(R Z1367 u59 59),Z2656,Z3854⟩,⟨(R u1 Z421 1),(R u98 Z1740 98),(R (R Z2910 u119 119) u128 128),(R Z3948 u78 78)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,(R u63 Z3235 63),Z4047⟩,⟨Z1141,Z2258,Z3594,Z4142⟩⟩,⟨⟨Z158,(R u96 Z1426 96),Z2707,Z3879⟩,⟨(R u79 Z545 79),Z1794,Z2971,(R Z3985 u93 93)⟩,⟨Z962,Z2057,Z3333,Z4079⟩,⟨Z1189,(R u110 Z2369 110),Z3680,Z4159⟩⟩,⟨⟨Z300,Z1508,Z2762,Z3907⟩,⟨(R Z614 u80 80),Z1855,(R u127 (R u123 Z3051 123) 127),Z4010⟩,⟨(R u82 Z1009 82),(R u110 (R u98 Z2161 98) 110),Z3452,Z4099⟩,⟨(R u96 Z1226 96),Z2499,Z3760,(R u96 Z1226 96)⟩⟩,⟨⟨Z353,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2859,Z3929⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u55 55),(R u123 Z3105 123),Z4029⟩,⟨(R u18 Z1081 18),(R (R Z2218 u105 105) u111 111),Z3540,Z4117⟩,⟨(R u18 Z1299 18),(R u98 (R u82 Z2587 82) 98),Z3810,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1388 u95 95),Z2678,Z3861⟩,⟨Z471,Z1751,Z2922,(R Z3953 u78 78)⟩,⟨Z926,Z2042,(R u63 Z3265 63),(R Z4052 u93 93)⟩,⟨(R Z1155 u55 55),Z2266,Z3620,Z4147⟩⟩,⟨⟨Z175,(R u96 Z1437 96),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨(R u79 Z557 79),(R u34 Z1810 34),Z2991,Z3993⟩,⟨Z970,Z2067,Z3341,Z4085⟩,⟨Z1211,(R u63 Z2399 63),Z3688,Z4163⟩⟩,⟨⟨Z310,Z1520,Z2778,Z3913⟩,⟨(R (R Z693 u13 13) u46 46),(R u34 Z1911 34),(R u127 (R u123 Z3061 123) 127),Z4014⟩,⟨Z1023,Z2175,Z3489,Z4103⟩,⟨Z1236,Z2525,Z3764,Z1236⟩⟩,⟨⟨Z377,(R u34 (R u1 Z1668 1) 34),Z2877,Z3934⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2009 u111 111) u119 119),(R Z3123 u128 128),Z4033⟩,⟨(R u18 Z1094 18),Z2230,Z3559,Z4121⟩,⟨(R u82 Z1328 82),(R (R Z2616 u55 55) u59 59),Z3826,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1403,Z2691,Z3866⟩,⟨Z515,Z1766,(R (R Z2938 u59 59) u61 61),(R Z3957 u78 78)⟩,⟨Z937,Z2046,(R u63 Z3270 63),(R Z4057 u93 93)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2271,Z3637,Z4151⟩⟩,⟨⟨(R Z190 u66 66),Z1452,(R (R (R Z2750 u101 101) u119 119) u125 125),Z3895⟩,⟨Z571,(R u98 Z1828 98),Z3004,Z3999⟩,⟨(R u18 Z985 18),(R Z2086 u45 45),Z3395,Z4091⟩,⟨Z1215,(R Z2457 u46 46),Z3704,Z4167⟩⟩,⟨⟨Z332,(R u63 Z1566 63),Z2783,Z3917⟩,⟨(R u79 (R u77 Z761 77) 79),(R u98 Z1944 98),Z3071,Z4020⟩,⟨Z1038,Z2185,Z3498,Z4108⟩,⟨Z1248,Z2541,Z3784,Z1248⟩⟩,⟨⟨Z386,(R u34 (R Z1729 u2 2) 34),(R Z2884 u55 55),Z3938⟩,⟨(R u82 Z902 82),Z2014,(R (R Z3198 u46 46) u61 61),Z4038⟩,⟨(R u82 Z1109 82),Z2240,Z3577,Z4134⟩,⟨Z1337,(R u123 Z2634 123),Z3830,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1363 u59 59),Z2653,Z3837⟩,⟨(R Z404 u80 80),(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),(R Z3944 u78 78)⟩,⟨(R u82 Z910 82),Z2021,(R u110 Z3222 110),Z4044⟩,⟨(R u82 Z1120 82),Z2255,Z3589,Z4139⟩⟩,⟨⟨(R u65 Z128 65),(R Z1420 u32 32),Z2699,Z3876⟩,⟨Z532,Z1789,Z2966,Z3982⟩,⟨Z950,Z2054,Z3327,(R Z4062 u93 93)⟩,⟨Z1185,(R u110 (R u109 Z2361 109) 110),Z3651,Z4156⟩⟩,⟨⟨Z261,Z1500,Z2756,(R Z3902 u93 93)⟩,⟨Z601,(R u98 Z1839 98),(R u127 (R u123 Z3045 123) 127),Z4006⟩,⟨(R u82 Z1000 82),(R u110 (R u98 Z2154 98) 110),Z3437,Z4096⟩,⟨(R u96 Z1223 96),(R u110 Z2472 110),Z3756,(R u96 Z1223 96)⟩⟩,⟨⟨(R u79 Z343 79),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2802,(R Z3924 u93 93)⟩,⟨Z795,Z1969,(R Z3094 u59 59),Z4026⟩,⟨(R (R Z1074 u69 69) u93 93),Z2205,Z3536,Z4113⟩,⟨(R (R Z1287 u73 73) u93 93),(R u98 (R u82 Z2577 82) 98),Z3801,(R (R Z1287 u73 73) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1375,Z2664,Z3858⟩,⟨(R u1 Z426 1),(R u98 Z1742 98),(R Z2911 u128 128),(R Z3949 u78 78)⟩,⟨Z917,Z2039,(R u63 Z3236 63),Z4048⟩,⟨(R Z1151 u55 55),Z2261,Z3595,Z4144⟩⟩,⟨⟨Z159,(R u96 Z1427 96),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨Z547,Z1796,Z2972,(R Z3986 u93 93)⟩,⟨Z964,Z2059,Z3335,Z4080⟩,⟨Z1192,(R u110 (R Z2381 u78 78) 110),Z3683,Z4160⟩⟩,⟨⟨Z303,Z1509,Z2763,Z3909⟩,⟨(R Z616 u80 80),Z1868,(R u127 (R u123 Z3055 123) 127),Z4011⟩,⟨(R u82 Z1010 82),Z2170,Z3456,Z4100⟩,⟨(R u96 Z1228 96),Z2511,Z3761,(R u96 Z1228 96)⟩⟩,⟨⟨Z354,Z1659,Z2871,Z3931⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u55 55),(R u123 Z3106 123),Z4030⟩,⟨(R u18 Z1083 18),Z2223,Z3542,Z4118⟩,⟨(R u82 Z1316 82),Z2594,Z3813,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1394,Z2679,Z3862⟩,⟨Z472,Z1754,(R (R Z2933 u59 59) u61 61),(R Z3954 u78 78)⟩,⟨Z934,Z2043,(R u63 Z3266 63),(R Z4053 u93 93)⟩,⟨Z1158,Z2267,Z3632,Z4148⟩⟩,⟨⟨Z176,(R u96 Z1438 96),Z2733,Z3884⟩,⟨(R Z562 u73 73),Z1824,Z2992,Z3994⟩,⟨(R u18 Z974 18),Z2068,Z3349,Z4086⟩,⟨Z1212,Z2435,Z3697,Z4164⟩⟩,⟨⟨Z316,(R u96 Z1539 96),Z2779,Z3914⟩,⟨(R (R Z694 u13 13) u46 46),(R u34 Z1912 34),(R u127 (R u123 Z3062 123) 127),Z4016⟩,⟨Z1025,Z2177,Z3493,Z4105⟩,⟨Z1242,Z2537,Z3765,Z1242⟩⟩,⟨⟨Z378,(R u34 (R u1 Z1669 1) 34),(R Z2880 u55 55),Z3935⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2010 u101 101) u111 111) u119 119),Z3177,(R Z4034 u93 93)⟩,⟨(R u82 Z1103 82),Z2231,Z3572,Z4122⟩,⟨(R u82 Z1329 82),(R (R Z2619 u55 55) u59 59),Z3827,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1404,Z2692,Z3868⟩,⟨Z516,Z1768,(R u123 Z2940 123),(R Z3958 u78 78)⟩,⟨Z940,Z2047,(R u63 Z3272 63),(R Z4058 u93 93)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2273,Z3639,Z4152⟩⟩,⟨⟨(R Z191 u66 66),(R Z1469 u61 61),(R (R Z2751 u101 101) u125 125),(R Z3896 u78 78)⟩,⟨Z574,(R u98 Z1829 98),Z3012,Z4000⟩,⟨Z995,(R Z2089 u45 45),Z3397,Z4092⟩,⟨(R u96 Z1216 96),(R Z2458 u46 46),Z3716,(R u96 Z1216 96)⟩⟩,⟨⟨Z333,(R u63 Z1568 63),Z2787,(R Z3918 u78 78)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u110 (R u98 Z1948 98) 110),Z3085,Z4021⟩,⟨Z1043,(R Z2191 u59 59),Z3500,Z4109⟩,⟨Z1254,(R u34 (R u18 Z2551 18) 34),Z3786,Z1254⟩⟩,⟨⟨Z398,(R u98 Z1730 98),Z2897,Z3939⟩,⟨(R u82 Z903 82),Z2015,(R Z3199 u61 61),Z4039⟩,⟨(R u82 Z1113 82),Z2242,Z3578,Z4135⟩,⟨Z1341,(R u123 Z2635 123),Z3831,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1364 u59 59),Z2654,Z3841⟩,⟨(R Z405 u80 80),(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128),(R (R Z3945 u78 78) u93 93)⟩,⟨(R u82 Z912 82),Z2025,(R u110 Z3223 110),Z4045⟩,⟨Z1129,Z2256,Z3591,Z4140⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1421 96),Z2700,Z3877⟩,⟨(R u79 Z543 79),Z1790,Z2968,Z3983⟩,⟨Z960,Z2055,Z3328,(R Z4063 u93 93)⟩,⟨Z1186,(R u110 (R u109 Z2363 109) 110),Z3658,Z4157⟩⟩,⟨⟨Z262,Z1506,Z2757,Z3905⟩,⟨(R Z612 u80 80),(R u98 Z1840 98),(R u127 (R u123 Z3049 123) 127),Z4008⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3439,Z4097⟩,⟨Z1224,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3758,Z1224⟩⟩,⟨⟨(R u79 Z344 79),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2804,Z3927⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1979 u55 55),(R Z3096 u59 59),Z4027⟩,⟨Z1076,(R u123 Z2206 123),Z3538,Z4115⟩,⟨Z1288,(R u98 (R u82 Z2583 82) 98),Z3803,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u123 Z1377 123),Z2665,Z3859⟩,⟨Z459,(R u98 (R Z1745 u66 66) 98),Z2912,(R Z3950 u78 78)⟩,⟨Z922,Z2040,(R u63 Z3246 63),Z4049⟩,⟨(R Z1153 u55 55),Z2262,Z3596,Z4145⟩⟩,⟨⟨(R Z165 u2 2),(R u96 Z1432 96),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u79 Z555 79),Z1799,Z2977,Z3991⟩,⟨Z966,Z2060,Z3337,Z4081⟩,⟨Z1201,(R u63 Z2388 63),Z3684,Z4161⟩⟩,⟨⟨Z304,Z1510,Z2767,Z3911⟩,⟨(R Z617 u80 80),(R Z1877 u45 45),(R u127 (R u123 Z3056 123) 127),Z4012⟩,⟨(R u82 Z1011 82),Z2171,Z3458,Z4101⟩,⟨Z1231,Z2512,Z3762,Z1231⟩⟩,⟨⟨Z372,(R u34 (R u1 Z1663 1) 34),Z2872,Z3932⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2005 u101 101) u111 111) u119 119),(R u123 Z3107 123),Z4031⟩,⟨(R u18 Z1087 18),Z2226,Z3543,Z4119⟩,⟨(R u82 Z1319 82),Z2598,Z3817,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z113,Z1397,Z2680,Z3863⟩,⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z1763,(R (R Z2934 u59 59) u61 61),(R Z3955 u78 78)⟩,⟨Z935,Z2044,(R u63 Z3267 63),(R Z4054 u93 93)⟩,⟨Z1161,Z2268,Z3633,Z4149⟩⟩,⟨⟨Z185,(R u96 Z1439 96),(R (R (R Z2747 u101 101) u119 119) u125 125),Z3885⟩,⟨Z565,(R u98 Z1826 98),Z2997,Z3995⟩,⟨(R u18 Z981 18),Z2074,Z3359,Z4088⟩,⟨(R u96 Z1213 96),Z2453,Z3699,Z4165⟩⟩,⟨⟨Z319,(R u96 Z1541 96),Z2781,Z3915⟩,⟨(R (R Z695 u13 13) u46 46),(R u110 (R u98 Z1942 98) 110),(R u127 (R u123 Z3063 123) 127),Z4017⟩,⟨Z1032,Z2179,Z3495,Z4106⟩,⟨Z1245,Z2538,Z3773,Z1245⟩⟩,⟨⟨Z379,(R u98 (R u65 Z1689 65) 98),(R Z2881 u55 55),Z3936⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z3188,Z4036⟩,⟨(R u82 Z1107 82),Z2233,Z3574,Z4123⟩,⟨(R u82 Z1331 82),(R (R Z2620 u55 55) u59 59),Z3828,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1410,Z2695,Z3873⟩,⟨Z521,Z1777,(R u123 Z2953 123),(R Z3959 u78 78)⟩,⟨Z941,Z2051,Z3317,(R Z4059 u93 93)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u110 (R u109 Z2356 109) 110),Z3641,Z4153⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1470 u13 13) u61 61),(R (R (R Z2752 u101 101) u119 119) u125 125),Z3899⟩,⟨Z587,(R u98 Z1836 98),Z3015,Z4002⟩,⟨(R u82 Z997 82),(R u34 Z2119 34),Z3399,Z4093⟩,⟨(R u96 Z1217 96),(R Z2459 u46 46),Z3718,(R u96 Z1217 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u63 Z1571 63),Z2788,Z3921⟩,⟨Z788,Z1958,Z3086,Z4022⟩,⟨Z1044,(R Z2193 u59 59),Z3515,Z4110⟩,⟨Z1256,(R u34 (R u18 Z2557 18) 34),Z3787,Z1256⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1731 98),Z2898,(R Z3941 u78 78)⟩,⟨(R u82 Z906 82),Z2016,(R (R Z3200 u46 46) u61 61),Z4041⟩,⟨(R u82 Z1114 82),Z2243,Z3579,Z4136⟩,⟨Z1342,(R Z2643 u119 119),Z3832,Z1342⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z1366 u59 59),Z2655,Z3842⟩,⟨(R u1 Z420 1),(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),(R Z3947 u78 78)⟩,⟨(R u82 Z914 82),Z2028,(R (R Z3225 u125 125) u128 128),Z4046⟩,⟨Z1140,Z2257,Z3593,Z4141⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1425 96),Z2706,Z3878⟩,⟨(R u79 Z544 79),Z1791,Z2969,Z3984⟩,⟨Z961,Z2056,Z3331,(R Z4064 u93 93)⟩,⟨Z1188,(R u110 Z2367 110),Z3661,Z4158⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1507,Z2761,Z3906⟩,⟨(R Z613 u80 80),(R u98 Z1841 98),(R u127 (R u123 Z3050 123) 127),Z4009⟩,⟨(R u82 Z1008 82),(R u110 (R u98 Z2160 98) 110),Z3451,Z4098⟩,⟨(R u96 Z1225 96),Z2488,Z3759,(R u96 Z1225 96)⟩⟩,⟨⟨(R u79 Z346 79),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2805,Z3928⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u55 55),(R u123 Z3101 123),Z4028⟩,⟨(R u18 Z1077 18),(R u123 Z2216 123),Z3539,Z4116⟩,⟨(R u18 Z1293 18),(R u98 (R u82 Z2586 82) 98),Z3806,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u123 Z1387 123),Z2673,Z3860⟩,⟨Z460,Z1746,Z2921,(R Z3952 u78 78)⟩,⟨Z924,Z2041,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4051 u93 93)⟩,⟨(R Z1154 u55 55),Z2265,Z3613,Z4146⟩⟩,⟨⟨Z172,(R u96 Z1433 96),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨(R u79 Z556 79),(R u34 Z1802 34),Z2978,Z3992⟩,⟨Z967,Z2063,Z3339,Z4082⟩,⟨(R u96 Z1210 96),(R u63 Z2390 63),Z3686,Z4162⟩⟩,⟨⟨Z307,Z1519,Z2768,Z3912⟩,⟨(R Z692 u13 13),(R u34 Z1906 34),(R u127 (R u123 Z3057 123) 127),Z4013⟩,⟨(R u82 Z1012 82),Z2174,Z3488,Z4102⟩,⟨Z1235,Z2513,Z3763,Z1235⟩⟩,⟨⟨Z376,(R u34 (R u1 Z1666 1) 34),Z2875,Z3933⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2008 u101 101) u111 111) u119 119),Z3111,Z4032⟩,⟨(R u18 Z1089 18),Z2229,Z3553,Z4120⟩,⟨(R u82 Z1325 82),(R (R Z2615 u55 55) u59 59),Z3823,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1398,Z2690,Z3864⟩,⟨Z512,Z1764,(R (R Z2935 u59 59) u61 61),(R Z3956 u78 78)⟩,⟨Z936,Z2045,(R u63 Z3269 63),(R Z4056 u93 93)⟩,⟨(R Z1176 u95 95),Z2269,Z3635,Z4150⟩⟩,⟨⟨Z186,Z1444,(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨Z568,(R u98 Z1827 98),Z2998,Z3996⟩,⟨(R u18 Z983 18),Z2080,Z3392,Z4090⟩,⟨Z1214,(R Z2456 u46 46),Z3703,Z4166⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1551 u78 78) u93 93),Z2782,Z3916⟩,⟨(R Z697 u46 46),(R u98 Z1943 98),(R u123 Z3068 123),(R Z4018 u93 93)⟩,⟨Z1037,Z2183,Z3496,Z4107⟩,⟨Z1247,Z2539,Z3774,Z1247⟩⟩,⟨⟨Z385,(R u98 (R u65 Z1695 65) 98),(R Z2883 u55 55),Z3937⟩,⟨(R u82 Z901 82),Z2013,Z3190,Z4037⟩,⟨(R u82 Z1108 82),Z2235,Z3575,Z4133⟩,⟨(R u82 Z1332 82),Z2630,Z3829,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1414,Z2696,Z3874⟩,⟨Z522,Z1778,(R (R Z2963 u105 105) u125 125),(R Z3960 u78 78)⟩,⟨Z948,Z2052,Z3318,(R Z4060 u93 93)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u110 (R u109 Z2357 109) 110),Z3642,Z4154⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1471 u13 13) u61 61),Z2753,Z3900⟩,⟨Z588,(R u98 Z1837 98),Z3016,Z4004⟩,⟨(R u82 Z998 82),(R u34 Z2125 34),Z3433,Z4094⟩,⟨Z1218,Z2460,Z3719,Z1218⟩⟩,⟨⟨(R u79 Z335 79),(R u96 Z1643 96),Z2793,Z3922⟩,⟨Z790,Z1959,(R Z3092 u59 59),Z4023⟩,⟨Z1053,(R Z2195 u59 59),Z3517,Z4111⟩,⟨(R (R Z1282 u73 73) u93 93),(R u34 (R u18 Z2560 18) 34),Z3789,(R (R Z1282 u73 73) u93 93)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1732 98),Z2901,(R Z3942 u78 78)⟩,⟨(R u82 Z907 82),Z2019,(R (R Z3201 u46 46) u61 61),Z4042⟩,⟨(R u82 Z1115 82),Z2250,Z3582,Z4137⟩,⟨Z1343,Z2647,Z3833,Z1343⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
