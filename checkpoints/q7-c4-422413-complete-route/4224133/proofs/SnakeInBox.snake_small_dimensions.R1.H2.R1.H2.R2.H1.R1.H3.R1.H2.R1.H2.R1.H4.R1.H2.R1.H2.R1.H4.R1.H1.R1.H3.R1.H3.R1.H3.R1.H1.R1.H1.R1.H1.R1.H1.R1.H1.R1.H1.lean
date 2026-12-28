import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2014703 : Store4 := (node (node (node (node (node (lf 155655) (lf 32439284424723) (lf 1794139) (lf 3359007)) (node (lf 113809185431687) (lf 4228309023) (lf 1004422578034032798) (lf 3375457)) (node (lf 6715326495144419672198) (lf 15906480331) (lf 909415) (lf 100065759117336)) (node (lf 1302673) (lf 6241820755) (lf 8389615675) (lf 131955757547606))) (node (node (lf 13355786375) (lf 1482805) (lf 120410684874907) (lf 3309875)) (node (lf 1812127763) (lf 113812943986823) (lf 13208364209916567371814) (lf 3309933)) (node (lf 17044376608779) (lf 8781650092566125297862) (lf 16175177961) (lf 119857237147676)) (node (lf 127005875314855) (lf 48934106587159) (lf 1056879) (lf 1982578))) (node (node (lf 1006739467) (lf 11437260579666835849238) (lf 6241755165) (lf 3178821)) (node (lf 10182981059645553156114) (lf 5436416009) (lf 1908841) (lf 3449251)) (node (lf 120407194820755) (lf 7583965201) (lf 134156727763122) (lf 136350046027806)) (node (lf 15637749897) (lf 999917878962176198) (lf 1056881) (lf 15637749897))) (node (node (lf 95118293049483) (lf 94905178124558541550600218) (lf 778331) (lf 3162451)) (node (lf 47832447049751) (lf 113813212455051) (lf 1117024664621220008) (lf 83572547584016)) (node (lf 121506572230805) (lf 63228026183699) (lf 1117027414004367540) (lf 1523770)) (node (lf 1360147564766511142) (lf 8120901705) (lf 3326217) (lf 1360147564766511142)))) (node (node (node (lf 1204363) (lf 11289920815357093109778) (lf 51133398212635) (lf 3490079)) (node (lf 927820697673220230) (lf 178126521466952) (lf 1585337443887579224) (lf 3490145)) (node (lf 7896026205551489900678) (lf 15906611405) (lf 16040911055) (lf 119856968712216)) (node (lf 1253521) (lf 6241820693) (lf 2072701) (lf 126458467762266))) (node (node (lf 11208417415) (lf 4094107701) (lf 999920078253801626) (lf 3473719)) (node (lf 5570453523) (lf 118211393151111) (lf 128108608643271) (lf 3457393)) (node (lf 32437673615379) (lf 8781650092566125265038) (lf 1990771) (lf 133051376877596)) (node (lf 126456052383911) (lf 12617996333166656798742) (lf 1007679) (lf 136355548954736))) (node (node (lf 2885804043) (lf 12282380438) (lf 121510733455517) (lf 3293509)) (node (lf 17044108140563) (lf 14564270279) (lf 66528037642281) (lf 3219847)) (node (lf 120409073868947) (lf 132505178595529) (lf 66528306159701) (lf 117659958689846)) (node (lf 102815948431499) (lf 999917878962077846) (lf 3227907) (lf 102815948431499))) (node (node (lf 17043571204107) (lf 12550815898) (lf 6376087639) (lf 3424599)) (node (lf 87421443301511) (lf 119860459298954) (lf 1639371844329504812) (lf 102264245534736)) (node (lf 10551960982613777399830) (lf 133605092925651) (lf 13872528070710125199448) (lf 138550948364346)) (node (lf 1417361) (lf 136903762043093) (lf 3178773) (lf 1417361)))) (node (node (node (lf 2617319431) (lf 133603213615283) (lf 104576584825608357357961290) (lf 3309861)) (node (lf 1225023080250851340) (lf 14228750536) (lf 1859683) (lf 3309923)) (node (lf 48932092846103) (lf 61028197523471) (lf 62129856946257) (lf 133051108442136)) (node (lf 1482921) (lf 16443416787) (lf 114852675792889672121417788) (lf 136354072559706))) (node (node (lf 1122313) (lf 12148170901) (lf 6241869909) (lf 3309881)) (node (lf 12013723795) (lf 1035941177416278150) (lf 131407143526599) (lf 3359091)) (node (lf 50031738740763) (lf 5436465225) (lf 13651140117479000129586) (lf 102265185058846)) (node (lf 3825541159) (lf 119311441748119) (lf 14093889000143992897598) (lf 138555109113976))) (node (node (lf 10403045515) (lf 66524279136297) (lf 139103053717661) (lf 3342663)) (node (lf 47830836387863) (lf 14027399305) (lf 132506789404841) (lf 3506557)) (node (lf 8043618171440365453450) (lf 1080978823360086160) (lf 136905641320661) (lf 131953610063926)) (node (lf 7315234859) (lf 48934106603545) (lf 3326211) (lf 7315234859))) (node (node (lf 5301739535) (lf 33539064438813) (lf 6376054815) (lf 3211609)) (node (lf 118209782161559) (lf 7315497035) (lf 139104127393965) (lf 126453501706256)) (node (lf 10671579279) (lf 133605092909203) (lf 136905641238745) (lf 1687630)) (node (lf 1974441) (lf 136903762043033) (lf 3375385) (lf 1974441)))) (node (node (node (lf 4764852231) (lf 133603213598867) (lf 122610379350227) (lf 3457327)) (node (lf 1712273) (lf 12027664488512367419398) (lf 1982691) (lf 3539303)) (node (lf 14563877015) (lf 100949364644899552838074382) (lf 13577380161132323242064) (lf 100066027552796)) (node (lf 3691323431) (lf 16443482325) (lf 16980541660) (lf 133056342933606))) (node (node (lf 9740205152083657170950) (lf 1499191) (lf 68725718605853) (lf 3506491)) (node (lf 14161436819) (lf 7047028807) (lf 1071984270166999206) (lf 3252619)) (node (lf 102814874558603) (lf 7583965261) (lf 134706483585203) (lf 126454441230366)) (node (lf 11342766217) (lf 122609976631495) (lf 8658067569) (lf 11342766217))) (node (node (lf 13624369291) (lf 11511308765289616048152) (lf 1135028616763703452) (lf 3457359)) (node (lf 47830836371475) (lf 50033081294923) (lf 136905372803241) (lf 3441023)) (node (lf 51131384569877) (lf 63227623530515) (lf 139104933028053) (lf 113262180548666)) (node (lf 15906218155) (lf 66526426882121) (lf 3514795) (lf 15906218155))) (node (node (lf 2080497671) (lf 4228341815) (lf 14967070879) (lf 3490139)) (node (lf 100615985488007) (lf 7315628109) (lf 7584211047) (lf 136349106503696)) (node (lf 87421577519247) (lf 1089990970819895442) (lf 16712007896) (lf 138552290541646)) (node (lf 1466419) (lf 977398781112287384) (lf 3244315) (lf 1466419))))) (node (node (node (node (lf 141838208024582) (lf 63225878470707) (lf 67626206978131) (lf 3408159)) (node (lf 113810124955787) (lf 516127) (lf 6241853521) (lf 3408225)) (node (lf 7895918115861830975622) (lf 13758980237) (lf 909391) (lf 102264782405656)) (node (lf 10537345169) (lf 5704933397) (lf 8255332443) (lf 133055269191766))) (node (node (lf 10134610055) (lf 3825639475) (lf 999920078253867210) (lf 3359031)) (node (lf 5570224147) (lf 127008023060679) (lf 13208364209916567142438) (lf 3285391)) (node (lf 32437673631771) (lf 8191291231262545068174) (lf 16175177937) (lf 126454307012636)) (node (lf 127004935774343) (lf 48934106488855) (lf 1056831) (lf 2031736))) (node (node (lf 1812045835) (lf 11437260579116744491030) (lf 8389369885) (lf 3195205)) (node (lf 954862087250813074) (lf 5973286921) (lf 66528037642343) (lf 3506553)) (node (lf 102815008776331) (lf 101553901283135817486237712) (lf 133605831098546) (lf 138549069316126)) (node (lf 1400875) (lf 8191327264458147414166) (lf 3162371) (lf 1400875))) (node (node (lf 95118293082253) (lf 94905178124557991190806554) (lf 778327) (lf 3277139)) (node (lf 47832446984199) (lf 120410282221707) (lf 1941613) (lf 85771570872336)) (node (lf 990878240020267148) (lf 12470512451469814947858) (lf 1135041812513849524) (lf 131953878499386)) (node (lf 1360147564766511118) (lf 5973286937) (lf 3244301) (lf 1360147564766511118)))) (node (node (node (lf 9799024774) (lf 102816619602099) (lf 67626206978075) (lf 3522847)) (node (lf 927828394321764490) (lf 1679561) (lf 1585337443887579216) (lf 3514795)) (node (lf 7896026205551422750854) (lf 14832738445) (lf 131957436235982) (lf 126454038577176)) (node (lf 86871888822416) (lf 7852433429) (lf 68727329235005) (lf 1785946))) (node (node (lf 13355901063) (lf 3825639445) (lf 990912328639266970) (lf 3506487)) (node (lf 10403094675) (lf 127007486173319) (lf 131407277777095) (lf 3482023)) (node (lf 50029859659795) (lf 8781650092016033906830) (lf 67627817787443) (lf 136349911810076)) (node (lf 126455112851590) (lf 12617996332616565440534) (lf 909407) (lf 138554572243056))) (node (node (lf 2885902347) (lf 12282282134) (lf 139103053766861) (lf 3342661)) (node (lf 30238247673875) (lf 15638012103) (lf 13282160193960348811304) (lf 3375485)) (node (lf 120409073868939) (lf 114912858284177) (lf 13724918087124272185396) (lf 119858981978166)) (node (lf 12483657899) (lf 999917328870719638) (lf 3260675) (lf 12483657899))) (node (node (lf 17043571204103) (lf 12550750362) (lf 6376087631) (lf 3473751)) (node (lf 118208171548823) (lf 1679437) (lf 1639378441399271468) (lf 113259361976336)) (node (lf 10551960982613777399822) (lf 133605361361107) (lf 13872528070710125199416) (lf 117661569302606)) (node (lf 1974445) (lf 119311441764505) (lf 3277077) (lf 1974445)))) (node (node (node (lf 4764803079) (lf 102816619585683) (lf 104576584825608357357961242) (lf 3326245)) (node (lf 1225023080250851336) (lf 1630279) (lf 23757373539) (lf 3342691)) (node (lf 10330573011789929414664) (lf 100949364644900102929465414) (lf 62129856913489) (lf 136349643374616)) (node (lf 1482925) (lf 14832836821) (lf 139104664527069) (lf 138553095848026))) (node (node (lf 13745036271623) (lf 16443154611) (lf 6241869901) (lf 3326265)) (node (lf 14161207443) (lf 1035945575462789254) (lf 131407143526567) (lf 3391859)) (node (lf 85232590957988797898440714) (lf 7583965263) (lf 13651140117478999998514) (lf 113260301500446)) (node (lf 2751782921) (lf 122610110881991) (lf 1958111) (lf 2751782921))) (node (node (lf 11476787339) (lf 66524279136281) (lf 139103053652125) (lf 3162443)) (node (lf 30238247673863) (lf 15638143177) (lf 136904835915977) (lf 3359103)) (node (lf 8043618172539877081226) (lf 1080978823225868432) (lf 136905641320629) (lf 133053121708086)) (node (lf 7315365933) (lf 5973401673) (lf 3350935) (lf 7315365933))) (node (node (lf 2080497675) (lf 68723570860061) (lf 6375989279) (lf 3359067)) (node (lf 100615985488019) (lf 6241787981) (lf 131957301805228) (lf 1179664)) (node (lf 14966579355) (lf 133605361344659) (lf 136905574121688) (lf 131955220676686)) (node (lf 16174620817) (lf 136903762026649) (lf 3424537) (lf 16174620817)))) (node (node (node (lf 4764917767) (lf 837769598330101906) (lf 122610379350171) (lf 3506479)) (node (lf 1543675923) (lf 12027736546106405347334) (lf 1892455) (lf 3211625)) (node (lf 972861642219094152) (lf 131405532717255) (lf 13577380161132323209296) (lf 102265050841116)) (node (lf 3691307015) (lf 14832803989) (lf 16980476124) (lf 136354877866086))) (node (node (lf 900812294115631238) (lf 34638441930803) (lf 8389369941) (lf 3522875)) (node (lf 1220629) (lf 4899528713) (lf 1044962122311188646) (lf 3375481)) (node (lf 120407060603019) (lf 5436448785) (lf 133605898215603) (lf 1294366)) (node (lf 15637749927) (lf 122609976631447) (lf 1056893) (lf 15637749927))) (node (node (lf 13624500363) (lf 1531963) (lf 1135028616763637916) (lf 3490127)) (node (lf 47832446984211) (lf 50033081278475) (lf 136904835670185) (lf 3473791)) (node (lf 10478164998020038606868) (lf 63228026216531) (lf 139104933028021) (lf 117660227125306)) (node (lf 1417357) (lf 66526426882073) (lf 3547567) (lf 1417357))) (node (node (lf 43432789794823) (lf 516155) (lf 14967038159) (lf 3539291)) (node (lf 118208171532423) (lf 7315496973) (lf 7584211023) (lf 138548129792016)) (node (lf 999886538786652302) (lf 1089990970954113170) (lf 136905574121688) (lf 119861129461846)) (node (lf 32439284441139) (lf 1117012018962530456) (lf 3391773) (lf 32439284441139))))) (node (node (node (node (lf 1138823) (lf 63225610002451) (lf 51133398278171) (lf 3440927)) (node (lf 113810124955783) (lf 630857) (lf 12987084340327049003088) (lf 3440993)) (node (lf 7896026205551489900690) (lf 14832771277) (lf 16175194343) (lf 113259898847256)) (node (lf 1286297) (lf 7852466261) (lf 8255332411) (lf 136353804124246))) (node (node (lf 11208351879) (lf 3557187605) (lf 8191345281055680184474) (lf 3408183)) (node (lf 3422773267) (lf 118210990497927) (lf 13208364209366475784230) (lf 3375473)) (node (lf 50029859676187) (lf 8781587041621250719886) (lf 16175145169) (lf 1277980)) (node (lf 127005875298439) (lf 12617996333166656897094) (lf 1007727) (lf 2064508))) (node (node (lf 2885787659) (lf 100617327796375) (lf 105181121517887267174711324) (lf 3227973)) (node (lf 954862087519248530) (lf 7047028745) (lf 66527500755017) (lf 3539321)) (node (lf 120407194820747) (lf 132505178595533) (lf 2007157) (lf 102266795671606)) (node (lf 3959791659) (lf 999917878962176150) (lf 3187075) (lf 3959791659))) (node (node (lf 918828891648401546) (lf 102816351084699) (lf 778319) (lf 3359063)) (node (lf 100615582834835) (lf 120410416439435) (lf 68727060930637) (lf 86871082516496)) (node (lf 1302559) (lf 12470512453668838203410) (lf 1135043461982617780) (lf 133053390143546)) (node (lf 1360147564766478350) (lf 8120901657) (lf 3457297) (lf 1360147564766478350)))) (node (node (node (lf 1105927) (lf 133602945179827) (lf 67626072694811) (lf 3178789)) (node (lf 927828394321764486) (lf 1745097) (lf 1585337443887546448) (lf 3539297)) (node (lf 1253401) (lf 1695823) (lf 1974385) (lf 1245208)) (node (lf 160532187676712) (lf 14564368595) (lf 114852675792889672658419804) (lf 131956025983066))) (node (node (lf 13356032135) (lf 7852204085) (lf 999919527894007962) (lf 3522871)) (node (lf 12013707411) (lf 127008023044231) (lf 131407277777063) (lf 3506545)) (node (lf 32437673615371) (lf 1712209) (lf 64329148424243) (lf 138548935098396)) (node (lf 126456052375686) (lf 122610110882003) (lf 909375) (lf 136355683172466))) (node (node (lf 5033385995) (lf 100617260679318) (lf 121510733389981) (lf 3162439)) (node (lf 17044108140551) (lf 14564335817) (lf 136905372803303) (lf 3391869)) (node (lf 6862900449933387776138) (lf 132505178595473) (lf 13724936101522781667380) (lf 126456051843126)) (node (lf 11544125578) (lf 1777753) (lf 3285391) (lf 11544125578))) (node (node (lf 2080514063) (lf 102816283967642) (lf 6376087583) (lf 3490135)) (node (lf 100615582834823) (lf 5436448843) (lf 139104396091597) (lf 117657408552976)) (node (lf 10551960982613777367054) (lf 133605361377491) (lf 13872528070710125068344) (lf 119860592590926)) (node (lf 16174653585) (lf 136903762043081) (lf 3293461) (lf 16174653585)))) (node (node (node (lf 1543626759) (lf 133603213631667) (lf 104576584825608357357895706) (lf 3359023)) (node (lf 1187983) (lf 47834058006599) (lf 23757471843) (lf 3424615)) (node (lf 10330573028832560988180) (lf 100949364644900102929465358) (lf 111225898279995991999184976) (lf 138548666662936)) (node (lf 12081004712) (lf 16443449557) (lf 139104597410012) (lf 1884262))) (node (node (lf 22541666230281) (lf 16443154581) (lf 8389369947) (lf 3359035)) (node (lf 12013756563) (lf 5436416071) (lf 131407143297191) (lf 3424627)) (node (lf 102814874558611) (lf 5436465169) (lf 134706483716307) (lf 117658348077086)) (node (lf 7046897705) (lf 122610110881943) (lf 1949918) (lf 7046897705))) (node (node (lf 13624270987) (lf 66524279119897) (lf 1135028616763703500) (lf 3342667)) (node (lf 47832447000599) (lf 8560262142083443769480) (lf 136904835915945) (lf 3383707)) (node (lf 1286173) (lf 1728595) (lf 139104664576213) (lf 136351656640566)) (node (lf 7315234829) (lf 8120901719) (lf 3449251) (lf 7315234829))) (node (node (lf 43432789794827) (lf 68723570810909) (lf 14967070935) (lf 3391835)) (node (lf 118208171532435) (lf 7315529805) (lf 138554371571884) (lf 131951059927056)) (node (lf 10671546511) (lf 981902380739747986) (lf 16712106216) (lf 133054732320846)) (node (lf 1974417) (lf 136903761928345) (lf 3490073) (lf 1974417)))) (node (node (node (lf 4765048839) (lf 1089971177462849682) (lf 121510733439131) (lf 3522863)) (node (lf 1812111379) (lf 118211393167559) (lf 57731273252903) (lf 3309929)) (node (lf 1269787) (lf 113813078204559) (lf 16175194349) (lf 113260167282716)) (node (lf 6912663591) (lf 16443416725) (lf 139104597410012) (lf 138553901154406))) (node (node (lf 900812294652559497) (lf 11437260579666835947558) (lf 6241820701) (lf 3350935)) (node (lf 29139004497941) (lf 5973352521) (lf 1071984270166769830) (lf 3408249)) (node (lf 120409073885339) (lf 7583965257) (lf 134156727894226) (lf 131951999451166)) (node (lf 1384585) (lf 118211661586583) (lf 8658034801) (lf 1384585))) (node (node (lf 7453250302387237781643) (lf 32439015923739) (lf 1135028616360984732) (lf 3539279)) (node (lf 30238650327047) (lf 1486230763086635018) (lf 1080992019110232232) (lf 3506559)) (node (lf 10478164998020038606860) (lf 50033618214931) (lf 139104664330421) (lf 119859250413626)) (node (lf 1941677) (lf 8120901717) (lf 3383707) (lf 1941677))) (node (node (lf 5301854223) (lf 4228341791) (lf 14967038111) (lf 3244381)) (node (lf 118209782210711) (lf 14027432139) (lf 925807) (lf 85772107743256)) (node (lf 1302685) (lf 1744981) (lf 8389615731) (lf 126458199326806)) (node (lf 63225610018867) (lf 1117012018962432152) (lf 3490077) (lf 63225610018867))))) (node (node (node (node (lf 1204359) (lf 11289668611578937106450) (lf 67626206978123) (lf 3473695)) (node (lf 711647915559436422) (lf 696393) (lf 1585318752055656528) (lf 3473761)) (node (lf 7896026202252887867526) (lf 15906513101) (lf 16175194319) (lf 117657945423896)) (node (lf 1286289) (lf 7852499029) (lf 8255135803) (lf 138552827412566))) (node (node (lf 13355835527) (lf 7852171315) (lf 999920078253867162) (lf 3424567)) (node (lf 5570256915) (lf 127008023109831) (lf 131407277777123) (lf 3441009)) (node (lf 50031738724379) (lf 8781650092566125297806) (lf 1085498367919587536) (lf 131951865233436)) (node (lf 100066833784966) (lf 12617996333166656897046) (lf 1007711) (lf 133057014022256))) (node (node (lf 1812062219) (lf 12282380454) (lf 139103053766869) (lf 3260741)) (node (lf 1237015) (lf 14027399367) (lf 66528037642313) (lf 3187075)) (node (lf 120409073901723) (lf 114912858316945) (lf 68727597867123) (lf 113261912113206)) (node (lf 3959775243) (lf 972895731106496662) (lf 3195139) (lf 3959775243))) (node (node (lf 1171471) (lf 12550815914) (lf 778271) (lf 3408215)) (node (lf 118207768879251) (lf 113263389532298) (lf 68727060930605) (lf 100065222246416)) (node (lf 17044242358287) (lf 120410953392339) (lf 2039929) (lf 136351925076026)) (node (lf 11142328850567259275278) (lf 103972048106303450790821912) (lf 3522833) (lf 11142328850567259275278)))) (node (node (node (lf 1006706695) (lf 102816485367955) (lf 67626072629275) (lf 3227941)) (node (lf 1187857) (lf 1745101) (lf 1585337443753328720) (lf 3162467)) (node (lf 48929945346057) (lf 44535523139599) (lf 62129856946281) (lf 131951596797976)) (node (lf 1417385) (lf 14832804051) (lf 114852675792889672658288700) (lf 133055537627226))) (node (node (lf 7305658333200028598407) (lf 7852236853) (lf 1810525) (lf 3178809)) (node (lf 10403111059) (lf 963883583378350214) (lf 128108608413863) (lf 3539313)) (node (lf 50029859659787) (lf 5436465229) (lf 13651140117479000129618) (lf 100066161770526)) (node (lf 1384489) (lf 119311441748167) (lf 778303) (lf 138554706460786))) (node (node (lf 13624254603) (lf 31339772813337) (lf 139103053766813) (lf 3211591)) (node (lf 30238650343447) (lf 15638077641) (lf 132506789404873) (lf 3416479)) (node (lf 8043492070650799079562) (lf 1080978823360118928) (lf 139104933028083) (lf 1490998)) (node (lf 1417261) (lf 5973401685) (lf 3293443) (lf 1417261))) (node (node (lf 43432789811215) (lf 33539064504349) (lf 6376054863) (lf 3539287)) (node (lf 118207768879239) (lf 6241755211) (lf 139104396091565) (lf 119856431841296)) (node (lf 10671579287) (lf 120410953375891) (lf 13872528070709319761976) (lf 126457662455886)) (node (lf 1384593) (lf 119311441666201) (lf 3326229) (lf 1384593)))) (node (node (node (lf 2617368583) (lf 133602945163411) (lf 104576584825607806998102042) (lf 3440943)) (node (lf 1187981) (lf 56630687948871) (lf 1884387) (lf 3457383)) (node (lf 10330573028832560988168) (lf 100949364644900102929432590) (lf 13577380161132323242088) (lf 86871887822876)) (node (lf 1368103) (lf 14564368533) (lf 16980541676) (lf 131956831289446))) (node (node (lf 40133852274697) (lf 134152566751380) (lf 6241869853) (lf 3391803)) (node (lf 14161240211) (lf 5973286983) (lf 1071984270166999238) (lf 3309941)) (node (lf 120407060603027) (lf 62127843434513) (lf 134706483716275) (lf 119857371365406)) (node (lf 1384615) (lf 119311441649815) (lf 8658067577) (lf 1384615))) (node (node (lf 11476885643) (lf 66524279021593) (lf 995415378645057692) (lf 3359055)) (node (lf 30238650327059) (lf 1663051) (lf 136905372803273) (lf 3408255)) (node (lf 51129237069845) (lf 50033618231379) (lf 139104664576181) (lf 138550679928886)) (node (lf 1417387) (lf 5973401625) (lf 3482023) (lf 1417387))) (node (node (lf 5301723147) (lf 68723570745373) (lf 14967070927) (lf 3440987)) (node (lf 118209782145171) (lf 5436448781) (lf 1957999) (lf 133050571571216)) (node (lf 14966579351) (lf 1089988771796639890) (lf 16712106200) (lf 136353267253326)) (node (lf 131952939434128) (lf 1117012018962530504) (lf 3522841) (lf 131952939434128)))) (node (node (node (lf 11208302727) (lf 1089973376486105234) (lf 121510733373595) (lf 3162419)) (node (lf 3422724115) (lf 127007486189767) (lf 13208364209916567371846) (lf 3244397)) (node (lf 17044376608787) (lf 131405532684431) (lf 16175194345) (lf 117658213859356)) (node (lf 100616656707719) (lf 1761367) (lf 1056891) (lf 1966192))) (node (node (lf 1138699) (lf 11437260579666835947542) (lf 8389369933) (lf 3547567)) (node (lf 46731190542357) (lf 7047094345) (lf 1071983720075411622) (lf 3424633)) (node (lf 102815008776339) (lf 5436416017) (lf 134156727894194) (lf 133051511095326)) (node (lf 1908905) (lf 122609976533143) (lf 1056889) (lf 1908905))) (node (node (lf 9887797121270329483274) (lf 94905178124558541550665754) (lf 1826911) (lf 3244369)) (node (lf 47830836371463) (lf 120410416455883) (lf 1117020816129196200) (lf 3539327)) (node (lf 14832345243) (lf 63227757748243) (lf 1135043461982863540) (lf 126456320278586)) (node (lf 7449436199) (lf 5973385241) (lf 3178761) (lf 7449436199))) (node (node (lf 113809185431691) (lf 516151) (lf 14966972575) (lf 3318163)) (node (lf 118209782145159) (lf 14832738507) (lf 7449927759) (lf 86871619387416)) (node (lf 1302681) (lf 5973385299) (lf 8389615707) (lf 1753174)) (node (lf 63225878454323) (lf 1117012018828214424) (lf 3522845) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa423d9c4650625 0xcb419347b5859a 0xcac16383268f6f 0x140427e87968f73) (w 0x1ef603681e28f77 0x185a300c6d50c01 0xf9438546178d82 0x1ea41f2870e8f7f)) (q (w 0x1efe3df879a8f83 0x1afa3e1c11d04d1 0x1b0435347c58d82 0xb341ff46a78d7e) (w 0x1f261f782908f8f 0x1a1230ac6d50c29 0x1f3635f87cb8d82 0x15a23e7c56d091a))) (q (q (w 0x180434047d18986 0x16c23eac16d0fa7 0x1aea2eec5dd0da6 0x1b5434047d78daa) (w 0x1f6e36a86d28fb3 0x1f7e2d887dd8d02 0x1b5431a47e1891a 0x1e5c1a086f08c6b)) (q (w 0x1cf41a086e48fc7 0x1a5e2eb86968fcb 0x188a3edc7db0d75 0x6ec27047d78fae) (w 0x1fa601183288fcf 0xca43f5c2fd0f69 0xd1c1a582908fdb 0xd2e1708290868f)))) (q (q (q (w 0x1a7a3f7c5db0c15 0xa2427586450d72 0x1fc60ce81e089d7 0x1a923f9c1c304d5) (w 0x10dc39347f58c2a 0x1b742d847f78f1a 0x16c42ed86de8ff3 0x1aac303460b8c16)) (q (w 0xa4c19447fb8c32 0x1ffe06382488ffb 0x5aa400c3410919 0x1fb419548038262) (w 0x201610c800a8fdb 0x5ea30fc6c70c3d 0xb341e4480781fa 0x12d41e44809858e))) (q (q (w 0x33c0b6480b8b6a 0x7642cb480d8502 0x20462a78540901f 0x17362e686470511) (w 0x191e36686cf0d05 0x1962409c68b0d11 0x1a2c32d46598d56 0x189a40ac61b0cb7)) (q (w 0x1f4c24548178baa 0x9e613c87309033 0x206e09b813b0015 0x207609a81390015) (w 0x1a04339c6d50ce5 0x1d742bf8768903f 0x208e2ec86389043 0x180c31bc6cf0c6d))))) (q (q (q (q (w 0x208e4118678904b 0x206e40e881b0eb9 0x184c14485d30c95 0x209e1538320903b) (w 0x10a236cc6d90b61 0x1f22414c44b05be 0x194c16e47c987d6 0x194e14486410b8a)) (q (w 0x1dea415c36d0781 0x1862416c46b08de 0x20c005482f8bae 0x5040a2800a9063) (w 0x188e36a86229067 0x18aa41ac1f904bd 0x20de30482410bb2 0x181441cc6c10cd1))) (q (q (w 0x199241ec3a91077 0x20fe35d86658daa 0x1b6a420c8170c09 0x18662d886190d56) (w 0x176c30e484383ca 0x211622582908c3b 0x211e3a483d50ea9 0x1b32424c6650d01)) (q (w 0x1764304484b8d9e 0x213e1f88576909b 0x122a428c1bb0329 0x163a2ecc5d90d12) (w 0x190414448538afa 0x13f428084ca90ab 0x6342e9861290af 0x184e2a785768ba7)))) (q (q (q (w 0x1afc2ea8685091d 0x1afe0eb82668bab 0x15dc2bc855310a1 0x9a402b826690a3) (w 0x50c09f800a90b3 0x217630a868090b7 0x125a42fc4f70b69 0xb9400548618a12)) (q (w 0x2196107800a90c7 0x1c3a433c54f0a7d 0x1b5432b48698a36 0x19d2435c6810caf) (w 0x13343d5486d8d9e 0x153c2b9486f8f3a 0x21ce2df874090e3 0x189a43ac5bf0ea9))) (q (q (w 0x15404346178c2e 0x5b2313c3290642 0x161c3c54877907a 0x9ec39848798ec2) (w 0xb94211487b8506 0x1cfc10a873090fb 0x21fe3a1857d0b02 0x1daa440c4c30945)) (q (w 0x312441c3a9062e 0x586055839b02c2 0xe6e3b584ff0ef9 0x3123bec4670e75) (w 0x16fc3cd48858462 0x7943fd816c910f 0x13e43cf48898506 0x1b7634586dc9117)))))) (q (q (q (q (q (w 0x182c0b646098c12 0x17042df87a8911b 0x22461058266911f 0x39607282130491) (w 0x1e7a2ebc5d70d51 0xa3c1a946a989fa 0xaac1944893851a 0x9ac05a821c912b)) (q (w 0x1ad244cc267112f 0x1b5435846b58d82 0x10b417f82e68d63 0xaa401746d5884e) (w 0x1d2c0ce87889137 0xf0e3e483c2913b 0x227e0e181f904cd 0x20c2450c30508b9))) (q (q (w 0x11943b848a3810a 0x1af642586bc914b 0x1834453c6c70b85 0x15b2454c18d0006) (w 0xf942b645498a92 0x1ace36786b29157 0x170e2e285c30005 0xca22e2c1d70399)) (q (w 0x1f5c2b748ad8056 0xe3c22e47d78482 0x226c168803c915f 0x11843c5403d8352) (w 0xb461a482908353 0x15b22edc5db0c75 0x94c455463b84a6 0x17561f285d51157)))) (q (q (q (w 0x1632252c19d0949 0x1f342b748b18886 0x6f444d448f891e 0x111c422489b836e) (w 0x1662459c423108b 0x15142cc48b58466 0x109a45cc42f116f 0xaa400548bb8292)) (q (w 0x22fe101825e917b 0xca2460c39106ed 0x148c27948c38692 0x2316271859a8a47) (w 0x78a463c4cf0a4d 0xe642cd47f58fea 0x198636386609193 0x130c24748cb8c82))) (q (q (w 0xdb4216448f8682 0x1a563608694919b 0x233e28482a70655 0xf2a413c509104d) (w 0xa42468c029005a 0xb419148d38726 0xa7419048d5804a 0x236605783c491af)) (q (w 0x137a46dc2df0521 0xf2a26fc527037e 0x185c0f048dd8552 0x185e3fa851883c3) (w 0xa2400188a70c81 0x7ec10088a88c83 0x1fd610a824c8403 0x20b43b684690ed5))))) (q (q (q (q (w 0x229e2798594905b 0x632454c291072a 0x784121481d903a 0x237e16482ae83c3) (w 0x116622c828f08b5 0x1ab222dc0590655 0xdb41e248e18d16 0x23961cc853c91c7)) (q (w 0x1222473c36b084e 0xb241e248e987ae 0x1b437348eb8796 0x5a441d83a691db) (w 0x1f4c24445a78b4e 0x10bc478c16911df 0x109a479c423023a 0x5a247ac42d05fe))) (q (q (w 0x150a47bc47101a2 0x1b3c30148f9842a 0x16c43ed856c91f7 0x122247ec5470fb7) (w 0x21b436b48ff8fbe 0x10d42d884111203 0x45a481c4610b76 0x190201ac03504ae)) (q (w 0x12f216cc2d905b6 0xb9a16dc2cf058e 0x2416213842300b2 0x241e11f884102d9) (w 0x242611985390ac1 0x1232485c14704d1 0x5a2486c3a91092 0x19d2487c13104fa)))) (q (q (q (w 0x1054487867591f6 0x8cc13348fb8262 0x244e3e9848c9223 0x1bc19a891582d6) (w 0x9f40918168922f 0x11ec15383ca9233 0x15fc21a84149237 0xca40128626923b)) (q (w 0x104c40f8488923f 0x16c4304816a903f 0x174431e86548c13 0x1a2216ec00305ba) (w 0x85429f465591c2 0x2386420823e8d13 0x19a633487cb0911 0x1f2e1d3883b02d9))) (q (q (w 0x23fa490c91302d1 0x20f40b44923886e 0x122241ec28101c2 0x1b74336492587ca) (w 0x249e1d486dd8b62 0x23fa494c6d70b61 0x67c125492b8886 0x24be21a88fe925b)) (q (w 0x16c436686cf0dad 0xa2236bc58d0d9b 0x24c6197864b8c96 0x1212497c57f125d) (w 0x19b2369c6d30fb2 0xa04493466d8d16 0x176c36f47d981c2 0x24ce2d88263124f))))))) (q (q (q (q (q (q (w 0x1b7c316c63f0c59 0xf1249ac5b1047e 0xc8249bc3c10056 0x97a49cc327004e) (w 0xac41e0493b84e6 0x1f4c0b5493d926e 0x11ec1598324927f 0xa40d549418b66)) (q (w 0x5a24a1c2470492 0x19fc35b494581c2 0x251e144854d0c92 0x25263428839074d) (w 0x15e24a5c0b30491 0x83429f494d89aa 0x1914144494f8aa6 0x12e401682ae8c8b))) (q (q (w 0x1f9c25f4951896e 0x13342b947e7896e 0x16562a7859492a7 0xa224aac1bb09b9) (w 0x11b42d846498c92 0x8cc2b249578afe 0x248a4acc53d0a86 0x1b4c2d849238b0e)) (q (w 0xc54435848a8da7 0x232c144495b80de 0x19e24aec3651197 0x52c21646798d16) (w 0x249e49385b092bf 0x97a4b0c0e1047d 0x1f742454927924e 0x104a3eec43512ae)))) (q (q (q (w 0xf02480c5b11202 0x13342934957854e 0x2596037816a92c7 0x91a4b3c293062d) (w 0x22124b4c2490052 0x11dc4144885815a 0x233623a88cc9053 0x1f42413c47b104d)) (q (w 0x119c40647d18b7a 0x21f623b887c901b 0x22aa4b5c47b11b9 0x11b448748ab8b7e) (w 0x24b6076892c921f 0x200248ec4611239 0xa044a248018b82 0x240e2bf8902928b))) (q (q (w 0x175247dc58711f5 0xa0448345d58b7e 0x2436231890c920f 0x24ba48bc473122d) (w 0x119c490492f88c2 0x207e230881e9243 0x123a3eec4670fb9 0x173c001448f8b82)) (q (w 0x17462e880028b9f 0xa2e3c5c70005 0x172c00145c98b92 0x172e306818c8007) (w 0x632306c60f0319 0x190c144418d8c22 0x183e36f85b08513 0x17ea2d8c6db0b61))))) (q (q (q (q (w 0x1b042f945fb8d9e 0x179635585e48be7 0x17f22fac68b0be9 0x18fc2f345fd8d16) (w 0x17de31f85f68bcf 0x1a3a2ffc63f0bfd 0x1b1c32646118d8e 0x171e36485c68c7f)) (q (w 0x1722144c6c90511 0x1ae430645c98d72 0x190e35c86448c1b 0x17b2001c6a30005) (w 0x19fc2e745ed8cfe 0x191633f86488b9f 0x17ba2f0c63d0bc1 0x18f431945ef8c7a))) (q (q (w 0x174631e85d08c67 0x148a31ec3911211 0x11c44a24523860e 0x193623688fa8c93) (w 0x1f6233fc5bb125d 0x16ec3ee468b88e2 0x13d60ee84f48d1f 0x49c49d44df89be)) (q (w 0x1aae02b81cc8d47 0x1ae61348057029d 0x1882360c0b704d1 0xb8c21446c78b9e) (w 0x15b441f83a68d93 0x1b6e09286488d9f 0x150a36fc38f11c9 0x16d23ecc53f0722)))) (q (q (q (w 0x15417447dd8a0a 0x13d627a8526907f 0x37c06cc0d90ba1 0x15444a940df82da) (w 0x23ee436892891cb 0xdd2484c5d70a31 0x2e41ba492f8166 0x251602981cc9277)) (q (w 0x15024b6c1eb0329 0x70c488496f86aa 0x85c079824892e3 0x4741aa842692e7) (w 0x8541344975874e 0x25e615683ca92ef 0x25ee3fc884d02d1 0x1b3a4bec6cb0b1d))) (q (q (w 0x138c28c46cf81aa 0x3e4079800a92ff 0x260e1c885989303 0x2a4c2c0d5074d) (w 0x94c3674987804a 0xf6c06887ca8d9f 0x13a432286a09313 0x19c3fe46a183a6)) (q (w 0x2bc00547fd8752 0x2636015800a9317 0x139e27384e51039 0x15da40ec3550789) (w 0x10e4209498f8a8a 0x2e44a54439824a 0x264601383ca9297 0x1b4a1b1c8cb06c5)))))) (q (q (q (q (q (w 0x132a369c4fb0666 0x3ac1e248cb836a 0x114c148499388fa 0x2cc1bc499588a2) (w 0x13a24cbc3c90782 0xb1c29344e98d3e 0x8b42a6469f8596 0xda429e49998ade)) (q (w 0x26642b4499b8aaa 0x26762ab853e9333 0x232e2b488cb0ad9 0x6524cfc0b30015) (w 0x19f422249a183de 0x3fc4bc44458c86 0x25e6261851a8cfb 0x12224d1c2a30781))) (q (q (w 0x26962c786478c8e 0x2a4d3c8850235 0xb5c18a49a98046 0x12fc16584b89357) (w 0x25264a48488935b 0xf224d7c05b0399 0x20640b449b1855a 0x18b40fc823e9367)) (q (w 0x26de073800a936b 0xa5c1d249b981de 0x26f605c86c09377 0x14524dfc1d70d55) (w 0xa8c4cb44e589ca 0x31c40e4515851a 0x270610a8246903b 0xa424e1c4430915)))) (q (q (q (w 0x26c2224c44d0892 0x17643fc444d81f6 0x12dc01681a68bb3 0x69412549c58972) (w 0xf342bb49c781f2 0xf2403389669393 0xe343f5496782f6 0xfb41f482908fd7)) (q (w 0x26c607f89b09397 0x273625b82c912a1 0x273e1fa83f30521 0x1ed61c983050f69) (w 0x5b24e8c5630aed 0x109a087c093021e 0x156c2cc4137826e 0x275626084a293a7))) (q (q (w 0x6524ebc20b04d1 0x6442b149d98ab6 0x30408949db89ba 0x27761d984b68227) (w 0x13fc36e835b1375 0x154c2bb46dd8b06 0x277e06781689377 0x278618483010845)) (q (w 0xf2a2cac44b0b29 0x27844e549e3818e 0x12324f2c36d08ea 0xc1414849e79026) (w 0x154c108854093d3 0x272c4f2859493d7 0x279627785968b2b 0x24ee29e893b0a7d))))) (q (q (q (q (w 0x13724f6c2151285 0x15142ba49ef837e 0x142415384b693e3 0x1944142829a93e7) (w 0x13405085d105ba 0xe9420884130036 0x1fa41e4401b874e 0x13340d5404d8552)) (q (w 0xf5c4c240a189b2 0xb761a0848a850b 0x37a328c0b104d1 0x10a206fc16b0242) (w 0x143c2c647e98892 0x6a287c5470ad2 0xa744cb401b86b6 0x1f142874985851a))) (q (q (w 0x1a0c34285dd1096 0x6a242c4850d02 0x151c429401b8b06 0x27d63e684888a1f) (w 0x115a4fbc2890c9d 0x1af42b449f9851a 0x121428885130b1a 0x14b411f44858a8e)) (q (w 0x144e070816c8a23 0x152e32286b70a95 0x10361d3840d02d1 0x109a35ec2ff11a5) (w 0xe142a549fb816a 0x154429e422f845e 0x8bc2c6438586d2 0xc04293422f8b22)))) (q (q (q (w 0xb461a282d08a4f 0x6521a2c34911ad 0xdc41e248d783e2 0x209c41f832893fb) (w 0xa3c1fb483f854e 0x38448743f78516 0x13d629384f493ff 0x1a0433286730035)) (q (w 0x1aa447f401b8912 0x280632286b68a4f 0x4da501c3d50919 0xe341bc413786e6) (w 0xf240598956940b 0x1f9a503c2a708f6 0x14ca504c4b705a6 0x13b42cd4a0b8a8a))) (q (q (w 0x283e0db81a6941b 0x146a508c28f09e5 0x284e1a088010caa 0xe9250ac35b074d) (w 0xd6c3e54a1786b6 0x3440b647cb81a2 0x286e2ad85769433 0x166250ec0cf120d)) (q (w 0x7ac46b4a1f8aae 0x288e48f84be9443 0x109a512c0b906ed 0x7742cb4a27829a) (w 0x28ae1ca85629453 0x110c4d24a2d8aea 0xd6411d8206934b 0x187c249852f0a62)))))))) (q (q (q (q (q (q (q (w 0x139c2e985cb0d26 0x1961818064840f 0x9cc26484c7040d 0x15a43e8827704ea) (w 0x151c429858d0ada 0x1a0435885a90b46 0x1a143e286831096 0x8ee0938412840f)) (q (w 0x1d4a181c029133d 0xc7421643598a82 0x19fa18ec36f0796 0x1084195449387ca) (w 0x139a297c96b0552 0xd62263c4c70992 0x17421acc5450a8e 0x9aa264c129025a))) (q (q (w 0x945074531827a 0xe541c6853c8ba7 0x214e1c683748d63 0x24ba43bc0d110ed) (w 0xa341fe4a2f871a 0x28044cc43fb87f6 0x266610c826887fb 0x99a500c1dd0b35)) (q (w 0x1222518c26b016a 0x11b40b54a338d02 0xa7c1484a35824a 0x8242c0854c853f) (w 0x153611386210d6e 0x188615480810645 0x1ade15480810651 0x79251bc845084d)))) (q (q (q (w 0x1442124a39832e 0xb94190832b0f6a 0x15e44ed8576884b 0x28ee30e8a3893b7) (w 0xf2251ec2330439 0x78a51fc3c10606 0x5ea520c1c30c3a 0xf22521c0f50282)) (q (w 0x2c40054a05940a 0x10a41c789e8948b 0x8cc10d49e9885a 0xf22523c5430a7a) (w 0xac23f5c3290fd6 0x29261e583c50592 0x150a525c36d0a85 0x29361b6853d0466))) (q (q (w 0xdb4526821b0a85 0x123e1f2848e949f 0x12dc25f81bb034d 0x25ac1c683c894a3) (w 0x142444a4a538552 0x295615384be912b 0xcac19382c713d1 0x2966151829094af)) (q (w 0x92252dc2a714a1 0x92c0d58191043e 0x1df441981a894bb 0x297e18484569067) (w 0x15d2530c5990b2e 0x9244aa821f0466 0x1df40bf83ff0496 0xf2404c45f1012))))) (q (q (q (q (w 0x6040bf88091136 0x108419185090a0e 0x6a40a3852f06da 0x294c15483c912d6) (w 0x5bc22f8833000e 0x94c247403d8efa 0xa664fb8298891f 0xef41b388a10645)) (q (w 0xb94214817d085a 0x5ec07d80f50016 0x6a43be803d08be 0xf4403874e8a5f) (w 0x14ca404c45f0efa 0x15e43d148338d66 0xb3c379848f1137 0x14343be818106a6))) (q (q (w 0x3ac414870d085e 0xec41de83230efa 0xf41728429085a 0x6a4404852f08be) (w 0x1df407a80fb0016 0x14be101823c891f 0xf422f848f02f5 0x218c467448f8efa)) (q (w 0x228611985969013 0x290c07d88090f29 0x117c3be803d02f6 0x246a01ec1a9091e) (w 0x123e15388cf0fd6 0x1e7a3f5c2a70979 0x117c01e85b50a0e 0x1d3c0ce8794807b)))) (q (q (q (w 0x17242f1805e9013 0xf601e88a480bf 0x178e0128027097d 0x2a414c8290521) (w 0x5c422f81a9063a 0x2294042808302ea 0xf1201ec77d007a 0x2904346417587fe)) (q (w 0x118c01e877e8353 0xc760bf8106807b 0x257c1bb838f0851 0x1400481068efb) (w 0x257e4c0817a914b 0x26062cb81dd09e5 0x92c12380f91489 0x29061c7837693ef))) (q (q (w 0x230a521c5070b69 0x28da150c5070542 0x28da461c29106d6 0x111e14684471306) (w 0x3e44c1c1b70355 0x2a531c249048e 0x21444a4a6581d2 0x29a616582b294cf)) (q (w 0x1a22535c2c90565 0x1f437246898a9e 0x1b43754a6d80e2 0x2232536ca6d0e66) (w 0xcdc28d4a6f819e 0xa0c13f872e866f 0x29ce03e888c94e3 0x1c7253ac0e1074d)))))) (q (q (q (q (q (w 0x29de3ac87330246 0x1d8c39e81230e4d 0x29ee221848894f3 0xc5253ec0e1120d) (w 0x9e43974a7f8666 0x2a061ad881e84f3 0x2a0e140827d0e89 0x9e2542c27f0e9d)) (q (w 0xe3c1bc42799506 0xe642b04a83883a 0x15b2543c59b0b2e 0x26b415749f593ea) (w 0x2a26435848c855f 0x1582545c38f06e9 0x203c0e648c99192 0x166c0ec81cc901f))) (q (q (w 0x157a546c80f0732 0xd043b9455f9192 0x10dc39648c9866a 0xf9437e4a8f886a) (w 0xf943844a918e56 0x10dc38d4a938f22 0x23440168a04952b 0x2a5e19a848c940b)) (q (w 0x5ea54cc14704d5 0x5d2044ca450112 0x5d6145828f06f2 0x2a3c39084430f25) (w 0x1bec2a386f69537 0x2a7e0ec859a953b 0x9b2550c505092d 0x75c0ca4aa3843a)))) (q (q (q (w 0x2a9e2a78596954b 0x13ca334c6691429 0x2aa62cc85970612 0x4024b7c54512dd) (w 0x115a555c3c5126e 0xe644ca8305108a 0x15dc1698954955b 0x25542bc4aaf8aea)) (q (w 0x2abc2b18395051a 0x2ac627e851a92ab 0x2ace16180110071 0xd3e1a7828b06a1) (w 0x8cc488805704d1 0x2ad6199848a86a3 0xe228bc4c30a2d 0x123418b82c30026))) (q (q (w 0x231a01cc3350126 0x2ab42cd42c38a0a 0x1640a648c78b2e 0x8ee2c3823a955b) (w 0x109a55bc4cd0e71 0x10d439b4ab9827a 0x205640a81e49577 0x1b3a55ec5810b61)) (q (w 0x14242da46cf87b6 0x1cc42c08742957f 0xc8c2d983249583 0xf542bc87408647) (w 0x16fc3d84325879a 0x142426e4ac38b76 0xb3c2704ac58a0e 0xf541eb8712958f))))) (q (q (q (q (w 0x2b2e1f287069593 0x14e4566c0b9043d 0x2b2c3c24acf8466 0xf5c3b54acb9592) (w 0xb2c49e4ad18e0a 0xdbc0054ad38782 0x1dfc1eb870c95ab 0x91c058821e95af)) (q (w 0xf5439a4ad98496 0x216e42d880695b7 0x2b761e082cb0af1 0x2b2a56fc3350de5) (w 0x1042570c3cd0af2 0x109c54d4ae38906 0x177435d4ae5885e 0x1462573c7d109f2))) (q (q (w 0x2ba621788c5918a 0xccc2ee86d30d4a 0x26860f489a08da7 0x2ec0fc8545046d) (w 0x212c0ad825f0b1e 0x160413985fb0c6e 0x192c03985d08177 0x2bae199848c846f)) (q (w 0xfe22aec55d0521 0x148a576c28b051e 0xec4517452383ba 0x2a0e05b8a82945f) (w 0x20aa027c04f00c9 0x14144b1406588ea 0x201e23e88069057 0x299a467c47b119d)))) (q (q (q (w 0x6cc559496388fe 0x255e23d89568367 0x1ada1a2c47b0689 0x11ec31046b788f6) (w 0x14ae295854c8c43 0x143a2a6c47b14a5 0x11c453a450f8b6e 0x28562348a1494a7)) (q (w 0x10e252ac50914a9 0x15fc351443988da 0x259623989648d47 0x132401c46d1005) (w 0x11ec4c2404d88f6 0x144e2388512930b 0x2ad2533c4fb14fd 0x13ec19b4a758b82))) (q (q (w 0x29fe1f68adc866f 0x20fa2d3c5a90b4d 0x11ac36e483f88f6 0x123e23d848e88d7) (w 0x2b9a36ec50914b5 0x16dc47e4a5b8b7a 0x2626238898891fb 0x1f2a4d2c5bb1349)) (q (w 0x11dc52b446d88da 0x21de23888768f97 0x259a242c5ab0909 0x13e44bc496788fa) (w 0x6e230801a92f3 0x1b4a01cc4650071 0x1404646d388ca 0x1c084408b8116))))))) (q (q (q (q (q (q (w 0x141c1a2408d820a 0x4262bf8438820b 0x200a142c4630509 0x11a450b427d84fa) (w 0x10e61f68984868b 0x299a234c2810a25 0x119453a451388ca 0x20fe284883e9007)) (q (w 0x216a247c509091d 0x15f447e485b88fa 0x109623b842491fb 0x25e2242c5a10909) (w 0x170436949798b7a 0x26160ec84f28da7 0xa5c19a8071062d 0x107c1744a1788c6))) (q (q (w 0x159429f4a5780b2 0x8c4c845658fb2 0x299e1ab82d89323 0x1b9a53ac42f084d) (w 0x1bea559c1810682 0x1c7255ac779066a 0x128a56ec6e3066a 0x1c0d544a3852e)) (q (w 0xa5c3ce4ae7843e 0x8c1254aef8ef2 0x12e44d684e095e3 0x2bce23c85b4935b) (w 0x1b2646188450d91 0x230e2ba82330491 0x1e8a57ac20d048d 0x12fa57bc7950986)))) (q (q (q (w 0x8cc0ca42af855e 0x2bee261879495f3 0x151c3c34afd8a36 0x2bc0a74aff8f06) (w 0x2c0e09a800a9603 0x9a2582c27b0ec1 0x64c44886ab8d56 0x2c26141873a960f)) (q (w 0x166a585c0f10491 0x68424b4b0d89de 0x8544e08b0f8aca 0x13bc2af89e49623) (w 0x2c4e0ec826693cb 0x63258ac02b0205 0x6dc4e0427784ee 0x82c0ca4b1793da))) (q (q (w 0x9ac02c814e9633 0xe644ed4b1b9462 0x2c7623b842c93b7 0x24da58fc36d0a79) (w 0x47c2e84b2186da 0x2c645834b238242 0x168c16e4b25832a 0x7bc58c42dd8b5e)) (q (w 0x85413345af83d2 0x2ca63e687d0964f 0x8544e080290491 0x2cb658c82489657) (w 0x1cf2597c029033e 0x1afc0ca4b318666 0x2cd60c381f69667 0xf141e582c911a5))))) (q (q (q (q (w 0x2cde16483fe91a7 0x158259cc3db1429 0x15865548a871422 0x2c6a508c9e109e5) (w 0xe4c2bb4b3b883e 0x945784b3d8ab2 0xb3c166857895e3 0x15840ee8a86859b)) (q (w 0x2d0607b8248967f 0x2c6253ac35514e9 0x2d0e124824b0342 0x92c08c83b50205) (w 0x2c640df81b70af2 0x1b342874b4584d2 0x163a287c5b70afa 0x15e2366c41312de))) (q (q (w 0x28b626c896f945a 0x16d25a3c0ff0495 0x17744be4b4988ea 0x2d2e23d85b492fb) (w 0x15a25a6c4d512dd 0x16dc27384c707b2 0xf6c06a87d687b3 0x80c11f45b784a6)) (q (w 0x15c02d88cc8faf 0x11d423d876c969f 0x1dbc0ce874696a3 0x2d56280879496a7) (w 0x5ac13e81230e41 0x165c290857496af 0x14860f581f113b2 0x1c924ecc4c113e1)))) (q (q (q (w 0x153c2ba4b598246 0x2854424848696b7 0x1d82243c0d507ae 0x1c43ba4b5d8406) (w 0x2d862c2876096bf 0x1c1e07080cf0e0d 0x1762243c03d090d 0x16fc3f04b638b7e)) (q (w 0x2d9e1f287a296cb 0x1c5a297c27b0a5d 0x1c6a093c1270262 0x3443ad4b69824a) (w 0x1d225b5c7030e62 0x1c1e383870101a2 0x1e6a3a4c85d03c5 0x109a42ec755033a))) (q (q (w 0x11d41b688f511a6 0xb2c169806491a7 0x2c1728ad296db 0x1942a084a90162) (w 0x1af41cc86df1642 0x234c4668b6d0522 0xdb423a842711ea 0x200c03e87d48d7b)) (q (w 0x9ec2dc8abc95a7 0x2db60708240957b 0x2672493c27b124d 0x1f44444b6f8422) (w 0x15144e44b718a06 0x2dd62c7848916e7 0x7925bbc2970f29 0x140c3b848099012)))))) (q (q (q (q (q (w 0x2dee0e48b2696f3 0xf125bec2150a81 0x13fc18b4b7f8162 0x1b40b544ff852e) (w 0x19125c1c1311703 0xce42724b858876 0x10fc21d864a89cb 0x10fe21f8b84970f)) (q (w 0x1282473c8e70521 0x31c0b44b85833a 0x2e2e58c82469713 0x24fa17cc2f909d5) (w 0x122a275c48b023a 0x17445c34b8d886a 0x2e46221871e971f 0xc0a5c9c07d02d5))) (q (q (w 0xb941934b9585ca 0x13342ba4b9780fe 0x13a630684e89733 0x1c7a306c0c71119) (w 0x11dc2da4b9b8246 0x150c3ec8374973b 0x110c19a85d8973f 0x21b43664ba18e3e)) (q (w 0xd045c646cd9096 0x110c2ec4b8d8b72 0x2e8e2dc803d0682 0x190206ec0dd0b85) (w 0xe2c04d8015057a 0x122c2c782f70082 0x56c0b581690912 0x213440986cb02ba)))) (q (q (q (w 0x97c31c86350bfa 0x9ec13981230886 0x1062dd84670b02 0x22fa04dc4370475) (w 0x166217bc27b0b0a 0xe6c2ee45fd8a9e 0x10dc2ec439b905a 0x8f231ac27b0b0e)) (q (w 0x90a11ec2510332 0x37231cc1e702ce 0x66410040d781ae 0x3760e281c70336) (w 0x16620ccc0b90435 0x1c1c39a419b8aaa 0x806038876a838b 0x1b32416c7fb03c5))) (q (q (w 0x22fe2c084350262 0x160413d8131106a 0xa2433883e6906b 0x19c651c824a87cf) (w 0x255251cc06d0dd9 0x24ba5d2caaf0466 0x15041248419071e 0x23fa20cc20d0aae)) (q (w 0xb4c4f7492f885e 0x26724f7c61316b6 0x140c3b54ba7841a 0x2eae03e827c9753) (w 0x92a5d6c55b15b1 0x5b40cb8baf818e 0x10d44778b829763 0x17a5d9c5bb04f6))))) (q (q (q (q (w 0x33417d804503aa 0x57413085910192 0x17fc2ed884b1232 0x9ec34686830fde) (w 0x11609182730b02 0x1cb202fc4cd1285 0x1e2a0aec7290a8e 0x15f43c741d58afe)) (q (w 0x1646363820885f7 0x17fe3d884350f21 0x1dda00fc01f0235 0x1232363c79108ee) (w 0xcd43bb4bb58faa 0x2ede244848b07aa 0x4ca5dcc4770e8d 0x1b1a099c5c90bf2))) (q (q (w 0x172623486db00fa 0x17e60b687fb03cd 0x2ee2363c1d904d5 0x2ee6373874b066a) (w 0x1a04301884b16e9 0x2942c84b758c02 0x29b423b86ee814b 0x11dc3b8459180da)) (q (w 0x1bcc3c5806f1777 0x253426c87ba977b 0xf345194bbf8af2 0x11a45df86011467) (w 0xc8a5e0c0e1111a 0xcfc5c34bc38526 0x19225e2c489091a 0x169a470c0e111c2)))) (q (q (q (w 0xd043d54bc78806 0x2f2e08e8b809793 0x15dc08d85511109 0xbee2bf82fa979b) (w 0x12925e7c57d0f41 0xf344a444a5852e 0x154c4f5857706aa 0x1c5c23c872097a3)) (q (w 0x17625e9ca8f0886 0x23bc2344bd59536 0xf4c198890c97af 0x1ad45054295852a) (w 0x104c1e686770aee 0x2f66092835b103e 0x1bc24587d308d1 0x2dcc2994bdb866a))) (q (q (w 0x29ce2818a7296e7 0x2f340df82cb0075 0xc8c24483cd0af2 0x26cc300832d0d02) (w 0x28843a84bcd82d2 0x2f361088bcd01c2 0x8cc0fb8b9916a9 0x2f3410e81910326)) (q (w 0x2c6c00280510216 0x47413280b5029e 0x2f0258dc4fd073e 0x7c43a786f500da) (w 0x2f0627e81d7032a 0x9aa5e6c0e10e9d 0x1e625eec2111782 0x2e641e687890cd2))))))))) (q (q (q (q (q (q (q (q (w 0x64c11981f70aee 0x14041358bc10322 0x1d2c5ec87529783 0x2f745e080e10e32) (w 0x5aa58dc1f91636 0x9ac08e864911da 0x8cc0df819503ae 0x21341e685790aee)) (q (w 0x120458d87f911fe 0x15e258dc39f1536 0x11a426686011466 0x1d1c3b787730886) (w 0x140c28084fd0e3a 0x1c645dc89c29467 0x1774446868101c2 0x38453949c39466))) (q (q (w 0x270c3ab87791467 0x270e20084770b22 0x5fc0c481851636 0x2e6429b84b89637) (w 0x6743d5879d10de 0x90c1ad81970f5e 0x181443688170826 0x1e4c09286db0c06)) (q (w 0x38439681f91536 0x2bbc43784bc9783 0xc5c27f81970526 0x181c40b86590486) (w 0x2ad403784690c0a 0x3845e084770ef2 0x16ec2e087570df6 0x6240c28b1b0b42)))) (q (q (q (w 0x2c6e0bf873b03f2 0x1e442c883d517ad 0xf5447786da9783 0x2f763d4872717af) (w 0x424108835b0f59 0x12241ea872b032a 0x180c300886d0d02 0x2f8603686e297bf)) (q (w 0x2f7a5f1c6db08d2 0x2f743d881eb03e2 0x1fe424484fd07aa 0x2f8c300884d0d02) (w 0x2f0654d8ac31782 0x1d2c24487d31469 0x2f7e423871911da 0x2a6c561839f1782))) (q (q (w 0x2ef43f784689783 0xf542448bbd8d1a 0x6240c28bc097cb 0x1be25e0cb1b02fe) (w 0x2edc2448be787aa 0x1cac56e8a0297d3 0x1ec455a8a0297d7 0x280e5f48beb0886)) (q (w 0x11dc5018bbd0e9d 0x6145e08bbd8802 0x1cec58d8ac30312 0xf342bc4b1b82fe) (w 0x1e243c68489099a 0x180428084fd0d02 0x3842c88469111a 0x1c04389409783))))) (q (q (q (q (w 0x53c26684d705ae 0x15c5df81f7123a 0x1afc1348267023a 0x122c196860310da) (w 0x1a0424483cd0af2 0x15e443784d78c02 0x122428084fd079a 0x180442686810ff2)) (q (w 0x1fe24a0cbc117c6 0x1d2c51a884d09ae 0x250438c875711da 0x270c1cf8a9b0902) (w 0x250636d872489af 0x1e92464c8c90de5 0x61426b49c38886 0x135e58d817f0312))) (q (q (w 0xd6c3d789eb11ad 0x1e4c092841306aa 0x2efe39686bf1536 0xa4c25e81971111) (w 0x285c18b879d10de 0x2efc23b8779156a 0x180c303886d0cb2 0x1eac37d806d08d2)) (q (w 0x16ec2e0875701c2 0x6240c284d70b42 0x135e0bf873b1636 0x19225dfc3d50f45) (w 0x122434687ef0f86 0x1b325e0c79107aa 0xd6c3d6822f0d42 0x4940848b8d0676)))) (q (q (q (w 0xf4c1e7872b0df2 0x1a04245848907aa 0x180c300886d1096 0x1b365e08941045f) (w 0xf640e982f109d1 0x16342c78229036a 0x24741ac856d0ad2 0x212c3e2835506ae)) (q (w 0x1a0c342881f0ce6 0x1d2c24481250d02 0x1b3442387190eaa 0x74e54d8ac3073e) (w 0x1cb43ab8bd70f25 0x2a6c0e982f18f62 0x1cec5618bbd1586 0x6240c28b1b09ae))) (q (q (w 0x7543d241d382fe 0x1dbc19a86f086b3 0xf342bc88c9099a 0x1c921ecc48b0912) (w 0x6741ec84d78886 0x180440b86810486 0x1d3c07084690c0a 0x13a62cf81f90b22)) (q (w 0x1a0412181b10071 0x178440b85e50cb2 0x192c30286070c02 0x11a453e843d0882) (w 0x3840378bdb052a 0x1cb43ab86fb0ef2 0xd64200847709d2 0x16942cf810d03f2)))))) (q (q (q (q (q (w 0x6540f887aa8073 0x1ebc4d98bd10682 0x1e4c0708583024a 0x75439687570df6) (w 0xe435f859f1536 0x6140c4817f03a6 0x70c4888194852b 0x15e42bb81e709b2)) (q (w 0xf6446483cd033a 0x20bc340848b0912 0x1d3c23486070c02 0x16942cf86bf0b22) (w 0x130428d886e87b3 0x13fc24683cd0af2 0x18042eb86590d02 0x2ad403784690c0e))) (q (q (w 0x135c3ab86fb0ef2 0xa54200847707b2 0x5fc0c481850072 0x1cec0e985a50b3e) (w 0x2f943a5403982fe 0x2a6c178857f0f22 0x1cec2cf8bbd0b3e 0x6240c281d30072)) (q (w 0xe60bf8a7102fe 0x74e0f584d91631 0x2f643d342958af2 0x2f6437b42f18e4e) (w 0xa5417843d98dc6 0x16ec2448b8d079a 0x2ac2274c21503f2 0x74c17885e18682)))) (q (q (q (w 0x7e42dd85790982 0x13a434385d7042a 0x1b360eb826a85e3 0x92c2ba81bb1632) (w 0x2f2c17881191456 0xf64274868d0fde 0x7e410a820b0f16 0xbc62dd8189030a)) (q (w 0x6ec00583510329 0x46407685790aee 0xd4612482470d7e 0x27c429943d981ca) (w 0x19dc3d586b503a6 0x4945ec84130b82 0x1ebc396879306b6 0xf640fc821505e2))) (q (q (w 0x74e01c81851536 0x122446483cd0529 0x24b45a242958916 0x3940bf86cd1632) (w 0x474536816a85e3 0xa5434687ef05e2 0x16ec23b817f0312 0xc5a14ac18509ae)) (q (w 0x1f84446865b0746 0xa543d242f18ff2 0xe407281d306a2 0x1e4c2c187ae83a7) (w 0x2d0c3cc429585f6 0x5b427f86cd018e 0x1fbc32b8bcb05f7 0x110c245868d0d02))))) (q (q (q (q (w 0x1ca437b833500de 0x11dc2cf857d0eea 0x6143d28215052a 0xd440e980390312) (w 0x3620e9c03901ca 0x5ac0b4801500d2 0xd6c084867b0fde 0x1eb43c8864b024a)) (q (w 0xcfc1ea83cf0e56 0x5624584890676 0x1b34034c1b71631 0x5ac063811d0496) (w 0x1a343f7806d02da 0x2a0200ac215002a 0x1bbc37b83d5024a 0x2a6c00a86f90dc6))) (q (q (w 0x1dba00ac2151586 0xd4628180d98a02 0x31c08e86cd1686 0x13a6036816d02d6) (w 0x177427485030dd5 0x280c34686810fde 0x56561801508ee 0x1fbc32b811d05f5)) (q (w 0x1bc3468681122e 0x1bdc50183d5066a 0x15f423b87ad0eea 0x8545618015052a) (w 0x8bc0b440158f4a 0xf543958791024a 0x1fbc3e18168845f 0x31c11784890d1a)))) (q (q (q (w 0x2b0c54d81d50492 0x29b40b641d5802a 0x31c501868d0fde 0x494478422f8492) (w 0x1ec43c983d505f7 0x11dc54d81d50e5a 0x5412480c7045e 0x6240c281d31586)) (q (w 0x176201cc03902fe 0x288439e834109fa 0x1d0c2dd820b10fe 0x5fc01c873a83a7) (w 0xd041ea87a88073 0xb720eac48b0912 0xe2103c443040e 0x1e4201cc17f1612))) (q (q (w 0x12245db83d508ee 0x13a60af8268845f 0x10d433bc3350ed9 0x2b4243fc489091a) (w 0x23c62ec88ff066a 0x15d41c982d307f1 0x10d4334492d8aee 0x1c1c06a86fe9283)) (q (w 0x6409949f1873e 0xe9c1d480a7008e 0x1fbc33288f702da 0x28ae068868d0d02) (w 0x10d433f85010035 0x5b253ec76d0eea 0x2c6e0688a8180fa 0x23fc2818a7d0ef1))))))) (q (q (q (q (q (q (w 0xd042ec4bb7852a 0x2f061c08444977b 0x2a9a5e5c54f1275 0x125a5e8c5fd14be) (w 0x153c5ad893b09aa 0x2f5e1f9847708f6 0x2f6636d843711dd 0xe8633c83a10825)) (q (w 0x28525f2c5830f41 0x160c39f4be99076 0x140455b873c97db 0x14cc359892909fa) (w 0x1cdc39f835b0b06 0x14040ce88428d67 0x1cc06b88548e7f 0x105451a837f05da))) (q (q (w 0x21b415e87ef0826 0x24a42ec860f11fe 0x2ade092843712f6 0xdfc1768079046d) (w 0x104c20a8a3506c2 0x23fc43682bd0fde 0x10dc49485d90c1e 0x2f6211bc583024a)) (q (w 0x10dc00d436187aa 0x1c9200dc7a10e4a 0x2f725f7c7a1046e 0x2f763938751086e) (w 0x23fc3fc83a112f5 0xbee21b82fa8743 0x25ec3368405074d 0x9aa202c7f911fe)))) (q (q (q (w 0x2fc60ec85990836 0x225e0c981d9112d 0x87400481cd1461 0x2fce44b8aa90ab6) (w 0x99a5fac0b90855 0x106c13446ab8d56 0x1d242454bf78b36 0x166c135842f0386)) (q (w 0x140c27e87728e93 0x1b1c4d7842a97f3 0x1664134859b0c7a 0x10ae298844f027a) (w 0x1d543a085c90e55 0x172648486068a63 0x2ae055839d0189 0x3163d584350f19))) (q (q (w 0x1b1e37d84350ddd 0x1d0a1cec39d1109 0x4943c648859576 0xcd434749098e4e) (w 0x2aee2bf8ab6935f 0x1cf43c682370f4d 0x10f43254bfb8e4e 0x7c0d54bfd8882)) (q (w 0x2ffe217848a803f 0x25da51dca3b0495 0x161c1d04c01823a 0x161c4bd4c038262) (w 0x3843748c058262 0x1c6a603c8ed00da 0x1d143ae87691576 0x1c6c43c8ab69577))))) (q (q (q (q (w 0x13fa604c7450eba 0x1cea40ac19d102a 0x31c51d4c0b88fe 0x24c251dc88d0c1e) (w 0x213432d831701be 0x7945b8861b0746 0xf3c1e9807d0a06 0xe8e3638c0281bf)) (q (w 0x24c60b2806d0b22 0x28ea1d1c3a30ddd 0x1ffc48c4c0d8b0a 0x284a3ffcb7503f2) (w 0x184c5ad83cd0982 0x30462c08792981f 0x15e2609c1a115b1 0x21640054c15899a))) (q (q (w 0x306610a8b2b182f 0x306e3bd80e10e95 0xbb41e7812b0c81 0x19fc48183a1057a) (w 0x1bbc37d86c70d1e 0x16640fc8a0a983b 0xe84063842f0492 0x1b6435a835b02d2)) (q (w 0x2dca505c60f0fde 0x59c1348a1503f2 0x1cc60e8a0b023a 0x20e4377835b00f2) (w 0x2f7a0b3c6d90d6a 0x1a82505c719086e 0x1a862c6858f05ea 0x652589cb130329)))) (q (q (q (w 0x2ac244bcb13112e 0xf3424185790982 0x17f444b859a9627 0x2dce3578b12912f) (w 0x1aaa205c40b178d 0xfcc5e84bc78422 0x19942064bd18c26 0x103634686810fde)) (q (w 0x102e206840b0911 0x176443682ed0829 0xe82176c4331252 0x10363c78729024a) (w 0x9aa394cbe50f15 0x2c644a141c98392 0x14003814e97bf 0x1c7c11b8782829f))) (q (q (w 0xf5400d4c1d8ef6 0x2a00dc7a30f16 0x225a60fc14b0292 0x1c0a9489793a6) (w 0x16043b14153800a 0x10dc6014c218f56 0x30462c38c109847 0x10cc321865f0685)) (q (w 0xea42448381056a 0x180441c8681074e 0xf5448789210c0a 0x25a400543438262) (w 0x80c493464390b2 0x11dc23f87368cbf 0x1ccc23c876c924f 0x22845434c25924e)))))) (q (q (q (q (q (w 0x128e0ce84a2984f 0x166a614c5030e65 0x10d43c54c2b889e 0x14fa617c7a5185b) (w 0xc4a0ccc53d0332 0x38c06d82d915c6 0x11ac1d583d3079e 0x19e4336865b06b6)) (q (w 0x1dc2e740db8ff2 0x131453386910632 0x128c1ae80e3092a 0x1a5c1d283a9094a) (w 0x1fe42d8865b0cda 0x2a411e40e388d6 0x198c34d83650996 0xb662e6828907fa))) (q (q (w 0x15d2189c1f90485 0xc4c13343198aa6 0x11ae29b857486bb 0x166a251c17f0901) (w 0x6fc55244a588ae 0x128e20084a294cf 0x2de40c48a6d1011 0x2de45f2860f0c3a)) (q (w 0x1e2a251c4a308fa 0x13fc39c4ae388f2 0xbc453b44ff8e66 0x29b446484ff02d6) (w 0x183c3f781850312 0x2b8c178c5b10cb2 0x2de429084a30efe 0x10bc4e9889889ff)))) (q (q (q (w 0x23240f185d90386 0x14840c4817f14da 0x1e2a4e9c60f0c3a 0x274c27f8be588ea) (w 0x1e8227fc4a316f2 0x2d43a449d396c2 0x1aac2ad8bf3043a 0x75c44c4bf39552)) (q (w 0x2fcc619c1931863 0x274c0c48a6d1192 0x148427f872908f2 0xcd437244ff96f2) (w 0x2ee42348bf38e66 0x1fbc3d183d50fc2 0x30d65368b790c1e 0x11d43ae8b570e6d))) (q (q (w 0x6245368c350efe 0x183c3f78ae3030a 0x106c39b4ae396f2 0x474119816b0b32) (w 0x70c13582671132 0x6240bf8a6d03c6 0x183c30e87ef15c6 0x6a41354ae396f2)) (q (w 0x6a6217841b0912 0x8cc61ac8d70ac1 0x166c2cc81dd0d56 0x1dfc3d183d50352) (w 0x11d423c818914da 0x13fc571872913a6 0x1e7a0d4c4a316f2 0x16fc3d185c10a42))))) (q (q (q (q (w 0x16fc3d141a98352 0x13fe03e87708947 0x36a571c1850e49 0x2fbc39d40db852e) (w 0x36c3bf847d186f 0x1dfc519873a81b7 0x28ce3c5847508f2 0x36e5bc877101b6)) (q (w 0x30e60c982330d55 0x36e3ca80db0e9d 0x36a61dc57d0f49 0x1e840d48c3b030a) (w 0x30ee2dd87a481b7 0x1c9206dc1a901b6 0x1dfc1ad809b02fa 0x1cea0d4c76108fa))) (q (q (w 0x21b43b081a91756 0x274c30787ef1252 0x2de43a787711466 0x48c0b541a993a6) (w 0x30f65bc8c369467 0x12fc3d181a3112d 0x123414983d514a2 0x10bc32c8681062e)) (q (w 0x11a45ed86070c02 0x1cec23a83350efe 0x1d3c3b8878b0de6 0x2b6c5b248978b66) (w 0x1b943a08475066a 0x225a56dc7330e6e 0x6240bf8a6d187a 0x36c24c8b79030a)))) (q (q (q (w 0x61461b40db8352 0xe43bf489782fe 0x225c3c5847517b7 0x1e1a44bcb790b66) (w 0x225a5d0c6ed1742 0x36e3d081a901b6 0x1e7c0d4c5210f45 0x16fc2dd88978f4a)) (q (w 0x36c61ec5c1186f 0x6640c884dc81b7 0x184c2a78b5b07ea 0xf5407143f58a42) (w 0x1e543d1878b052e 0x21e45bc874f0ee2 0xfd423e84790efe 0x1bca071c0db092e))) (q (q (w 0x30fe3b0873b1706 0x31063998b830dd5 0x183c3f78189187d 0x310e5bc840110f2) (w 0x1cec392807d1465 0x2d5a622c7610ee2 0x1d743b6873700fa 0x2ee42348ada988f)) (q (w 0x1dfc29883d516ca 0x183c3f78c4708ea 0x285c3794adb94da 0x19643b88c498f2a) (w 0x11d43bf8c450c0e 0x6140c48adb10f2 0x125c1fa8b791886 0x1fbc0c28c4495b7)))))))) (q (q (q (q (q (q (q (w 0x2b6a621cb790c1e 0xfd425180db01c6 0x3112071c0db092e 0x2b6e30783f58fde) (w 0x206451a4c4b96f2 0x5fc6214c4d886e 0x313e55886f49887 0x6fc628c1b70971)) (q (w 0x315630987a298a7 0x311262bc3cd07aa 0xb6262cc8c91226 0x38452983a9056a) (w 0x2fac5dc82f3087a 0x20e4340848d0912 0x18043d187c5102e 0x311428685210c0a))) (q (q (w 0x315c39d818918b2 0x100423a84790efe 0x14a46218879030a 0x38c24d858901b6) (w 0xb660c98aa881c7 0x17045dcc5bf112d 0x2052071c58901c6 0x1e54379877f00e2)) (q (w 0x7ac5e38a20902b 0x1464539873c978f 0x46c5a984e3018e 0x10bc1e681e50b36) (w 0x17643f086a50c3a 0x1e2a5f5c5dd0c1e 0x204c2898803080e 0x101e35286ad0cae)))) (q (q (q (w 0x1e8c2038afb1561 0x1dc2203c79f0ee2 0x144e5bc874f102a 0x6f45f5840708ea) (w 0x1aac55481f7073a 0x5fc536818516f2 0x6245e389ef1192 0x176240ac0db01c6)) (q (w 0x166c217841b080e 0x27bc40a86cd03ba 0x23240bf8a6d16f2 0x38c06d8189178e) (w 0x2f445f88aa8880f 0x314a40ac54f154e 0x1aac55481f70a6e 0x69c4d64afb8b66))) (q (q (w 0x165c20d8537029e 0x1afc36681dd0b36 0x101c40a8afb031e 0x2f1c0bf81850b66) (w 0x101e06d80e30312 0x2f1c44781851029 0x38e06d80e3080e 0x280c203c7d31889)) (q (w 0x2bee2c087608837 0x2ad456e844311fe 0x2e642bb83cd0a26 0x235a289cb79109e) (w 0x6240c285130aa6 0x144e07180db03d6 0x21e423a841b0efd 0x2fae51a8c468837))))) (q (q (q (q (w 0x144c20dc41b1895 0x38c0c2818902fe 0x1eaa289c0e31876 0x2ac25f8c5c10b76) (w 0x1e7c62286070bae 0x15e426088c917e2 0x106c5f88c59079a 0x2fc40c2818902fe)) (q (w 0x144e07185130837 0x36e2898bc701b5 0x1dfc23a835917a9 0x6140c480391192) (w 0x38c28980db17e2 0x245a06dcb790b66 0x1dfc39283d50246 0x1dc43d1873b0de6))) (q (q (w 0x31345f280e38ec2 0x1bcc39285bf066a 0x144e3b887a30e76 0x269e07889a71615) (w 0x10662ab84190b31 0x29b40c285210a25 0x200a5eac18902fe 0x245c2eb86811626)) (q (w 0x170409186070c02 0x1bcc3928c450a26 0x1d843b8879f0e76 0x64c0fb4be594da) (w 0x166a625c1911887 0x2f545f24bff97fe 0x2f560c2818902fe 0x144c2c0844316e9)))) (q (q (q (w 0x1d843d28725188a 0x1e94392827314da 0x6140bf8c370ec2 0x144e5ea850d0312) (w 0x2f963ac807d0e61 0x106a629c1b70495 0x1aaa20dcbd50a26 0x144e0f58a210416)) (q (w 0x2d125eac41b01b6 0x3b4522814b0392 0x2d16072864302fe 0x79406f89e70c35) (w 0x1dfc5a2824b032e 0x8543c58b3f08ea 0x1c9432185c1189a 0x2de43b8879f0e76))) (q (q (w 0x29b4464818501ca 0x624625818902fe 0x37e5ea841b01b6 0x1dac4f3c44315a5) (w 0x3c43c087870e3e 0x2d160788735018e 0x122c0b58bd30e85 0x1b344268813023a)) (q (w 0x6dc0f281f70c36 0xe45a2824b032e 0x5fc0c488c914da 0x6145ea80df17e2) (w 0x36c5bc85b30836 0x36c0bf8b0881b7 0x37e2c2865e81b7 0x1c6a20dcc111041)))))) (q (q (q (q (q (w 0x20865ab865f97d6 0x2f5639885870e6d 0x122c21788c50fed 0x181c30085d70d02) (w 0x16142c087ae97d7 0x1da42be87648f5f 0x15fc5a847af8f5e 0x5ac6144c118ef2)) (q (w 0x30a630e87ef03c6 0x185a62bc4431005 0x9ac3a481c309c6 0x2fac0b5811d1212) (w 0x1d2608e826a8c2f 0x31663bc80410e39 0x9a25cdcb9b0eb5 0x1e2a60fc969183e))) (q (q (w 0x2adc3c64c5b987e 0x31763a887270e7a 0xd0437483a30dc9 0x1c921d1c1890bb2) (w 0x1cec3a7889706c2 0x61425183618f16 0x143423b877f08fe 0x36c23d85210b12)) (q (w 0x49c05d892898bf 0x1cc40ca87170e86 0x2232630c47f124e 0x2aec4988c031836) (w 0x3184498c47708f6 0x21e40fa81eb186e 0x1dfc0c28a9b0a1a 0x1e8255dc47708f6)))) (q (q (q (w 0x180c1018637106a 0x38413989190082 0x1d3c3b087a50e4a 0x2aec2d0878b0e76) (w 0x1dfc23f8477030a 0x36c5428c5f08f6 0x2ef65de86e49577 0x1b8c3738ab70ddd)) (q (w 0x10bc5de85d90682 0x6240fb81dd0b36 0x11fc542847718ba 0x1e7a55bc6a901b6) (w 0x61455b8c5f8b82 0x2aec06d847710f2 0x2a6c1d18c5c956f 0x1dfc23f8bf1030a))) (q (q (w 0x2adc23b887908f6 0x36c5428abb0d52 0x1c8460d89188747 0xf544974ab78eba) (w 0x1aac11985310b32 0x1fe442681eb1442 0x2aee0c28521150a 0x11dc55d8bc70e51)) (q (w 0x2aee1d180db08fe 0x1eb460dcbc70745 0x180c436841306b6 0x1e4409284370db6) (w 0x16fc43988750e56 0x11fc23b8abb0b3e 0x1dfc0c2852101b6 0x6a43ac0db08f6))))) (q (q (q (q (w 0x11ec186877f1836 0x61429080db08ee 0x21d643a85010b42 0x6240fb8c4b1861) (w 0x2f643924815902a 0x1e8c1ea878b0e9e 0x223c3bf8c0b08ee 0x36c23d8185102a)) (q (w 0x2f6a40ac8750746 0x11ec1d188150b66 0x1b462643a381b6 0x1dec3c088158682) (w 0xe4376871f0e6a 0x21d65f885b30312 0x249c38b84371779 0x301c13e4abb88fe))) (q (q (w 0x30243fc884d156e 0x11dc23d8c5d1576 0x11fc0c48185150a 0x303c3c74bd98a42) (w 0x161c2c2878d0dde 0x11dc5ec8bd51812 0x11fc0c48185150a 0x2f443d34bd98a42)) (q (w 0x180c436809b06b6 0x1cf43c6872713fe 0x2f642e087630ea2 0x11fc0c284770a42) (w 0x27fe06d847b0efe 0x11fc49384370e2d 0x2adc5f18a0a97b3 0x14c41ea88ff17b2)))) (q (q (q (w 0x11fc23b87f9109a 0x21e4251847b0efe 0x6140c48a8508ee 0x1bba4ffc9ff01b6) (w 0xd0442686e717c6 0x11dc3f087f91576 0x11fc5f68926956f 0x102c07087529577)) (q (w 0xd0430b47538b06 0x1d4c30bc6ef0b22 0x11dc5fd8ab71576 0x2fa45f1475388fe) (w 0x1cf43c687a701c2 0x11dc3a985c10ea2 0x170411b475388fe 0x1cd43bd87810f06))) (q (q (w 0x15e41e687530e3e 0x61423b847b17a2 0xf54298475388fe 0x31743fc8ab7109a) (w 0x1be2298c47f08ee 0x102c5f583d50682 0x282c5ee80e117c6 0x14c4605847b08ee)) (q (w 0x185c3c64531911e 0x1e0440a86ec8c2f 0x302c30b85310e3e 0x7c40df8753111e) (w 0x2a1423b847b13fe 0x11fc1d18189030a 0x11dc1b0453181b6 0x168423f81850b12))))))) (q (q (q (q (q (q (w 0x1dfc06d853109fa 0x1f821b0c0db08f6 0x15fc5de45318682 0x11fc493873d0e86) (w 0x106c498461797e2 0x2fc42d9803908ee 0x7c40c28a9b0c2e 0x2e8a30bc18908ee)) (q (w 0x1dec3c086ed0afe 0x61430b871f0f0e 0x11ec23b81f10312 0xd841d18a8501b6) (w 0xd840f886a886c3 0x39460c43618746 0x23fc1d1cbd51576 0x2c243a08bd907aa))) (q (q (w 0x11fc0c2852108ee 0x1b8c61186e88c2f 0x21e451d859100da 0x61423f81891612) (w 0x36c1b0861708ee 0x2c640768c168c2f 0x7ac30b80e5165a 0x2bd43d6461786c2)) (q (w 0x104c0f2835b032e 0x180c303886d105e 0x49421b806d02d6 0x21cc39587910df2) (w 0x148430b859f0b7e 0x65423f81891612 0x36c23b818503d6 0x16fc60e461786c2)))) (q (q (q (w 0x148430b87350f0a 0x65420c847f1612 0xd8423b818503d6 0x1dfa30bc0db08f6) (w 0x185c2d085010036 0x14840f581950832 0x11dc0c2847b061a 0x1cf200dc36101b6)) (q (w 0x300c37445a1977a 0x28ec2c8806d02ce 0x2f4439485a1081a 0xc9447f41679612) (w 0x300c5b483a0881b 0x10342d0c78b0743 0x157c2708b2710f2 0xa2c217818902ce))) (q (q (w 0x166c2cb839908ae 0x11fc62f8b09030a 0x77435481d71896 0x11dc0c4801b03ee) (w 0x20520b3c36101b6 0x1e043768b090b82 0x103638f87350ef6 0x11ec00d818902ce)) (q (w 0x36c23b818508fe 0x10dc5c186e28037 0x1fe41d0884d152a 0x157e0f8801a82cf) (w 0x2f641a083a30bb1 0x61423b873d0dca 0x1f4c5ab43a388fe 0x92a3a9c8010c2f))))) (q (q (q (q (w 0x6fc0db85790232 0x1c6c40a87629263 0x59e0b385870dd2 0x1bbc2c883d50ea5) (w 0x59c3ae878d0f22 0x59e23f8b0908ee 0x59c0728c190ac1 0x63c0c883a31262)) (q (w 0x11fc58481850312 0x157c1b0801b0d52 0x2f5c30943a381b6 0x21b4209835b0f4e) (w 0x24240368a350c06 0x1cf43c686f50e4e 0x167c2e0888f0fee 0x62423b8b090746))) (q (q (w 0x36c23f81850036 0x6242af840d0abe 0x36c23f847708f6 0x16cc01c401b830a) (w 0xe8e60580da8073 0x1d6c5c1827316e9 0x103638f87870dda 0x15dc43785450d41)) (q (w 0x12241ab83cd0af2 0x21b442586810826 0x28d419f86030c02 0x1b43928125189a) (w 0x10341d085010de6 0x6242868b0908f6 0xd5e23b841b08fe 0x16441398b7516ad)))) (q (q (q (w 0xd5c3ae87210f26 0x62458484770836 0x2c641ec435788fe 0xd5e0c2835703d6) (w 0x1c6c39583d51765 0x9cc41a43d98e5a 0xf543d687b10ece 0x1a04209848906b6)) (q (w 0x180c300863710da 0x1b41ec8125146a 0x1a821ecc41b0de6 0x22fc425840d95fe) (w 0x7e430183dd07c2 0x9cc5c18bb3189a 0x1d6c3c2806d0082 0xf6438f87870dda))) (q (q (w 0x185c117455f8836 0x1d743bd86ef0b22 0x1032117cb090abe 0x104c244837f1832) (w 0xcfc436884b0d02 0x5ac62686030c02 0x1e1c38f81250afe 0x10363bd806d0f0a)) (q (w 0x8bc07280390dda 0xe8c286818906ae 0x11fc58481851536 0x11dc00d847b06c2) (w 0x9cc3ff403981b6 0x1c9c3b183578082 0xd5c3c9455f8f56 0x185e20d875d0e42)))))) (q (q (q (q (q (w 0x1c7c3c383570eb5 0x157c27e86170742 0x61454d83a30836 0x11ec1b0847f1612) (w 0xe406d84770036 0x11fc584818510ea 0x36c23d84770036 0x6241ec43578072)) (q (w 0xf5447f43d9830a 0x106c1ec87910d52 0x61454d83a30efe 0x6c23d847f1612) (w 0xd5c01c80db08ee 0x11ec0c2803910ea 0x11fc584801b08ee 0x13f40b3403981b6))) (q (q (w 0x6dc1238015045e 0x62454d8b0903e2 0x11dc23f89311816 0x394206401588f6) (w 0x1b46268341045e 0x5438f877b0dda 0x61454d8c0b1262 0x11dc23d80390312)) (q (w 0x11fc584801b06c2 0x5600d8c3b01b6 0x6e2ad892d0b31 0xe62c185870ec9) (w 0x36e3848c050e05 0xe43ae85850f1d 0x1c0c5d586fe8073 0x1c0a0b3c7050e12)))) (q (q (q (w 0x17f2117c7090b0e 0x1c421abc54f125a 0x25321b0c7090b06 0x102a1d1c5b313ba) (w 0xf5c068840507ae 0x5b43e9880087b3 0xf642c886ef0f1a 0x2232202cb0907ae)) (q (w 0x1dec3c1806d0b06 0x11dc58484050dda 0x160c51d440588f6 0x1bb43bd878300da) (w 0x11dc584840501a2 0x101600a847b06ae 0xd84370806d1475 0x14841ab8187080a))) (q (q (w 0x11ec23b8b09002a 0x13bc2ab88d686c3 0x10bc3c0859b0b32 0x1d6a202c4891002) (w 0x1fbc13e816b1802 0x1bb403684050d1a 0xcfc1798bc0880b 0x1804340848d0912)) (q (w 0x1644377898902da 0x61c205c0d11612 0x55458483d90f22 0x1dec0c38404881b) (w 0x61c51c8a3a880b 0x1dec20287830b06 0x2b2c5848589081a 0x543864405802a))))) (q (q (q (q (w 0x11ec23b8361080a 0x6c0ca43619816 0x6e0c581ef03d2 0x10163c882fb0e55) (w 0x1d74091887912f5 0x36e06d83d90e42 0x1c2411784370741 0x36e06d80d10dfa)) (q (w 0x1c7c3bd89230eb5 0x922117cacb01b6 0x16bc13488591602 0x3443bf440d8316) (w 0x103411744ef8e1a 0x11ec58480150036 0x8be605847706c2 0x1e2a1b0c1f50315))) (q (q (w 0x54565847705f6 0x2c2439284ef08f6 0x13be00a873b08f6 0x13bc2afc5210d51) (w 0x2c458a44ef845e 0x1eec1258247097a 0x1d4e0f881b7037e 0x1bcc036846d0f41)) (q (w 0x102e20587908f1f 0x5456584190f1d 0x2b2c58485890816 0x1dfc00a870d002a) (w 0x1d4c35481eb032a 0x540aa85b3030e 0x13bc117847b08ee 0x8be117855f0e76)))) (q (q (q (w 0x2c6c205c3331225 0x157e584877109df 0x1f419981231229 0x1bf438787050e06) (w 0x1eb65cd8b928f1f 0x1d8c3d3858514e5 0x1e3c2af80d10ee6 0x16bc60f47ff9612)) (q (w 0x1e0c2c286d2902b 0x1ffc3b587810eb6 0x7bc0ca8419102a 0x2b2c1b0818b03d2) (w 0x1b4e2408b09002a 0x1b4a3c1c2970f2d 0x1dca00dc0150036 0x13bc3cf455f8abe))) (q (q (w 0x1dda2afc55f0da7 0x2a4a3ffc70507ca 0x1ffc03e8333189a 0x208243aca910f82) (w 0x83412448219612 0x8dc17d8775018e 0x122211bc71d16a2 0x2fac34083330fee)) (q (w 0x8dc03e88210c02 0x65443a84751612 0x10340c581e903de 0x11d4584801506c2) (w 0xfa452f42378036 0x156c2bb85990b2e 0x62c0f481ef032a 0x5400d823708ea)))))))))) (q (q (q (w 0x1d9a00dcb790e76 0x59c5d5823787ca 0x7921f4ca930ffe 0x208630e87ef1762) (w 0x21d60ee88c917fd 0xf9437048bf83d6 0x122c3ff83350df2 0x144c4e949098912)) (q (w 0x10bc2cc85570c1e 0x7dc29081951212 0x61c34688bf002a 0x166c4bf87c0917f) (w 0x122c1e6842f0af2 0x7c40df88c9091a 0x208434686af117e 0x2c2400a818714da))) (w 0x6e39d8b790036 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(10,14966530142),(13,76472786266324308916699230),(15,69521204377977576959950996),(26,84629271881429188815798289),(28,133055538217083),(30,95),(32,562982392370028573),(34,58654781771952103278267403278370414608),(38,8781623074816718921863),(39,111611974123661),(47,9187564044322940010664),(50,1094495120471548102),(52,842273747646120103),(68,549707643727069530858540056710),(69,113260302041231),(70,963870386419859607),(77,12765570287405265018909),(80,1121528814004134022),(82,34456525915544701768908806),(85,1103480875222524053),(93,8458212977707206202497332785946650),(98,1135039062123348061),(107,1751930493697449994),(108,126457662529614),(109,36225235799608472908373528770085634079),(110,265742618007527463),(111,316947410733078338533331492890),(113,5030567482308971018499910290899006),(114,102816619372691),(130,1085485721589465289),(132,12765709898993713274909),(135,47525417897482564647562625252078002190),(137,46528578015425499687696590346813325320),(147,711654509138894875),(153,27202970889757340920266758),(155,8966117539901095518355),(167,981871590655615111),(169,981886983952621703),(174,9298248970029465772060),(176,121508115734677),(179,86446239810705911780147224),(186,5030636811788055126606656084033682),(198,222104838832168),(204,9003105606937009897652),(205,139104530170069),(212,16980516984),(217,1188999232510689289),(226,7896026205551489368087),(228,102815948292235),(233,41874475130960892497310652042355916817),(234,871584749912737488353924669457),(240,33247747683392912403775510),(256,963883575726448655),(259,309521584070648503351145373713),(279,76472786270827908544069726),(283,1116994968142430233),(285,104575551798932480008347677),(286,11437526295343385690153),(315,14905532195049333653533),(316,102266796490815),(318,1288079525166702606),(322,1540278906819895321),(324,216059672625224),(330,138554707230843),(332,25995004526041467670028294),(335,1040448076048335047),(336,8892330556458223648903),(343,71939609680763667063554182),(353,1085497268072218825),(358,16711819465),(360,132505379938511),(364,139104597442741),(365,1071983718934585510),(366,1585329197415915537),(374,316949526353262681178025476122),(376,2676402517832635851253833985024935536118915134),(379,11585073225236054728730),(380,4575283473772280610860),(381,316941063171522066429069467670),(385,116009685147786),(393,11437787504121773080598),(396,136905507012789),(398,7896026206101178564742),(401,936862535504150670),(402,1044921980941951006),(411,13577380161131920351249),(417,1427412407982648328097551884919801327193866256),(418,12618090910408166268998),(419,116562259992721),(421,954876934080757899),(423,131955422773392),(424,15436726383),(427,1139547611231600792),(428,16913219707),(430,93698650868063353616777238),(432,132501755625624),(433,34457559077345613054541842),(450,1121529913046393045),(461,8377204684620564463289406258331710),(462,134702188167317),(464,253196003531546542562200220888593603215391),(465,75264192600716641060970665),(481,67103316034431699526033558),(492,316945898985494513932883451929),(499,36271058496239748084465688),(500,5801383230797921355177324500951071),(506,130873820869598379076468798),(507,136354006221005),(509,136354006220952),(510,62476312257366017395436919340032163912),(514,41210489820901970435078717709526229014),(515,106695304477305795582345278),(517,10589007621190301974607),(518,8043622689883601207448),(524,9335146998616393441461),(525,138553096355963),(530,71939166918371302432096395),(533,1139547059864952989),(540,9187568539678377894089),(543,222659493994568),(546,37480131907821365445066780),(547,1139532766214004890),(548,121510733349021),(550,8523395679932774604935),(556,138553297944732),(557,71939277553793147855814795),(564,1288077325875011598),(565,1121529913449144499),(566,284753715345052500267926495246),(578,2535603294400293739227754491740222),(579,34760011924705551545983001),(583,1040449725315334286),(585,4612231014461546676249),(593,2031745),(594,9335115470670088732828),(611,37783396483989687744757812),(612,1842004685268148230),(619,10470006877),(623,623996742093050392255105958088),(626,111225898334040836929290317),(627,37783101318056363772248104),(628,121508585685149),(629,383800101273097814360059011086),(631,2596428232129296089964736304898073),(634,9298244511517264969931),(639,13824679951),(647,309521584070634995852744572988),(648,767558189680284468151704805398),(649,16174768311),(650,73148535482366097423524041),(651,111225898316026438419841127),(656,16980582641),(657,1941713),(659,72540272092851457888026686),(661,14905523218638552064018),(663,11437499272096421175334),(664,316949526464015204864326352913),(676,113643749955256794804297784),(677,36272091640008665385730100),(678,968391031765778567),(686,1139545409590984885),(687,39881018441153569940013630401410228249),(688,9335169527061635563692),(690,9298276039463032750258),(712,8227959504786461810703),(714,9335174031209609765079),(720,296757131670333187130121520012153051398175),(723,37177715971965069641859094),(727,102816619585681),(728,15643415502335595233342),(731,316949223900415307494430392345),(737,213856219643910),(738,1400970),(739,216055242899462),(740,10589007621191375880272),(741,213308745809960),(742,220457719136328),(743,222652312666118),(744,224851335921670),(745,12215181455),(746,4464634533977390506009),(747,3481969),(748,38690127728669760953122878),(749,3547451),(750,15237587132713985097790),(752,1657395039200673809),(753,1071983720074961031),(754,3481873),(755,3547409),(758,3318037),(759,3350805),(761,3449113),(762,3514649),(763,3547417),(764,272375220687130041480548368398),(765,3416349),(766,139104933011676),(767,1135043460169924701),(768,3383583),(772,316949526353262665232019570702),(773,10589007626139178090558),(774,373896581991913512778474971150),(775,15938563407514948059198),(776,3187043),(777,139104933011672),(778,3383599),(779,343046002499700639282416257201454485028895),(780,11179303436497883742270),(782,3547439),(783,3186995),(784,7933036814230610911367),(785,3383607),(787,589326561757607511419474018438),(790,3547447),(793,3350841),(794,38689684934752747813036061),(795,3416379),(796,51513710396731341901845294067480780827),(797,113643749955257344559865881),(798,136355885244595),(799,3187015),(800,3099395317538511470598),(801,102816619577490),(802,222656742391880),(803,1715941833081323608),(804,1288077325875011610),(805,224306009833544),(806,3394610777814538117142),(808,102814673199251),(809,3099404326940615180298),(810,3023201),(811,3383631),(812,3481935),(813,3514703),(815,389319253399075680964821130741035219279886),(816,3187027),(818,3383639),(820,316947410142773538019747749910),(822,3514711),(824,11142657661723132542990),(825,3383643),(826,2842911),(827,981897974504890385),(828,3514715),(830,8523395679382683443335),(831,563010432668467262),(836,9335174031210079281335),(837,316949526353235657380768178207),(839,4612181464419546939423),(842,3449191),(843,3481959),(847,1085498367919333575),(848,63140926257734657715737494368144728136),(849,94905288935628472513347613),(851,3088753),(852,1966191),(853,12550815916),(856,133605831155925),(857,2776772209266429383310842654516362390788259870),(858,3449203),(859,8781618567368733237383),(860,65893357053015609914392722),(862,1094502817254269082),(863,12550815917),(864,116011027546259),(867,1135026962529230864),(868,76473524208164645364777099),(870,12550774938),(871,316949224343168704206558650393),(873,4868095245939461738855075422658585),(874,8191340772507981660298),(875,2596457951153752797660602337820734),(876,15495841549745918820414),(877,10551947485560401289245),(878,8523413693780991590534),(879,133605831188693),(899,963870386016215063),(916,16242131067),(927,38690127697144561548058638),(932,12550750235),(937,71938982297785634728902767),(958,4908892835657731691631724427624587),(961,8855473044873370263623),(967,326705303637906856023938568891782897328152),(982,5801299041201998303623473971839007),(983,138554706968699),(985,12322920481182758551622),(986,14832836817),(987,8781650092016033448017),(988,8781650092016033931406),(989,16108011631),(990,11142328850567259217937),(991,1117019161626460249),(992,1117024659184681049),(993,12550815771),(994,3449209),(995,1117012018828288152),(996,119311441690777),(997,8781636581217151434894),(998,3088737),(999,38690090862203211029807160),(1000,13872496542763753201752),(1001,2892063),(1002,13023824688490857283598),(1003,93695994050526330485137430),(1004,133605831123122),(1005,2596450523211285630467598665105464),(1006,16175128798),(1007,13023977843868838903870),(1008,38690127728669760684687422),(1009,1080990364070625361),(1010,1080950781651853342),(1011,74962256325246109491986630),(1012,8191340768109532520602),(1013,8781695141207319634086),(1014,71939277598836844201033870),(1015,3547423),(1016,11142328873108589961258),(1017,12550619179),(1018,1094477526070509718),(1019,1080983767806247005),(1020,15790989454925271646270),(1021,2482463),(1022,56829324582999071886902887310164148239),(1023,1117005967486820430),(1024,1585329197550338065),(1025,193521630543951),(1026,1094477525801844870),(1027,968374535870169230),(1028,11142869348497805000718),(1029,8523395679932774670486),(1030,1288059732078305294),(1031,139104596877450),(1032,1139547611231568050),(1033,3514721),(1034,120409074098321),(1035,3449143),(1036,1292603468108496976),(1037,707150362641645626),(1038,999917878961135639),(1039,38690127647603318124593178),(1040,130872971977062226076098574),(1041,2842939),(1042,2580767),(1043,1040449725382910154),(1044,9335038906177552973978),(1045,1121528814205984976),(1046,1292593570355953678),(1047,3481903),(1048,932332543839166598),(1049,15385134060407697850418),(1050,69292378558581835830655951012748550175),(1051,10588710352276196474902),(1052,3449175),(1053,2810143),(1054,28413003779752412666126362),(1055,8523377664984039940300),(1056,2547999),(1057,38690127728669758939512846),(1058,139103053766856),(1059,1117010367546597430),(1060,2892119),(1061,3416445),(1062,3514655),(1063,136905573982361),(1064,1121529912374952103),(1065,981904030141407378),(1066,213310893555784),(1067,1621356895795740712),(1068,12550815883),(1069,7932942225441410891910),(1070,1117019163639873575),(1071,1818735),(1072,16040878287),(1073,986402131471908998),(1074,842272648134213766),(1075,1139547611231699122),(1076,911196410071603479716364419096),(1077,2892111),(1078,3416411),(1079,9298280537558256320614),(1080,1139547611231748312),(1081,136350046101534),(1082,871586261070363330845527244894),(1083,26599578080276728162492430),(1084,14631256187),(1085,12483543103),(1086,990912328639307915),(1087,871575681714711798665429319697),(1088,108203325476542386792874022),(1089,465561777557613557982161667958307903684622),(1090,1135026963468754974),(1091,136354877939814),(1092,4058707055473875664910),(1093,16107036775),(1094,316949526353262665232019537934),(1095,16644964481),(1096,102816619602090),(1097,131955691233424),(1098,8523395675534191083655),(1099,8322482288),(1100,1089973926376145066),(1101,15571026040),(1102,1035947773277192231),(1103,12549775403),(1104,139104060088499),(1105,113810124980367),(1106,963870386017198219),(1107,9335151511562272473260),(1108,76473413518691904609910956),(1109,1693419988129865753),(1110,71939277558301695017074823),(1111,1135028616293875868),(1112,114852675792889672658419741),(1113,9335052420824927125704),(1114,139102986346675),(1115,16980344949),(1116,16979501149),(1117,8191345281055680061587),(1118,968387732693991562),(1120,1103514963975757970),(1121,1121523862846480534),(1122,111230510447909475455975504),(1123,139104060317896),(1124,131955220938833),(1125,7627077366491404415415201427030088),(1126,1094495120404332698),(1127,1040449725315760270),(1128,999917328870465671),(1129,1094495120403939478),(1130,8191291231262544814215),(1131,16174710956),(1132,8191327264458147061907),(1133,986404880519880904),(1134,8191322758109539254407),(1135,977398780709625990),(1136,26296424225115143592468506),(1137,8966117539351138853014),(1138,9187573055923462799573),(1139,73450582469829566572069018),(1140,12987084340327048994841),(1141,999917328870744214),(1142,819734300642762767),(1143,1292603468108496984),(1144,35561027439997313914768445326550876177),(1145,302207133701984159020817775714165172985878),(1146,999919527894032538),(1147,10551929457416385806361),(1148,1094498968359362743),(1149,12802616914984324284478),(1150,309521584070634995852476137528),(1151,38690127728669760953188414),(1152,2596450519885927888721682251628570),(1153,4612181464419681255486),(1154,8191345281055680217292),(1155,28411823044005510452002830),(1156,871584748658467005222938722396),(1157,120409074057375),(1158,4722762847470978908182),(1159,1288079525166702614),(1160,134702725243050),(1163,38688873210443563975000081),(1164,10551960980964509982742),(1165,1040449725517127830),(1166,1558314196654440474),(1167,589326561757607511420078112912),(1168,38688873214947163602370582),(1170,12987084355170590228505),(1171,122609438769182),(1172,15348267597156242407486),(1173,316950433490421309162979311645),(1174,1121530462466654360),(1175,66797874449690765535412286),(1177,2596450519885927753596099096821786),(1178,2596450519885927753594450164989974),(1179,999917878962176135),(1180,8781650092566125297799),(1181,9003105606939157643476),(1182,69521425955105635693084872),(1183,13023824688490857316366),(1184,316950433232094832887740424214),(1185,126456119574696),(1186,11544125583),(1187,37481017459623294560436276),(1188,38689094629933541055152150),(1189,14161469587),(1190,136904701575337),(1191,1121529913046130869),(1192,71939646596776410226475208),(1193,1121530463808970968),(1194,76171514204273412018700455),(1195,1040450275608510671),(1196,9298276039463033012434),(1197,2596420804489207920110480000278545),(1198,34457706651298202730954770),(1199,8191178614880360054922),(1200,93694961032856553415655455),(1201,1040445877024710791),(1202,10551893428619366842385),(1203,55499650356856903830861492215396040783),(1204,12282380423),(1205,968389382498336903),(1206,16174710952),(1207,1135044011537268916),(1208,134702725242923),(1209,133602944999571),(1210,6937133796325314169927653866561558),(1211,133603213631642),(1212,1657391190909968464),(1213,316949526353262665232019570710),(1214,2596457951153752797652905621962812),(1216,139104597442764),(1217,15436406918),(1218,131957301805227),(1219,91819019985034),(1220,36573216146140614382264334),(1221,85222285721734),(1222,109411541598346),(1223,16711876725),(1224,999917328870269063),(1225,972895731106177177),(1226,139103053611165),(1227,73148203422957272563351750),(1228,133603213394067),(1229,1139544311555875029),(1230,1139544311555596466),(1231,116008611299462),(1232,1474705),(1233,8523395679932775022793),(1234,37783433390980386567716893),(1235,65289927314005407328051336),(1236,83022926962826),(1237,100952795811363103592538126),(1238,74962256325246109491724454),(1239,37782990556524378771939345),(1240,8523395679932774801543),(1241,316941063208379525779469582358),(1242,15975686546254390026262),(1243,968358042658750598),(1244,118207768879242),(1245,136905506881717),(1246,14161502355),(1247,1400987),(1248,133603213631654),(1249,16912195613),(1250,8781695141208057626792),(1251,127005875232903),(1252,16712106073),(1253,136903762043084),(1254,71939646596776410427867342),(1255,136903761952921),(1256,9298280542512233480372),(1257,16241868923),(1258,13208918155969268596774),(1259,102816619602074),(1260,16711065705),(1261,5111783788315420822729688700616904),(1263,86441664369585258934517785),(1264,1067475172176052429),(1265,999917328870719511),(1266,9335169527061702672557),(1267,309519165444092886313865551894),(1268,8191340771957957787802),(1269,1121529911972421813),(1270,1094501165839081640),(1271,1139547611231813862),(1272,6715326495140123959319),(1273,1044962122311327951),(1274,38690090862203211298308152),(1275,100616455315594),(1276,995415378108162204),(1277,8191345281055679996051),(1278,8966117537701803770003),(1280,16980345005),(1281,7140032177226189398194074076037207),(1282,599230082440861446846909923463),(1283,1040450275608486035),(1284,74962256325246109492125894),(1286,139104395952333),(1287,12215181446),(1288,8855504630552760828076),(1289,38689795687281931873615889),(1290,12618090910408166268950),(1291,12322920493827679182865),(1292,86441664482179097909469198),(1293,139104932790453),(1294,28411823044005510452027406),(1295,139104530170037),(1296,1974452),(1297,4827785482279747506044259848667280),(1298,1089988771796639923),(1299,4503239691824393495605553306681482),(1300,16980541613),(1301,58654092083367962798313032790453747737),(1302,9298280542513910939817),(1303,119861331779735),(1304,12550750355),(1305,86441664369587457957797902),(1307,9335052420824927109274),(1310,1103514961828012178),(1311,8191327264457341853834),(1312,1089992620221554834),(1313,16175055055),(1314,98416425255046),(1315,8966135548799832473746),(1316,69521425950599287017750662),(1317,1094498968963571890),(1318,1094498968963571893),(1319,73450582456316567458594962),(1320,8781690634857772138630),(1321,12617969311018801094687),(1322,1040455773166624934),(1323,121509726740635),(1324,1040449725651321031),(1325,302093943871829718097587798078),(1326,73148498426729117535846534),(1328,1139544860774793372),(1329,126456119574687),(1330,716156463526068362),(1331,15637840043),(1332,1049465171377447046),(1333,1035947225669755014),(1334,113260302041103),(1335,2596450519885927753593898798358542),(1336,12215107647),(1337,38690127656603918564319254),(1338,999919524135018579),(1339,7600896314770914394139),(1340,8855274911783164182555),(1341,12987084357369613451293),(1342,4908882928205235308029700744003646),(1343,1121518367436062921),(1344,10551960991961706651670),(1345,133055739748507),(1346,1491007),(1347,1139547061408858292),(1348,1508776250222248016),(1349,995415378779332754),(1350,139102516502666),(1351,138548934844507),(1352,1116978479696125980),(1353,1117012564556595289),(1355,12987084340326780493841),(1356,120409073991839),(1357,138553096110173),(1358,9298248963432396005392),(1359,139102986281131),(1360,16175194339),(1361,73146911988722732079726738),(1362,12080996520),(1363,139104933011692),(1364,139104597442732),(1365,549710667370013839713662861458),(1366,7490215850328657715346),(1367,1121530463741853863),(1368,1657395039200673872),(1369,819742550939803702),(1370,1135020365459718225),(1372,8191345281055680061597),(1374,15643401986588910796859),(1375,15503966415),(1376,1135009371282956318),(1377,16913465473),(1378,1076488417939357864),(1379,1117024664621293736),(1380,136349643120727),(1381,136353804386393),(1382,1089987120784113843),(1383,134704335896755),(1384,963883580156223566),(1385,34155622806373732169539606),(1386,986406530055225478),(1387,14362542169),(1388,1089973376687440038),(1389,4178636939805184104252075915591742),(1390,927827294809628700),(1391,9664340047),(1392,127557711364185),(1393,1253404),(1394,9298158927726081425501),(1395,73148498426727470214742183),(1396,111230510033570063199215696),(1397,12987084350772543684687),(1398,119311374590104),(1399,9298194954321929101383),(1400,12282093703),(1401,15973703839),(1402,133602945179814),(1403,136354877808745),(1404,134702188298408),(1405,12483272827),(1406,111229661483347070807818320),(1409,842259452384067718),(1410,1523775),(1411,102816619602098),(1412,1294399),(1413,118209782366361),(1414,139104395952301),(1415,623996742166589643080634540199),(1416,76171477315259724014715049),(1417,13577925104933773484121),(1419,133606099345591),(1420,842273747646120104),(1421,86441664482188445838729241),(1422,986403781008244890),(1423,1099011914909573335),(1424,8966117539351138852999),(1425,1841989291971141638),(1426,102816619528360),(1427,133603213631658),(1428,13023946315373113827416),(1429,133603213631623),(1431,842273747176317063),(1432,1080950777423978526),(1433,102816418250920),(1434,131952939434141),(1435,1117012018828206232),(1436,103367622207080622914215958),(1437,66800641754068787391594651),(1438,139104932831445),(1439,1139547061408891060),(1440,118209782366355),(1441,1040434330542112918),(1442,343044506874809030812217223079389817389118),(1443,118209782268039),(1444,15973703895),(1445,15973671119),(1446,9298280542513239851177),(1447,1094495120404078731),(1448,122609975640142),(1449,1035941176207327271),(1450,1884271),(1451,708167594684214037983493611534),(1452,85765866643483),(1453,139104933011688),(1454,102262299353139),(1455,1089984367171870735),(1456,12483256435),(1457,36876702105759669771960382),(1458,36876702105759669503524926),(1459,16643727385),(1460,6862891406993494630427),(1461,7896044219949998620695),(1462,93694961032856553415557151),(1463,1139544311555645621),(1464,423381798232514582),(1465,15939108346368596090969),(1466,710652842905008788357807571004),(1467,126449676312647),(1468,1687663),(1469,1094477526070567051),(1470,1099011913835569335),(1471,8191327264458147258515),(1472,10551960982613777399825),(1473,86441664500193498298048529),(1474,13208364209916567371831),(1475,224308761436232),(1476,10552217705386803978266),(1477,842273747176325286),(1478,12987070839973661597713),(1479,4612104892776360001542),(1480,963856090553622614),(1482,8080624277619236724887),(1483,71939277607841844432085131),(1484,136905574195431),(1485,7896044218846057586715),(1486,15973703887),(1487,8966135553199758000274),(1488,343040185869605681261784285454787555221566),(1489,37783433377478382033543185),(1490,76171514204273412018692263),(1491,1139544311555612853),(1492,117661569507414),(1493,1288079526509109279),(1494,76473745672688964753350822),(1495,12282282007),(1497,37782400260718967667286033),(1498,316941063060805573189793136654),(1499,41875590750153055231638342710216810558),(1500,8658059376),(1501,14967070798),(1503,16643727447),(1504,37480131907820815689252892),(1505,936862535503691847),(1506,123323420685049545433481233),(1507,16309428411),(1508,1135039055814860817),(1509,76473745663672971553325268),(1510,100061396852759),(1511,16241369211),(1513,9298163401636813971486),(1519,1035930730914742440),(1520,702640708787601423),(1522,927843788423381007),(1523,1116971878398484496),(1527,599210131843950954100799553567),(1528,16913399937),(1529,927828394321256478),(1530,8117553791813285003411),(1531,9335115473419337425074),(1532,16107815023),(1534,224306613780509),(1538,316945898985494500188786778134),(1541,14966972446),(1542,3711997904878988765921979828264974),(1544,9298163434077843054670),(1545,8929264565456209346729),(1546,136905372786904),(1548,133603213631634),(1552,1135039059975954544),(1554,122601586933790),(1555,1139547061408858291),(1556,1072118339530443971210009329678),(1557,139104060399773),(1558,14630756445),(1559,16913219677),(1561,133053457809581),(1562,1139547061408399532),(1563,1056880),(1564,16443203765),(1565,2064513),(1566,129),(1567,86445059002889318215409726),(1568,5801279225698446278381651045630011),(1569,131953543413904),(1570,86445796998760756906016830),(1571,5801308950768048777652101677006910),(1572,12323460948324495581263),(1573,16107610256),(1574,316941063171486037632050503694),(1575,111230030490289986723250192),(1576,1071984270166999209),(1577,12282306710),(1578,139104530137208),(1579,1585335795895099421),(1580,76169927396884433124868127),(1581,86446239720618525129949246),(1583,1966209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014703,get4 s2014703 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014703 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9445fc4c31425 0x15e425e87410e72 0x92c2d983b5077e 0x1fbc2f3810e876b) (w 0x6e117801a821f 0x1874117c1770ce1 0x1c437943bf8d1a 0x6541df81e90ce3)) (q (w 0x7ac464848c877f 0x148443a49139596 0x11fc23e81e91226 0x1dc400a83bf032a) (w 0x2b2c49743bf88fe 0x82c29085990072 0x6041248c4b0466 0x541df841902ee))) (q (q (w 0x1d821dfc47d08f2 0x65413d81730d9a 0x92410587608833 0x106613d841902ee) (w 0xefc43ac17718a5 0x10621dfc47f16f2 0x30621dfc3bf10ea 0xefc00d441992e6)) (q (w 0xefe5c186ec8037 0x244e3ad847b0eb1 0x1ba248acc2f0911 0x24c60b6892380da) (w 0x25fe38a83e50f61 0x197e3988be50cbd 0x1f0211bc2370e05 0x101c484880303ea)))) (q (q (q (w 0x54565847b0ffe 0x1daa203c4011536 0x2c6c3a149dd96a2 0x2de444649ff8e2a) (w 0x11d45494a0b94da 0x1eb439a4a359596 0x1eb64ee8c4708ea 0x2a6c23a8b910f0d)) (q (w 0x11dc23d877a9473 0x1a343f787ad8f5a 0x1c0a51dca390912 0x17742c087311636) (w 0x1fbc340850313fe 0x29dc47b49ff8d1a 0x34448c4a5f8e0a 0x11dc384875d0e42))) (q (q (w 0x1fbc4ff8c2514be 0x5451a8a3b0d1a 0x28ee221872a93ff 0x2a5638e84430ef1) (w 0x2ade34687ef187d 0x10d43c3847b1569 0x2aee55b848d0912 0x4c45c188f70dc1)) (q (w 0x2bfc5b5893095ff 0x1a6c42b4931873e 0xa2459c83fd006a 0x1c543d8833f01a2) (w 0xbcc21884350d8e 0x1a043fc848d0912 0x21343e285f31072 0x302c49886050c02))))) (q (q (q (q (w 0x5455d839f0902 0x242201ac4010836 0x25fc23d8ab7086a 0xd600a80351596) (w 0x208413e85030eb1 0x1a34536873b0fde 0x244c1df87348d37 0xefc498873a877f)) (q (w 0x1fbc34d830d08f6 0x2ad21dfc0150d1a 0x1a6e2468489086a 0x15e40f58af900bd) (w 0x20845b9405f8aee 0x122c21a88850f56 0xf3402f88c917f2 0x215e2008a6d0d36))) (q (q (w 0x2e341e6805f0f01 0x1cd43c386ed1766 0x100448a4ab79226 0x1c545c686e0922b) (w 0xf341eb805f0e1e 0xc3423d8ab7122a 0x5401a83bf10ae 0x1cd423a8736877f)) (q (w 0x24564ee85031042 0x1c243bd85911431 0x286623b847b1816 0x208406885030e09) (w 0x1cec55bc7ef02da 0x286400a8a6d122a 0x286600a868d0fde 0xcd437784750dd9)))) (q (q (q (w 0x3445394abb93ba 0x1ba43708af98b02 0xd9257fc015066a 0xa6c2a38b018002) (w 0x223433185011196 0x16041d4869d0c9e 0x10fc14480d10b9a 0x1c143ac8989067e)) (q (w 0x1b1457f86eb0eee 0x5451a8ab70cde 0x10ec464850d05e6 0x2ad45f981871576) (w 0x5451a8909091a 0x1e32144c18714da 0xf3402f878108ea 0x1abc246848b1626))) (q (q (w 0x232e53689151576 0xcd437485810c1d 0x65c57a4aff8a06 0x2bd660688890eea) (w 0x600080330225 0x2bd428083a90536 0x18fc0b686050be6 0xcfc42a80d10bde)) (q (w 0x1bac3828759178a 0x10ec0ca822115fe 0xbcc4648ab503d6 0x2adc337848d0912) (w 0x23244344033802a 0x2b8402f85030982 0xcc1e683d715a2 0xe7c00a8ab70d5e)))))) (q (q (q (q (q (w 0x1ccc1eb8a968067 0x232c01986ff0dca 0x55400a8a6d0512 0xce0c383bf1432) (w 0x44e280829b0751 0x18fc11080010c1e 0x21542f98839032a 0x10ec30287ef03d6)) (q (w 0x1e342f782f3067e 0x2f14246848902da 0x16441eb80d11002 0x106c38486ef0ef6) (w 0x11dc23d89270f26 0xefc50c8033061a 0x600a8155030e 0xce3d584430e4d))) (q (q (w 0x12243c78a9509de 0x1f460687108513 0xf5c56889bb0e06 0xe7c00a8289079a) (w 0x1cf45e98802877f 0x65221dc7430e66 0xe7c1448acb077e 0x2ec3934289802a)) (q (w 0x1eac53c8763032a 0x1eb44ee88030c06 0x1aa421d82891472 0x2a6c474877a8513) (w 0xa2423b847b0e12 0x2a6c30b4289802a 0x27fc1fa8477124e 0x243a144c2890d1a)))) (q (q (q (w 0x1c743bc827316ea 0x10ec4448b7117ca 0x100420d8a8f17f2 0xe841eb86fe877f) (w 0x244c326873487eb 0xc8c16b86a907ea 0x31c1df830d08f6 0x9244a18197095e)) (q (w 0x15dc0ca8233048e 0x12241e684070af2 0x100420d8a8f002a 0x1c740228778877f) (w 0x11634687ef1756 0x1c5c1fac0bb0329 0x197c09380450e86 0x1a0c2008a8f02ce))) (q (q (w 0xfd2022c68d0fde 0x244c3c3871f1736 0x106c54786a90742 0x49c05d41678802) (w 0x1d0c3988717032a 0x114186847b02ce 0xa2454783bf0d06 0x23c0f480950132)) (q (w 0x5400083610316 0x15e401a8a348003 0x31201ac015079a 0x232423b86c71002) (w 0x1cea062c48d0912 0x59e5368bf91042 0x11ec20d87530bb9 0x1a34340816708ee))))) (q (q (q (q (w 0x7c40df8035018a 0x542d9800103de 0xd64eb81948003 0x2aec1cf8481027a) (w 0xf3402f8a3482cf 0x59e0f58167091a 0x4f4465839f0901 0x7dc06286cd146a)) (q (w 0x59e00a818b02ce 0x61c144c8150819 0x59e000801502ce 0xe86484843512fd) (w 0xefe00a869b10ae 0xefc1fac1870819 0x400a81670802 0x275c09a864282cf))) (q (q (w 0xefe0f581951632 0x10341eb8187018a 0x1e1a203c7090ef6 0x1cd2206c71507ae) (w 0x19ec3f781690d66 0x31c16b840d123a 0x2bc4155824b0646 0x224c26e800b034a)) (q (w 0x15dc2b18545051a 0x84c10a811d0272 0xf345708acb03f2 0x7dc06286bf0d9a) (w 0x101c0c583bf1896 0x40b3847708f6 0x59c23b83f5002a 0x1ec20b3c001002a)))) (q (q (q (w 0xe8434d42ab9476 0x4f436680348743 0x62c48a839f0902 0xa2201ac01514da) (w 0x30a2144c187002a 0x275c448811d0386 0x65c5a3800a877f 0x1b340f282130272)) (q (w 0x28840fb8bf90d7e 0xd42008481077e 0x541448a6d0316 0x25a408140358c3a) (w 0x275c10581350492 0x23dc03686e0826b 0x2e0439a428982d6 0x22140e943bf8dda))) (q (q (w 0x4741df82890dca 0x25b40fb86bf0d9a 0xfd400a818b026a 0x5401a847708f6) (w 0x5ac39b40358fde 0x1a3209ac11d027a 0xd60008167006a 0x1fbc0f181350fe5)) (q (w 0x28d4246868d0c3a 0xed439e4135802a 0x1a3441086ff0dca 0x4d420083a10902) (w 0x545368bf91192 0x2b2c3ef80c4826b 0x11dc23d82950ea6 0x62c4e0896f026a))))))) (q (q (q (q (q (q (w 0x7bc0f881b7037e 0x542d980350322 0x315c38740018002 0x28e440140358dfa) (w 0x103401a83d70f02 0x6fc4e0896e806b 0x1f02062c191036e 0x122424587ff0666)) (q (w 0x59e0be8000826b 0x8345cc8bb70735 0x7ac12481950466 0x11fc23e847902ee) (w 0x59c54d84890d02 0x74e00084790836 0x17e0e983cd00bd 0x7ac58c81770491))) (q (q (w 0x2ea202fc00100be 0x6520e9c8ff176e 0x5dc0f58249041a 0x2b2c23f841b03a6) (w 0x2a6c23e801500be 0xa26000847902ce 0xa220e9c29503a5 0x5456581d30832)) (q (w 0x11fc0b38a9b00be 0x17e000847908fa 0x74e3b680710ddd 0x1d843d286a30e49) (w 0x60412481f903a6 0x2fe423c822f02ee 0x1a3430e85db08fe 0x17c0b38a9b0912)))) (q (q (q (w 0x313a144c00108f2 0x8bc0c080711192 0x1a34343861d0bae 0x2b8456884c1006a) (w 0x59c23e80150512 0x423f805f17f2 0x5cc3668b42806b 0x1b340fb416782ee)) (q (w 0x401a81730302 0x6000887500be 0x201ac3330f3d 0x2cbc0d5405f960a) (w 0x5cc0b3824b0d9a 0x4584805f02ee 0x60008b0910ea 0x2ec12486031711))) (q (q (w 0xb34161405f8246 0xe542c683f909c6 0x13345cc85790a8a 0x10d4477890e8177) (w 0x600d800082cf 0x2a8400dc94f0329 0x2c240fa8a0a82ef 0x4a45c7422f8e66)) (q (w 0x4a619e807300f2 0x2fe43b9888d12f6 0x3442c0822f0b02 0x8be58487330eb2) (w 0x2c243728af90dd1 0x1c5c57c871a8513 0xcd414481871612 0x8be2468443045e))))) (q (q (q (q (w 0x3440b6818714d9 0x434584873314be 0xa2458d873a8513 0xa2634687ef1612) (w 0x20e44ba422f845e 0x344161c6d912f6 0x1b921dac6a90737 0xed439e8341030e)) (q (w 0x290c2178b0915f6 0x13f416143b5845e 0x1c6c39380d10b02 0x2c2452183b50e2e) (w 0x8be221822f085e 0x1b6444688390ff9 0x21dc1498a22876b 0xfd658486f300da))) (q (q (w 0x23da203c34d0de5 0x1a343f780d112ea 0x1cec24686810cca 0x8be2178b09045e) (w 0xa2611782890911 0x101e28384070651 0x101c21dcafb0a4d 0x1a0433283a90526)) (q (w 0x5b4033806d0912 0x1a343f78b0901a2 0x1cec144822f0912 0x1eac3ee8aee845f) (w 0x1de403e84ef10ee 0x1f8419683b48513 0x8be11787a4876b 0x1db2203c4ef0f19)))) (q (q (q (w 0x30b20b3c75902ce 0x23245da4481845e 0x1e9a293cb0914da 0x16361eb877509de) (w 0x2d6c30982d31589 0x12cc00d45918b6a 0x8544e089ed0d7e 0x2bc4bb401b8b6a)) (q (w 0x85459582490206 0x106c53981668bdf 0x2c24000822f0512 0x25ea0b3c0d107ae) (w 0x185e5848a7314ee 0x13be3ac84ef0ec5 0xd5c2c686170b0a 0x14845fc8527030e))) (q (q (w 0xe7c0868b0902ce 0x2ea2c2c0d107ae 0x1aa461787a50c8e 0xd641cf8509076a) (w 0x23fc24087928177 0x2ec5aa864387b2 0x42c8822f06b2 0x3441eb810d1612)) (q (w 0x2c2405d45918b0a 0x8bc2c280d1021a 0x19a205dc00107ae 0x1e743c487990902) (w 0x41eb822f01a2 0x120428086428903 0x4117841b0176 0x2ee2c883d71612)))))) (q (q (q (q (q (w 0xe6e47f842f0735 0x12061eb86a913a6 0xe9a323c6a90769 0xcf4091864d9782) (w 0x1d743c6883905e6 0x25ec47f86d90fc2 0xe432384f707b2 0x2ec2c485210902)) (q (w 0x2c2400085850b22 0xd0a05dc0d107ae 0x1e2c3d187611766 0x190a2c2c4fd0f4a) (w 0xf5c117841b1612 0x59c18685850002 0xf5c5848001045e 0x157a0b3c0bb01a2))) (q (q (w 0x41eb8b090fba 0xe6e1eb839a845f 0x142a2afc29710ed 0x16164a1820d12da) (w 0x164600085b5045e 0x7a40ee8c2b0315 0x191e08681950c87 0x1f141fec38707f9)) (q (w 0x130c52d833d05e6 0x19ee5b288ff0db2 0x1e4443c878d0f12 0x142424b8ba70c8e) (w 0x13dc1ec85911486 0x14a40b385890b6a 0x2ec1eb8b090002 0xd3449886ee8b23)))) (q (q (q (w 0x19c03682930652 0x1fbc332816d0752 0x191e584868d0d02 0x279234dc06d08d9) (w 0x274c1cd46b38326 0x2c24000871196f2 0x20ec48747318b22 0x1d643b68775142a)) (q (w 0x2c24398803914e6 0x1cc62c880d107ae 0x1f744e98b550735 0x120600084810002) (w 0x1d841fa808f0685 0x12645aa878b0f46 0x191c1da848d065a 0x434000850d0a0e))) (q (q (w 0xe418680d107ae 0x19321a1cb090902 0x55441c82f3067a 0x23fc36c87e10f1a) (w 0xd0c35483d901b6 0x162439884810072 0x2c2405d859102ce 0x2ee06883d7021a)) (q (w 0x1dc20b3c7dd13d9 0x59c1fac3d70da6 0x8c3fa45918002 0x2c19681a5112a) (w 0x9a408e81491242 0x159424b819516f6 0xf5c5848591160e 0x2ec00d821501a2))))) (q (q (q (q (w 0x29cc3b645918002 0xa245fc867f06b2 0x40b380d107ae 0x159443083b48c8f) (w 0x191c3548b0706b2 0x85400d81670b22 0x3441eb8b090002 0x29f414443b58176)) (q (w 0xa5453983d70002 0x15f41cd429581a2 0xe6a2c6c58d17f2 0x3660688a7301b2) (w 0x1dd43cc807d0abd 0x16343ee80d90afa 0x157e1eb80010512 0xe6c2becbcf0f49))) (q (q (w 0x43ee8b550b1b 0x16322c8cb09076a 0x42c8858d8d52 0x19a22c8c3b51612) (w 0x191e3c587a1185e 0x1eac3c689410f4d 0xed42c886468c9b 0x2a7a1dac0d107ae)) (q (w 0x1a0424481cd085e 0x47402b88f70c02 0xf5c10a8b2704d2 0x9a409e83608b23) (w 0xfd429086b31632 0x2ec1da8b090b22 0x190c5ef43f5821a 0xed41fa8abf021a)))) (q (q (q (w 0x2c921fac0010176 0x1db2369c5210d66 0xf5c5fc83d9080e 0x2c642788984880f) (w 0x10bc13582690b36 0x1ca44bd88ff023a 0x1b4c2038abf0f76 0x2ec1da859107ea)) (q (w 0x3441eb8b090002 0x1f7457d80d88177 0x36600083d70512 0x2fe41cd858109dd) (w 0xf5c000828901b2 0xa2657d87a481b3 0x36452186a90736 0x1e3206ccb090002))) (q (q (w 0x1f843c9875d0252 0xf644bd88ff111a 0x106c06883d70d52 0x2ec0f88b0901b2) (w 0x67c1b9810281b3 0x4a612382490a86 0x1dc403e8b7710ed 0x142a0cfcb090a0a)) (q (w 0x16d41eb819f045e 0x28442cd422f8002 0x7bc567818b089e 0x289a1cdc18f1552) (w 0xe6c09443b590fa 0x8bc2848507092e 0x16d405d839f021a 0x101a094c0d90002)))))))) (q (q (q (q (q (q (q (w 0x67e58483d7033e 0x36c117c1870ddd 0x21e43c687e10682 0xf64094819f0a0e) (w 0x2c2400085b509ee 0xf6206dc3d7021a 0xe4539876d16f2 0x4a606880010e22)) (q (w 0x36c09485210685 0x1c8206ccb0901b2 0x1d74091806d045e 0x1aa41ec897b111a) (w 0x36c240803901b2 0x17ba01cc0d11612 0x36601c839f021a 0x163206dc55f0529))) (q (q (w 0x36406d86471486 0x3441eb8b090002 0x9a42238a2481b3 0x36e09e844f1572) (w 0x1bbc3c68a2b1001 0x2afc3dd83d901b6 0x7c40c5852702aa 0x96c06c859103de)) (q (w 0xf5c06880bb0072 0x4345848001073e 0x250c106896c8073 0x2922068c7dd0177) (w 0x36612583cb005a 0x10bc0b487d30269 0x150a06dc423023a 0x11aa094c2470966)))) (q (q (q (w 0x12ac032419f894e 0x12d41e5422f8af2 0xedc25d42958496 0x8bc2b882450687) (w 0xdb4094819f163e 0x36e06d842c845f 0x149c0c3839308b9 0x12c447343f5879a)) (q (w 0x24141fa80650546 0x291406d82e300b2 0xa54063822f0252 0x142c3bf836d0cfa) (w 0xfd658480010b6a 0x5b40b4807d14ed 0xe406883f4880f 0x1f82068c001021a))) (q (q (w 0xe43bf43f58666 0x5b40f78a6c888f 0x10bc09a868d0fde 0x36c5228059084e) (w 0xa5409480c7045e 0xdb42da850b0cfa 0x7c422380011612 0x62a068c10d01a2)) (q (w 0x2334211815f03d2 0x29fc1c288db06da 0x111e526836d032a 0x1b7c032831b0845) (w 0x256218dc36d0d62 0x2afc24b831b088e 0x62a223c36d0b6a 0x57c211448183de))))) (q (q (q (q (w 0x120446d836d119a 0x125c18d895914fe 0x111c1b685b5157e 0x43400080d10efe) (w 0xfb426e40d18072 0x311a18dc5770aea 0x1a343f7865f121e 0x76e0ed8162888f)) (q (w 0x7a422a84818316 0xf241ff828b032a 0x54c07f824b005a 0x2a6c223813482a7) (w 0xe8454944479612 0x5ac3008681091a 0x4740c38a6d1192 0x5da277cb0902c6))) (q (q (w 0x15e20bbc5b503d6 0x9241238a2f095a 0xec4256824a89e3 0x13c456785770aea) (w 0x13c62da81770a16 0x12ae2bc84ab0781 0x14f425585710685 0xa540948245033e)) (q (w 0x16d427881770a16 0x1e4c549887e82ef 0x67e48483a10d8e 0x180434089250f45) (w 0x207a1d0ca9b0687 0xfa432f8c470262 0x4345848a9b0742 0x64c59a43e98836)))) (q (q (q (w 0x141412384b30aca 0x57c17f805c8abf 0x13bc04581d708aa 0x2c0ca8061030e) (w 0x157c10680c302a6 0xfa41b48371021a 0xe43bf817706aa 0x42da850501a2)) (q (w 0x18600085b50b0a 0x149c346810f0de5 0x61c53688c9033e 0x2c2414a80c7088e) (w 0xe43bf8177021a 0x16d4282806101a2 0x1ac449e43e98002 0xfa424b8959051a))) (q (q (w 0x3443bf817700c2 0x67a030c0010072 0x5de5848a6d0faa 0x2fe45848a6d03c9) (w 0x111e536888887d3 0x11561e08571096d 0xf34277c1ef0a4d 0x7bc0bb455f929a)) (q (w 0x43ee855f02ef 0x157e0d0824b018e 0xec42938aa10a85 0x63c1238851079a) (w 0x161606380010b6a 0x16365678a2f0aed 0xf041e681f10a4d 0x16142c68a7f0562)))))) (q (q (q (q (q (w 0xac600080c701fe 0x6ec2c2cacf0ae9 0xac4124824b01b2 0xac62af800103de) (w 0x314c15880c702ed 0xe4086877f00c2 0x30b45e4406181a2 0x5de24684890d8e)) (q (w 0x5b4158c06d0de5 0x157e0bb868d0fde 0x16463b481310f25 0x15e41e681e90abd) (w 0x6542c68a7f158a 0x2afc2da8943041a 0x2c2400080c71486 0x191e5b3855e8b1b))) (q (q (w 0x23fc11b89191521 0x61c1d0ca9b0742 0x290c55f87bb0c8e 0x34420d810d1612) (w 0x1dfc2c680610002 0x31c01c80d100c2 0x1f045c686f88b1b 0x4344bf83e51526)) (q (w 0x290c18d81528c8f 0x25ac2a68acf0186 0x8341258abf0356 0xf220a9c249042e) (w 0x16340a9420d9412 0xe408680010efe 0xe820a9c06101a2 0x2d5420d810d1612)))) (q (q (q (w 0x1536158816a8743 0x316a2c6c64702ed 0x6fc2bc46479612 0x31c0f8855f079a) (w 0x197e0008a428abf 0x1b437781310dd1 0x1fbc33ec16d02d2 0x157c32f858d0d1a)) (q (w 0x1840688b09018e 0x54c629815303de 0x644587824680c3 0x1e045658aea81a3) (w 0x180407f86810ed6 0x47405781690016 0x59c0ca8b7b04d2 0x85458380c70036))) (q (q (w 0x59e259849682a7 0x125a2afc2150491 0x6c0a98565157e 0x6e10a8b070abe) (w 0x23e42f7836d145d 0x2c4412484970af2 0x6c12381a10376 0x40308215160e)) (q (w 0x6e01c810d1612 0x1de454a805f0e39 0x310c0c38b710eb2 0x2afc3ee84ad12de) (w 0x250c58480010b6a 0x1c9202fc247032e 0x1e943b8879f13ce 0x6c02f4061830e))))) (q (q (q (q (w 0xb8c479405f818e 0x1fbc623415391ea 0x2a6c244868d008a 0x61c00589cb02a6) (w 0x2e6452a8c43011e 0xf340c98b090002 0x2b7c24640458aee 0x1804340877102a7)) (q (w 0x147c3138a6d02da 0x11418d81f50a4a 0x1dfc07f83b1076e 0x15dc2ba83cd0932) (w 0x2c4122821f0466 0x434584800100be 0x116063801b0072 0x25fc3ff858114e5))) (q (q (w 0x101a02fc10d046e 0x43ee431b9612 0x16364e98616880f 0x18422345ef8d52) (w 0x1aa40cb80c71612 0x91c4a18407157e 0xccc01940618002 0x54a223ca95091a)) (q (w 0x1804340877100be 0x31c5848a6d02da 0x17e00081f51486 0x108c0b4842f0685) (w 0xc8c02e83bd023a 0x17bc52a83a105ca 0x2540c380ff0016 0x310c3bf80970132)))) (q (q (q (w 0x64c24c81cb00be 0x1840588245043e 0x2c2400080c7008a 0x25ba022c01b0072) (w 0x29b4421405f9186 0x7d4292851f123e 0x13340508b55005a 0x274c0cb8b090002)) (q (w 0x2e9425685b480c3 0x924125805f00c2 0x31043b640958002 0x79204bcb090eb2) (w 0x18743f780970a06 0x2c24536819f0d1a 0x13c2144097821a 0x242408e842f02c6))) (q (q (w 0x186c426881302d6 0x64c118836103ca 0x65c1248b090002 0x25b45368b790496) (w 0x65c0868095012e 0x7d400d80450496 0x104395404f8cbe 0x65204bc7670f62)) (q (w 0x23f43d3409983d2 0xccc54a40a18f56 0x2f920a9c489091a 0x2c240f2807d18b2) (w 0x204c2238488848b 0x7e40c382450c36 0xfa2122cc430492 0x1a3430e824b032e))))))) (q (q (q (q (q (q (w 0x13c5b388c9091a 0xd0e00d8045012a 0x9141f28187012d 0x92c0fc81970132) (w 0x25402786a90492 0x9161a1801b008a 0x1424106c2a70419 0x1dfc24c8001048a)) (q (w 0x6c0228095009e 0x310c57342458072 0x6c02282490496 0x1c8a1a1c245009e) (w 0x1e7c4e1815d0fa2 0x25c24486d90f8a 0xf241e681870fbe 0x92c0fc81ab005a))) (q (q (w 0x1aa44e980010492 0x13c3bf82450686 0xe45848045012a 0x2e5441340458036) (w 0x1f9c56389570a2a 0x26b415389f31412 0x92c0168a5c809f 0x64460940959296)) (q (w 0x9160f8804482bb 0x204c37988010f3d 0x2c240f783438ff2 0x57412287bb0f5e) (w 0x226a122c0450036 0xf341f28ad90376 0x6c0228191048a 0x9160f58bde808b)))) (q (q (q (w 0x9121d0c14b0015 0x2ed21f4c045080e 0x1e043b5807d0666 0x14561058b06888f) (w 0x16d428a84ad12dd 0x149c2d782470bdf 0x92a313c001018e 0x2afc313465f8bde)) (q (w 0x2cca313c0010cbe 0x149c28a86c78b5e 0x1b7e02283e9018e 0x1234346861d03c9) (w 0x2fe45848a6d1192 0x92412581970b5e 0x1b7e1f480450dbe 0x14243bf8499009d))) (q (q (w 0x1dfc24c820c8e23 0x189c36f85090e22 0x11400d80390002 0x16bc123462787d2) (w 0x1c462d789428dbf 0x2742398c50b0b69 0x25bc26e828d05a6 0x1f4239ac9430416)) (q (w 0x1be43f186f5153a 0x95412b818c8ea7 0x654050843f039e 0xcfc28a87ab0f52) (w 0x1aec38887531002 0x23fc3fc85dd1026 0x1eec2be87350fc2 0x6c58483e90c4e))))) (q (q (q (q (w 0x64451640a1808a 0x31c55f84ee831b 0x73e0c780011686 0x1d4a12ac0010e61) (w 0x31c446806d03de 0x15f42ee86bb0fc2 0x73c0628c530f76 0x11405081f11612)) (q (w 0x175c19b40a18036 0x181c56887810dda 0x29b41c8816d0956 0x17bc28a86df0ac6) (w 0x42bb8b090b6a 0x31c1e685790982 0x10a20e7c0010cbe 0x2a4c40d86591356))) (q (q (w 0x10bc21a82ab0c0e 0x25fc12d8ad302da 0x2b5212bc33300fa 0x10d40998a93007e) (w 0x1a040b581350886 0xc5c32e86570fde 0x3341e283c90526 0xccc12b80c70192)) (q (w 0x1ea43ff89b100fa 0x2fe40e7897f1596 0x6c0868b090002 0xf941e6804504b6) (w 0x73e1f480390142 0xf2212bc001157d 0x95c0e742ab854e 0x73c39a87a2839f)))) (q (q (q (w 0xf94022801b07d2 0x3143d1401b8142 0x11405083e50036 0x2a845d3896c8037) (w 0x28600080458b6a 0x3620e7cb0915b5 0x7c4050433786da 0xfa645a821e8143)) (q (w 0x7c44a1443f8162 0x6aa21fc42f087e 0x22d410f800703e2 0x10bc21f82490496) (w 0x274c2038b5511fe 0x10fe00d80a11612 0x28421f81f10da5 0x6c2908b670036))) (q (q (w 0x14f41178a2e8143 0x12b425383570496 0x8be2a78b5b0c26 0x36c21380591489) (w 0x3fc063836d0252 0x1db417d871c81b7 0x10bc06d87f70666 0x18043408489091a)) (q (w 0x111c29381870636 0x8bc55f8b09018e 0x260206dc0010b6a 0x266c56783ff0516) (w 0x12cc3bf83c9052a 0x36c124824b096a 0x36e00085b5045e 0xb24258899b07fd)))))) (q (q (q (q (q (w 0x36a094c3c50796 0x6c0508039021a 0x190c1cd819481b7 0x28a455442c99496) (w 0xe6e305867c8637 0x153c3098a2f0a79 0x1c8c17d8788887f 0x296c26183fc888f)) (q (w 0x1fdc35d8339067a 0x111c47f85dd0fc2 0x10fc1cd8187080a 0x2e9c3bf82c910f2) (w 0x14a42c48b09092e 0x31c00085b509ee 0x6c0508039021a 0x28428542c981b6))) (q (q (w 0x36c1fec0010b6a 0xf1459b83ca887f 0xdb44cd854f096b 0x13be24b877f163e) (w 0x2352313c54f155d 0xffc3e3828b05d2 0xffe00282a9147e 0x1dfc4cd86271306)) (q (w 0x92c21f849709de 0x40508039021a 0x36e16480db0036 0x3152164c80b0495) (w 0x6c06d83e5079a 0x15dc2568bac81b7 0x61c2c6443f8af2 0x284063852717f2)))) (q (q (q (w 0x1612277c25701b6 0x1dfc2da8295095a 0x92c12480390002 0xe3c2ce458589de) (w 0x5d41bc819309e6 0x5d605c8acf043e 0x12022c6c193114d 0x87c0ca8099016a)) (q (w 0xe541cb83930b1a 0x5741e284b5051e 0xb6410f40998492 0x161404c80b9159e) (w 0x13bc06d810d0492 0x284000801b0efe 0x10fc2da40998072 0x2641f287a3079a))) (q (q (w 0x26606d801b0002 0x6ac4a18007043d 0x15dc2ad8ad90376 0x2641fe43958af2) (w 0xc8c17089ca872f 0x2234196800b00ce 0x3fc07b83b70fc2 0x274c1ca87bb018e)) (q (w 0x2b3c4b5898285c3 0x9241fec24b155e 0x10a2170c77f05c2 0x3dc4bd811d10c6) (w 0x3de4e980c701fe 0x9241f4894b13f5 0x1c6a07bc0f707d3 0xe1c32584c91646))))) (q (q (q (q (w 0x1fdc223833d14b6 0x22340c38079080a 0x23fc179839b12f6 0x22a219ec7bb0fc2) (w 0x6ac14e828f031e 0x25ac1e283cb096a 0x31c124824b02ea 0x23fc21780f7067a)) (q (w 0x1eec00089d30efe 0x1e8a0bac10d05c2 0x5d41e683e5072a 0x2c2406d8099072e) (w 0x266050801b0072 0x2c9c06dc9bf04d1 0x1b1a0bac099042a 0x1454063852703de))) (q (q (w 0x190c109837885c3 0xb845a18249052a 0x16d418d85590efe 0xb8628a8b3f0002) (w 0x9ac1cbc15f0b35 0x2c640c581d703ba 0x12b412386df0737 0xf3459f894d0af2)) (q (w 0x42da851505c2 0x1a412542e184aa 0x43417040698492 0x6c04c80a10072) (w 0x1b1c1cd42e182ea 0x19c446439b9286 0x148c39483010646 0x26542cd8ab909e6)))) (q (q (q (w 0x15e41f683b70762 0x63c0f781bf0316 0x2afc3dd80c70736 0x26542cd439b8a2a) (w 0x190c0ee818b0872 0xe6c12480690b5e 0x2c2428a8b3f0efe 0x43405081750002)) (q (w 0x6c17080990072 0x634122401b8e76 0x26600d870c8073 0x48c036893f1001) (w 0x2863b087250de6 0xedc46f41758f3e 0x14dc55f84bb0056 0x135412582470aea))) (q (q (w 0x5d20c6c1a1129a 0x2c240c281890fba 0x1bca0bac0990002 0x7740fb42458312) (w 0x1d8c020872685c3 0x2e6c1df439b8f56 0x10437143bf9612 0x1c6c092875c880b)) (q (w 0x15e408c805e8873 0x135c47f405f899a 0x48c0368608887f 0x10fc3b4872d0df6) (w 0xf543bf443f8f5e 0xec118811a888f 0x2afc30b4481843e 0x2a6c2d044c98002))))))))) (q (q (q (q (q (q (q (q (w 0x2eba26bc6a90512 0xa242da84c9095a 0x1c340c285790d52 0x6c2038175079a) (w 0x29b430644c98002 0x61401d89a689df 0xf241b481a10546 0x3c44d883c50496)) (q (w 0x1e8c1ea870d0efe 0x62404c4523879a 0x5d400d80010a46 0x2e424045238992) (w 0x26c41e483c50546 0xf543bf80f11616 0x5741e687a30e1a 0x12060c4870c82bb))) (q (q (w 0x5d4264852302ba 0x2b6200dc01b0002 0x130c2f0415d92aa 0xb405c8a5c82eb) (w 0x2c2c1e483c50496 0xaa40d5402d81e2 0x3641e5824b0553 0x6e44d344c981e2)) (q (w 0x3c41e2824b06d2 0x1cac0368a328373 0xefc1ea87670df2 0x2b9c56c43bf9612) (w 0x5d43cf45239286 0x61404c45278de6 0x1e7402087228b0b 0x2b3c2bb458d8ebe)))) (q (q (q (w 0x13264a183f10992 0x285c0b58a4314ed 0x213400086f300da 0x167658487f90cb6) (w 0x2b3c145845d0769 0x15e42bb84dd0aa2 0xf340504217842e 0xe6c26b82f1042e)) (q (w 0x4264877f0b3a 0x2645aa82891612 0x16144a181f90b1a 0x6c05d42178036) (w 0x1bec20286e88177 0x1a9405d839b02ea 0x2c2410b80970bba 0x7e42c68b550512))) (q (q (w 0x25e00d85851286 0x92c06382b11119 0x2ee5aa8289036e 0x62400d8b09012e) (w 0x149c3ca40978132 0x7dc030824a842f 0x64c2bb85750232 0x2ec4a185230466)) (q (w 0x25c04c801b1612 0xf3401683be80c3 0x1843fc884d087e 0x2d541448b090002) (w 0x161404b80990036 0x6e39d80990312 0x17f2030c0f1066d 0xfcc1f8893b108a))))) (q (q (q (q (w 0x153c4f784d3094e 0x6a43d18b5b0c26 0x6c00085b50132 0x21e403080e2812f) (w 0x2d640b5884d0ff2 0xf5454440618ace 0x1843b040bb9892 0x624282850714da)) (q (w 0x13dc04c85851612 0x18604b80010b6a 0xda4567836d14c1 0x16d40788b0b052a) (w 0x1dc41ea840a81c7 0x2c243bf879f188a 0x2642c28abf01c6 0x18404b801b0002))) (q (q (w 0x23fc21782c281c7 0x6240504295867a 0xbc658482c38f3e 0x161458483d50585) (w 0x1dfc03080970132 0x6e415483c8812f 0xbc2078c0f10496 0x142c04b80f1079a)) (q (w 0x16d404c858501c6 0x1c82030c0610002 0x1e2a04bc919121e 0x2afc0e740e397de) (w 0x18400089d30b0a 0x6c0d480f18d52 0x2841e683948373 0x6a40c4879f0f46)))) (q (q (q (w 0x1840dc8b090b0a 0x3c2050c01b0132 0x290c0e740f1880e 0x3c45aa89d30002) (w 0xfa20d4c58500c2 0x23fc14a842f018e 0x6e62b3800107aa 0xb407b83cd125d)) (q (w 0x6a428581b90efe 0x6c00080e30b6a 0x2d544e980990b0a 0x18405080f11612) (w 0x2dec0ca401b8e76 0x2cac0d0800b0a2a 0x17c3d1402d9382 0x23fa02fc0e5005a))) (q (q (w 0x177434081530066 0x1b7c277824a80c3 0x15f435485ef1612 0x455f80010036) (w 0x394016805f0f46 0x2c5c016c01b0132 0x31439a405f8036 0x1e8c00d80390143)) (q (w 0x27b2016c02d00be 0x159201cc21501a2 0x27042da85150966 0x202c3bf405f842a) (w 0xf341ea8b450496 0x1f7455f86a900c2 0x17c2be81851612 0x6c01685670132)))))) (q (q (q (q (q (w 0x159c01c405f8002 0xe600d805f005a 0x75c135811d0a99 0x1fe442681950b5e) (w 0x2c244a1820b0afa 0x13dc02f80390036 0x85c0f880010b6a 0x2c242be85dd0d4a)) (q (w 0xe400085b509ee 0x2640c4802d00be 0x280c5d0876a805b 0x2c9201cc5dd0d02) (w 0xd04019405f83d6 0x1aec47f87e10ea6 0x267459940338bba 0x8544e08b170966))) (q (q (w 0x10bc27540618b6a 0x29b40eb859b04d6 0x2afc0fb82e11192 0xb458480010fba) (w 0x7c12540c58036 0x23fc4bd83cd018e 0x346076800a803f 0x6ac46a82cd118d)) (q (w 0x1ca40a580d10496 0x16d400f8b3b0a16 0xe74135842f023a 0x166c2cb8a870426) (w 0xb843dd86bf03ae 0x31402f8c4b03ee 0x614584800100c2 0x7e00d802d0132)))) (q (q (q (w 0x1a408c8579167d 0x27040df818f0322 0x7c0f88099036e 0x2c9200fc02d0036) (w 0x6c00f81e903de 0xdb4278401b8e76 0xb607e80d9003f 0x23c432d8a171529)) (q (w 0x1fe43ca86f30efe 0x5f45aa8a43005a 0x6c20380010512 0x2bc40a8895e805b) (w 0x92c1b681ab000a 0xe44b980fd01b2 0x5f45aa802d1486 0x6c0008289080e))) (q (q (w 0xcaa016c1f1160a 0x110c56e40399062 0x23fc3f0805f956a 0x15d428f85b480c3) (w 0x7c429182330002 0x2a4204cc01b14c6 0x184484897f0886 0x1ebc52185dd0d02)) (q (w 0x40be8099160a 0x101c5aa802d0036 0x2660be801a805b 0x9cc28d89d91349) (w 0x1d843d2879f0e4a 0x175c062c6a90512 0x346464848d0d0e 0x38e38783d70f01))))) (q (q (q (q (w 0x122c34385d71562 0x92c567816f15ca 0x2b8426084ad048e 0x12aa072c01b0002) (w 0xf342bb80e5003e 0x16d455f88c901a2 0xb4000818d0132 0x1bcc1a080c4803f)) (q (w 0xd0439340c58f3e 0x175c06240d18dc6 0x1aa403040c58d0e 0x3f416440618512) (w 0x184072c3cd1596 0xb400d801f04ae 0x7e58280990002 0x18638183d70eb5))) (q (q (w 0x3b63f0892b01a1 0x3b437d85310f55 0x25f2078c2890f76 0x1eec24180d104e6) (w 0x1bf41eb871e81ef 0x3dc2ec84430233 0x103403085770a8a 0xa243dd80f1079a)) (q (w 0x3dc07e83fc81ef 0x264531802d04aa 0x3c207bc01b003e 0x1eec07640f19596) (w 0x26c41186a281db 0xf141aa836d1526 0x1d8407683cd1522 0x3dc07880fd0f4a)))) (q (q (q (w 0x298c0fc802d0002 0xa2400d801f0132 0x312c0ae401f960a 0xf940ba86e081db) (w 0x3c63df87c10bae 0x81a07bcc4b12dd 0x3dc13d8767046e 0x1a1c2eb8ab10982)) (q (w 0x1d8c221834105ba 0x1da4374871b0eca 0x284c393415184f6 0x31424441538dc6) (w 0x284c3d540c58886 0x1aa40a980c50df6 0x1b841eb86ec818b 0x1b44409848b0682))) (q (q (w 0x46422182730b1e 0x1154030840d01c6 0x158c25684af0722 0x15dc2a28c4b15b2) (w 0x3dc26080c5079a 0x26424c87af0002 0x342030c01f005a 0x1aa421d87e10886)) (q (w 0xd045b240c58f5e 0x31437d87b10f56 0x18407286a90f5e 0x2640a8801b0002) (w 0x16c2030c02d003e 0x3b401987a301e2 0x2640a886a900c2 0x604016801f0f5e))))))) (q (q (q (q (q (q (w 0x6944fb401f8036 0x5fc00f402d8016 0xdb44c8401f8036 0x1865af86f68067) (w 0x18433482010dd9 0x20c0bd406183a6 0x316289801e8133 0x2aa071c2ff14ad)) (q (w 0x117c00a40ab846a 0x39623a8b20802b 0x27c2076c0fd0491 0x4e40e440f18472) (w 0x4e623d8c1081ef 0x9820a8c27b04bd 0x9ec131415384f6 0x26e230809a82bb))) (q (q (w 0x24620c6c4d50745 0x148435941a988ce 0x6e62818a168357 0x2d320e4c28113bd) (w 0x11cc5b841cf8322 0x8062dc84e483a7 0x145a103c5bb1161 0x11845c642178b7a)) (q (w 0x5d62de8174846b 0x2eca11bc27b16ad 0xa04470423988c2 0x95e2378b1a84ab) (w 0x1cfa12fc4711079 0x9ec499426184fe 0xa562d6848484c7 0x26ca154c5bf0f9d)))) (q (q (q (w 0x9ec40442c388ce 0xb362e08a128593 0xbea16ec46515a5 0x11cc53942f188c2) (w 0x75623181d485f7 0x313219bc4610cd1 0x11ec106433d88c2 0x44e2818112841b)) (q (w 0x13a1cac2830c71 0x118441a404f88f6 0xe8e1408b6c8737 0x8f21dac27b0fad) (w 0x13e410b423d84fe 0xefe1408960842f 0xa5212bc28304ad 0x2d5416442958b4a))) (q (q (w 0xb7614182dc8593 0x44a17dc28305f5 0x16ec1cd41138b56 0x123402f84888737) (w 0x73c2f78b8a80bf 0x218c3be800a839f 0xfce50986f287d3 0xfce1f9864d0f01)) (q (w 0x106436681cf0141 0x400d801f018a 0x1dc433883148143 0x2324005877d05ae) (w 0x400f80c50832 0x2b2c02f86810cae 0x5f40c0817f0142 0x73e00d80f301f2))))) (q (q (q (q (w 0xa4c25d84c107e5 0x73c54d80611106 0x232424c84f7018e 0x68434086650cae) (w 0x2b2c55f805f032a 0x1b3428a818102fe 0x7c20c80a10b6a 0x31400d817d0002)) (q (w 0x17e00f86cd1686 0x1e8c57e83410ea5 0x1a142eb87c50f3e 0x1eec0bb80618d0e) (w 0x1eec1f481ce82ef 0x5fc565805f02ee 0x60400084190142 0x3cc07c801f018a))) (q (q (w 0x84c41840a18036 0x16d41248af10a16 0x7c06280a102f6 0x17e02f801b0002) (w 0x2e9456580610911 0x5fc0c082490496 0x51c54d816f0832 0x1aa400d817d003e)) (q (w 0x50c016805f018a 0x6c00f805f027e 0x1861a086f280bf 0x2bc4005805304d5) (w 0x201c07e82490426 0x51c502885a8143 0x84c05080fd02e2 0x28607e824b0492)))) (q (q (q (w 0x17c00f801b0002 0x7c02f80fd0abe 0x77461a401f8036 0x1b8a02fc515150e) (w 0x7a062c6ef086e 0x10b4252405f80be 0xa2c4fb805b130a 0x15e4460855907f2)) (q (w 0x84c0db81bf0aea 0x9ac13486cd032a 0x3ce290817f02fa 0x2c01688d50a15) (w 0x2cf422b82ff060a 0x1a412581dd0b36 0x5bc0a38143027e 0x14842da8c4b01e6))) (q (q (w 0x5f400f800100be 0x2cfa02fc01b0302 0x8cc4a140f39896 0x14742da40f98b2e) (w 0x7c40ca80f902ef 0x407981eb0fba 0x3e600f801b0302 0x1ba40d0c4c30599)) (q (w 0x73e3b1875f0ece 0x21142cc8a0d0ab9 0x6440db8ad8859b 0x1f8455f88c88323) (w 0x274c0c0876104f6 0x64429185210d52 0x3e400d800100be 0x6c0bf8ad7003e)))))) (q (q (q (q (q (w 0x148400d81811896 0x2e7a02fc01f01f2 0x51c09f824d02ce 0x3e610a826902de) (w 0x1bcc3cf88bf0f29 0x16d40c084f70f46 0x6c0bf8acb0002 0x73c13d834282cf)) (q (w 0x1b2414982d482df 0x130418b8031028a 0x284c0388093005a 0x21e4379879f0ee2) (w 0x195c3b0827b0fc2 0x123434686810bce 0x59c55f88c9069e 0x3e40c084f712e6))) (q (q (w 0x7c02f80010b6a 0x6c0bf8acb07f6 0xc619a8770805b 0x1bcc3b883350175) (w 0x1f7452187a30efe 0x42da818109ee 0x5fc1ab802d0036 0xb600f805f0036)) (q (w 0x2c0d283ff0a15 0x15c5468147027e 0x8543fa8b2704d2 0x60407e85b501e6) (w 0x1aa40b7405f82fe 0xb402f89d30302 0x1c6000801b003e 0x2d405c891b0111)))) (q (q (q (w 0x3b405dc21f0012 0x312c07e8071138e 0x7c016805f0302 0x932038c0010036) (w 0x2544e380bb1016 0x1c41e683c9078a 0x17c0c08c4b01fa 0x400d801f005a)) (q (w 0x92429c8a6080bf 0x12d404ac36d00e3 0x5f407e84971336 0x402f801b02fe) (w 0x25205dc01f005a 0x2ec2da812906d2 0x6c0bf817d01fa 0x7c016800100be))) (q (q (w 0x63c02286b280bf 0x2b3406c406980d2 0x147445040958492 0x16d452180950492) (w 0x266c038406980d2 0x266c25a836d092e 0x5fc0be849700d2 0xb400d80fd00be)) (q (w 0x17c3ee8001003e 0xc7c2da405f8002 0x2e440380890796 0x87c0038009016a) (w 0x312c07e82490142 0x189a034c1810a42 0x92c03485b5045e 0x40bf805f0a42))))) (q (q (q (q (w 0x6c01680fd003e 0x85c35387d08037 0x128400e8298805b 0x8340dd804e803b) (w 0x13e28489f314aa 0x54202fc36d0845 0xa42034c2730246 0x68437240719346)) (q (w 0xf543c040898e82 0x84c5a040958f52 0x2ee1968bc28143 0xcda06cc13b0fd1) (w 0xa7441440ed886e 0xd54217894881e7 0x150207cc42d0852 0x113c213413f86d2))) (q (q (w 0x5be21b872282cf 0xc820c8c5070655 0x19dc37741a185a2 0x2d405b8542839f) (w 0x141c1a68b96841b 0x2660a280988427 0xca209fc555027d 0x52c3be421f80aa)) (q (w 0xb8c211422f8012 0x936503800a8497 0x241214cc36f1175 0xda44ab424b8496) (w 0xc7e067870c85ab 0x7121a1c2e5045d 0xbfc41f40f181e2 0x276c2bb41c5904e)))) (q (q (q (w 0x3d607a89fc85ff 0x1920bdc8a502f5 0xba4195434d94b2 0x9c01183c8869f) (w 0xf40988412804f 0x1e8c4648b6286af 0x1bc40643e9807a 0xfee0be845887e7)) (q (w 0xf40ce861903cd 0xcd440c896483cf 0xd5c39d43fd807a 0xffe0bf870c86af) (w 0x1132202c3fd0de5 0x9ec2ee440788fa 0xe6e31b839a8817 0x101216ec0cf05b9))) (q (q (w 0x1dc40c3873b0262 0xfec13d842f08b2 0xfee3d2878b0b76 0x1c343a782dd0e75) (w 0x8ec39244058f3e 0x3f4523423b807a 0x8ea07ac0f5078a 0xf413d892910da)) (q (w 0x96c43c840a81fb 0x2494386423b807a 0xf43fc88130f46 0xf454988fe8817) (w 0x1db404d871c8833 0x291c05885428877 0x21e41ab443f878a 0x28c48c444d84b6)))))))) (q (q (q (q (q (q (w 0xf438e873306c6 0xc3c11b873a8147 0xbb415e837f0146 0x113420a848b0912) (w 0x1fe4436884d1026 0x96c43c827b1252 0x5a2051c03d024e 0x27e2093c03d106e)) (q (w 0x2cc439942ed8516 0x311c2df860a861f 0xf412d827b0f22 0xd8c29480a286c7) (w 0x105612d887910be 0x2982227cbb90035 0x1f7422ac4971336 0x12c407a445f87f6))) (q (q (w 0xe3c53040f58782 0x11542da825b01ea 0x10bc1cf841481eb 0xfec22f888f01ea) (w 0x1c6038849681eb 0x1056146828b0a7a 0x1fe433c844d0f15 0xf412d887904f6)) (q (w 0x14340be8bb9089b 0xd5442f8589085e 0x3d41fd8995082a 0x1dda07ac3fb0636) (w 0x155c51044158b7e 0x10ea22ac3fb01ea 0x10ee01e827b11f6 0x10bc447817f0815)))) (q (q (q (w 0x96c42f887904f6 0x6a4392440b88aa 0x1fe4426873b08bf 0x31c447803d04f6) (w 0x96c42f8879078a 0x3f644780fc88c3 0x1a0407e88030f19 0x11841aa843b0476)) (q (w 0x217c43c842f111e 0x3f6205845504b6 0x1cf2038c071087d 0x113211dc7410b7a) (w 0xd5a205c85f0946 0x5f4205435791f6 0x96c217807106aa 0xfec07e84530aaa))) (q (q (w 0x7c4022407181ea 0xfec038801b111e 0x28c1b14045807a 0x10bc1cf8b791772) (w 0x143423e85890a52 0x1141fd825b10f2 0x1e341998b6280e3 0x28c01e876d0f22)) (q (w 0x96c13d887917f2 0x10bc1cf8071111e 0x1c6022847d0a52 0x12f401481f1034d) (w 0x16cc26782a3078e 0x2c434f83c68147 0x14f452385430b26 0x16cc4ca80a3092e))))) (q (q (q (q (w 0x28c1aa83568147 0xfec13d842f16f2 0x21e4038804508fa 0x16245dc803d04b6) (w 0x28e3c5850d07f6 0x21e413d818707d1 0x10bc0518bf904b6 0x1624227407180e2)) (q (w 0x28e01e850d07f6 0x28c01e888f0001 0xfec3098071008a 0x161c13d88fe8003) (w 0x116447803d17f2 0x1dc42818bb911fd 0x162413d842f0a1a 0x41fd8587079a))) (q (q (w 0xf342178045007a 0x2982022c78b0002 0x1141fd854f0726 0xfb41fd89950002) (w 0x1b9a000c001008a 0x256a022c6f1033a 0x2dfc5554071866a 0x1c601e80708147)) (q (w 0x1fd207ac80504d1 0x2c0a07ec1a501fe 0x3fe593897700ae 0x2f1c0d2c0010ec1) (w 0x1d1c537870486af 0x3fa1b1c03d0e66 0x3dc0ca40ff81fa 0x1c3c0678a8081ef)))) (q (q (q (w 0xf1e01e87510e7a 0x61421784050ee1 0x1d8407f83e982fa 0x3fe1ab84590002) (w 0x43b08b1707d1 0x3fe07f835708b2 0x1d421abc80d0e05 0x1f0a1f4c797033a)) (q (w 0x103c5b143ed8422 0xf42df807107fa 0x1c342ea874e80e3 0x101646483fb8f46) (w 0x10bc18d85450302 0x102e07f817f0fba 0x142c207cb6f1441 0x10ee07f85b5092e))) (q (q (w 0x1e7c03e83330679 0x1dc43c587250e76 0x10ec3ee840b111e 0x1ae4133433d834a) (w 0x10fe01e89008817 0x40416988d10975 0x14dc29c81290146 0xc6c0af899904d2)) (q (w 0x6143ee82a30b6a 0x103a051c99502fa 0x69419e80a3092e 0x28c2da850b01fe) (w 0x28e0d280ff067a 0xd82094c03d0915 0xccc1fd415f88fa 0x4d434687ef078e)))))) (q (q (q (q (w 0x223c18d87710a8a 0x11f407f842f02be 0x28c00a803d0146 0x13a41088a208147) (w 0x10120afc1a50146 0x57c0c3831b0a8a 0x61407f80a3085e 0x2042051ca850146)) (q (w 0x272c309415f875a 0x28c2a785970612 0x15c59340a381fe 0x1f7421d433d92ee) (w 0x28c0d2801b111e 0x2842054361807a 0xd8423e84e9042a 0x28605181a5042a))) (q (q (w 0xdc407e833d0015 0x1a2424b854f16fa 0x1d8c2e0801a81fb 0x28c05080fd0a42) (w 0x601e800101fe 0x5a2050c03d13e9 0xf40b640a3807a 0x3fe01e83a481fb)) (q (w 0x12220b4c03d0919 0xf40b5416d807a 0x69601e880082d7 0x104219ec03d0825) (w 0xf41d44361807a 0xea601e83aa874b 0x105a1d3c03d074d 0xf418a43ab807a)))) (q (q (w 0xc5e01e8316862b 0x22221e3c03d1119 0xf448343fb807a 0x103e01e88fe880b) (w 0x1772208c03d1269 0xf43ed4413807a 0x10ee01e860e882f 0x24a2226c03d0db1)) (w 0x44f807a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(1,220453289410566),(10,1826969),(13,12281970782),(14,487302628425351566322527176500861863526471),(15,138550747070558),(19,999917878961627271),(22,4464634545524142039128),(24,13825089553),(25,8966117539351071154311),(26,16106790991),(28,589326561720691505273985187974),(30,95),(32,562982392370028573),(34,1035927979517337616),(38,8781623074816718921863),(39,74962330121229603585056975),(47,8966117539901095993546),(48,9664602193),(50,1094495120471548102),(52,94905289075238411090255901),(56,2454443936659146423847386429513745),(68,5030428814283527411045685258813470),(69,113260302041231),(70,963870386419859607),(74,1117024663345430617),(75,86446239585475346231975958),(76,8191340770855560069259),(77,1558295504352665629),(80,4722911482202406191160),(81,1288063580369010710),(82,34456525915544701768908806),(85,134700644655253),(93,932356183070220359),(98,981870490338172944),(104,1080949682140225564),(107,1751930493697449994),(108,8191340768109532520587),(109,12550815915),(110,265742618007527463),(111,316947410733078338533331492890),(113,14832722075),(114,1094495120471548039),(118,38689869388681037228515350),(120,7896026205551489114135),(121,76472638732920062094139546),(122,1094477524124123270),(123,842272097640358027),(124,4503237210804313894902606722686998),(126,1288063580368977934),(127,1540279456911474758),(130,1085485721589465289),(132,12765709898993713274909),(135,8782516118010110189778354512732174),(137,846849518421072249273056411654),(140,963856092365529116),(147,18740416487081879984619542),(148,193522637176912),(153,27202970889757340920266758),(154,871584749913088801013112750172),(155,8966117539901095518355),(156,1135029716073275470),(159,1139544310817661106),(167,981871590655615111),(168,11585104750433446281242),(169,11585104750433446215706),(174,11585104749883086422042),(175,76473745663671322218782898),(176,121508115734677),(179,9335052420824926757018),(180,193522637144144),(181,1288063580369010702),(182,193522637176920),(183,1035913683048046683),(186,1657391190909968401),(187,16175177950),(189,549710061689389224559683682443),(198,9187519004481060266153),(200,8892330556458291216526),(204,9003105606937009897652),(205,139104530170069),(207,7140032177226632345236223594332254),(208,72846562281876172924600518),(210,193521630511121),(212,1288061931101593622),(213,139104463233197),(217,1188999232510689289),(220,1504258906229694481),(226,8523391177432659263695),(228,10551960978765486702617),(231,981897978128842833),(233,43433259687958),(234,106394622792082212799569937),(237,990887036314665108),(240,33247747683392912403775510),(243,316949526353303197630276648974),(256,13577366650333441097805),(259,14020088513050675347485),(262,133605830647955),(265,8892330563055696093323),(267,1657391190910009447),(271,71939277558301698507194507),(279,73148203427459771806474379),(282,1585335795895197713),(283,86446239585475346231975950),(284,4612095894375949918225),(285,1117024659587473438),(286,1396182408629731369),(290,1253392),(293,8191345281055680217227),(294,8523368657784717525126),(298,3209985700644520189978),(299,1288077327485624345),(303,3247018808627060531226),(304,4722915978655341928462),(305,316949526353262663584027328538),(315,14905532195049333653533),(316,102266796490815),(318,1288079525166702606),(322,1540278906819895321),(324,16912957563),(330,37783396492999086425473112),(332,8191345281056015605907),(335,1040448076048335047),(336,8892330556458223648903),(340,4464634535077439209528),(341,8523395679932774998166),(343,71939609680763667063554182),(344,9663930383),(353,38689020788899753278783510),(356,1360213543517380622),(358,1139543211574362293),(360,132505379938511),(362,8966158070098450620623),(364,139104597442741),(365,1071983718934585510),(366,4169378535258477289497),(368,131957301510288),(374,121510666248348),(376,38688983931440402878668822),(379,11585073225236054728730),(380,4575283473772280610860),(381,576527827814572054),(383,623997044361407791259945992392),(385,116009685147786),(391,1080977170870444062),(393,11437787504121773080598),(394,12322920481182758551566),(395,12322920481182758518798),(396,136905507012789),(397,16980541680),(398,7896026206101178564742),(399,83566574952471),(401,936862535504150670),(402,1044921980941951006),(411,38689869393186286190911510),(414,12765696388745191374874),(417,73148203427459772142018699),(418,12618090910408166268998),(419,116562259992721),(421,954876934080757899),(422,73450766923757856256327884),(423,589326562126542396194884272266),(424,15436726383),(427,86445058975820438833455118),(428,16913219707),(430,93698650868063353616777238),(432,12765696388745191374922),(433,34231312681244444649531695481273958414),(450,1121529913046393045),(458,6288294726163235607563170987892763),(459,139104059891867),(461,126039482375444899532595231),(462,134702188167317),(464,986391133134405766),(465,11437373169657520111647),(466,1540279456911376406),(467,1540279456911474710),(468,1540278906820018198),(469,12765696388194831515674),(474,11437499272096421175318),(479,11437373169657520209951),(481,67103316034431699526033558),(483,38690127728652164672962574),(492,316945898985494513932883451929),(499,36271058496239748084465688),(500,1080990366620844071),(502,133603213615131),(505,10551893424771076136977),(506,316949526464015204864326492222),(507,136354006221005),(509,495416851812237326),(510,38689020784396153651413009),(511,1302552),(514,2066283061724846407694),(515,1040450275608092807),(517,8043622687134822138002),(518,1135024764043100249),(519,4722915982503498678334),(520,316949526353118546747019640854),(521,1860057023036375102),(522,136353267327054),(523,316949526759190140437536423992),(524,5030577369506646752277186474623038),(525,138553096355963),(530,71939166918371302432096395),(533,1139547059864952989),(540,8043618171433854951451),(541,1945625415956414526),(543,316949526353253673979106279450),(546,37480131907821365445066780),(547,14362288217),(548,121510733349021),(550,1891582220427968574),(551,1873567821918486590),(557,71939277553793147855814795),(559,1288115259294605334),(564,1288077325875011598),(565,1121529913449144499),(566,284753715345052500267926495246),(576,1187864),(579,34760011924705551545983001),(583,1040449725315334286),(585,4612231014461546676249),(611,37783396483989687744757812),(623,623996742093050392255105958088),(627,37783101318056363772248104),(634,9298244511517264969931),(639,13824679951),(647,309521584070634995852744572988),(648,767558189680284468151704805398),(656,16980582641),(661,14905523218638552064018),(663,11437499272096421175334),(676,113643749955256794804297784),(677,36272091640008665385730100),(688,9335169527061635563692),(690,9298276039463032750258),(702,16913416315),(712,9298140900131283918875),(714,9335174031209609765079),(723,37177715971965069641859094),(727,102816619585681),(728,15643415502335595233342),(731,316949223900415307494430392345),(737,213856219643910),(738,1400970),(739,216055242899462),(740,10589007621191375880272),(741,213308745809960),(742,220457719136328),(743,222652312666118),(744,224851335921670),(745,12215181455),(747,3481969),(748,38690127728669760953122878),(749,3547451),(753,1071983720074961031),(754,3481873),(758,3318037),(761,3449113),(762,3514649),(763,3547417),(764,272375220687130041480548368398),(765,3416349),(766,139104933011676),(767,1135043460169924701),(768,3383583),(776,3187043),(777,139104933011672),(778,3383599),(782,3547439),(783,3186995),(784,7933036814230610911367),(785,3383607),(790,3547447),(793,3350841),(794,38689684934752747813036061),(795,3416379),(797,113643749955257344559865881),(798,136355885244595),(799,3187015),(800,3099395317538511470598),(802,222656742391880),(803,10552519497145816055902),(804,1288077325875011610),(805,224306009833544),(808,102814673199251),(809,3099404326940615180298),(810,3023201),(812,3481935),(813,3514703),(816,3187027),(818,3383639),(822,3514711),(825,3383643),(826,2842911),(828,3514715),(829,174245177372208747082843980392769920892990),(830,708167595791243879979822604310),(831,563010432668467262),(837,316949526353235657380768178207),(839,4612181464419546939423),(842,3449191),(843,3481959),(845,284753715345052500267926495249),(848,63140926257734657715737494368144728136),(852,1966191),(853,12550815916),(856,133605831155925),(858,3449203),(859,8781618567368733237383),(862,1094502817254269082),(863,12550815917),(864,116011027546259),(870,12550774938),(871,316949224343168704206558650393),(874,8191340772507981660298),(875,2596457951153752797660602337820734),(877,10551947485560401289245),(878,8523413693780991590534),(899,963870386016215063),(916,16242131067),(932,12550750235),(961,8855473044873370263623),(985,12322920481182758551622),(986,14832836817),(987,8781650092016033448017),(988,8781650092016033931406),(989,16108011631),(990,11142328850567259217937),(991,1117019161626460249),(992,1117024659184681049),(994,3449209),(996,119311441690777),(997,8781636581217151434894),(998,3088737),(1001,2892063),(1004,133605831123122),(1006,16175128798),(1008,38690127728669760684687422),(1009,1080990364070625361),(1010,1080950781651853342),(1013,8781695141207319634086),(1014,71939277598836844201033870),(1015,3547423),(1016,11142328873108589961258),(1019,1080983767806247005),(1020,15790989454925271646270),(1021,2482463),(1023,1117005967486820430),(1025,193521630543951),(1026,1094477525801844870),(1030,1288059732078305294),(1031,139104596877450),(1032,1139547611231568050),(1033,3514721),(1035,3449143),(1038,999917878961135639),(1039,38690127647603318124593178),(1042,2580767),(1043,1040449725382910154),(1045,1121528814205984976),(1046,1292593570355953678),(1047,3481903),(1048,932332543839166598),(1049,15385134060407697850418),(1052,3449175),(1053,2810143),(1056,2547999),(1058,139103053766856),(1059,1117010367546597430),(1060,2892119),(1061,3416445),(1062,3514655),(1063,136905573982361),(1065,981904030141407378),(1066,213310893555784),(1068,12550815883),(1070,1117019163639873575),(1071,1818735),(1073,986402131471908998),(1074,842272648134213766),(1075,1139547611231699122),(1077,2892111),(1078,3416411),(1079,9298280537558256320614),(1080,1139547611231748312),(1081,136350046101534),(1083,26599578080276728162492430),(1084,14631256187),(1085,12483543103),(1086,990912328639307915),(1088,108203325476542386792874022),(1090,1135026963468754974),(1091,136354877939814),(1093,16107036775),(1095,16644964481),(1099,8322482288),(1100,1089973926376145066),(1102,1035947773277192231),(1103,12549775403),(1105,113810124980367),(1106,963870386017198219),(1109,1693419988129865753),(1110,71939277558301695017074823),(1111,1135028616293875868),(1113,9335052420824927125704),(1114,139102986346675),(1115,16980344949),(1116,16979501149),(1118,968387732693991562),(1120,1103514963975757970),(1122,111230510447909475455975504),(1124,131955220938833),(1126,1094495120404332698),(1127,1040449725315760270),(1129,1094495120403939478),(1131,16174710956),(1132,8191327264458147061907),(1134,8191322758109539254407),(1137,8966117539351138853014),(1138,9187573055923462799573),(1141,999917328870744214),(1142,819734300642762767),(1146,999919527894032538),(1148,1094498968359362743),(1153,4612181464419681255486),(1154,8191345281055680217292),(1157,120409074057375),(1158,4722762847470978908182),(1159,1288079525166702614),(1160,134702725243050),(1163,38688873210443563975000081),(1165,1040449725517127830),(1168,38688873214947163602370582),(1169,837748699420680207),(1173,316950433490421309162979311645),(1174,1121530462466654360),(1179,999917878962176135),(1180,8781650092566125297799),(1182,69521425955105635693084872),(1186,11544125583),(1187,37481017459623294560436276),(1190,136904701575337),(1192,71939646596776410226475208),(1193,1121530463808970968),(1195,1040450275608510671),(1196,9298276039463033012434),(1198,34457706651298202730954770),(1201,1040445877024710791),(1203,55499650356856903830861492215396040783),(1205,968389382498336903),(1206,16174710952),(1207,1135044011537268916),(1208,134702725242923),(1212,1657391190909968464),(1213,316949526353262665232019570710),(1215,1135043455740772441),(1218,131957301805227),(1219,91819019985034),(1220,36573216146140614382264334),(1221,85222285721734),(1222,109411541598346),(1223,16711876725),(1225,972895731106177177),(1227,73148203422957272563351750),(1229,1139544311555875029),(1231,116008611299462),(1232,1474705),(1236,83022926962826),(1238,74962256325246109491724454),(1239,37782990556524378771939345),(1242,15975686546254390026262),(1243,968358042658750598),(1244,118207768879242),(1245,136905506881717),(1246,14161502355),(1247,1400987),(1250,8781695141208057626792),(1252,16712106073),(1253,136903762043084),(1254,71939646596776410427867342),(1255,136903761952921),(1257,16241868923),(1258,13208918155969268596774),(1264,1067475172176052429),(1265,999917328870719511),(1268,8191340771957957787802),(1269,1121529911972421813),(1271,1139547611231813862),(1273,1044962122311327951),(1277,8191345281055679996051),(1280,16980345005),(1287,12215181446),(1289,38689795687281931873615889),(1290,12618090910408166268950),(1293,139104932790453),(1294,28411823044005510452027406),(1295,139104530170037),(1296,1974452),(1303,119861331779735),(1304,12550750355),(1306,1117015313335664729),(1307,9335052420824927109274),(1310,1103514961828012178),(1312,1089992620221554834),(1313,16175055055),(1314,98416425255046),(1315,8966135548799832473746),(1317,1094498968963571890),(1319,73450582456316567458594962),(1320,8781690634857772138630),(1321,12617969311018801094687),(1322,1040455773166624934),(1328,1139544860774793372),(1330,716156463526068362),(1331,15637840043),(1332,1049465171377447046),(1333,1035947225669755014),(1334,113260302041103),(1336,12215107647),(1338,999919524135018579),(1341,12987084357369613451293),(1344,10551960991961706651670),(1345,133055739748507),(1346,1491007),(1347,1139547061408858292),(1349,995415378779332754),(1353,1117012564556595289),(1356,120409073991839),(1357,138553096110173),(1361,73146911988722732079726738),(1362,12080996520),(1363,139104933011692),(1364,139104597442732),(1365,549710667370013839713662861458),(1366,7490215850328657715346),(1368,1657395039200673872),(1369,819742550939803702),(1370,1135020365459718225),(1374,15643401986588910796859),(1375,15503966415),(1376,1135009371282956318),(1377,16913465473),(1380,136349643120727),(1381,136353804386393),(1387,14362542169),(1390,927827294809628700),(1393,1253404),(1396,111230510033570063199215696),(1398,119311374590104),(1401,15973703839),(1403,136354877808745),(1408,12470512453668838203399),(1412,1294399),(1414,139104395952301),(1422,986403781008244890),(1425,1841989291971141638),(1426,102816619528360),(1428,13023946315373113827416),(1433,102816418250920),(1444,15973703895),(1445,15973671119),(1447,1094495120404078731),(1449,1035941176207327271),(1450,1884271),(1453,139104933011688),(1454,102262299353139),(1456,12483256435),(1457,36876702105759669771960382),(1460,6862891406993494630427),(1463,1139544311555645621),(1467,126449676312647),(1468,1687663),(1474,13208364209916567371831),(1475,224308761436232),(1486,15973703887),(1489,37783433377478382033543185),(1493,1288079526509109279),(1501,14967070798),(1503,16643727447),(1509,76473745663672971553325268),(1510,100061396852759),(1511,16241369211),(1520,702640708787601423),(1523,1116971878398484496),(1528,16913399937),(1530,8117553791813285003411),(1531,9335115473419337425074),(1532,16107815023),(1534,224306613780509),(1538,316945898985494500188786778134),(1546,136905372786904),(1552,1135039059975954544),(1555,1139547061408858291),(1559,16913219677),(1561,133053457809581),(1563,1056880),(1564,16443203765),(1565,2064513),(1566,129),(1573,16107610256),(1576,1071984270166999209),(1583,1966209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2014703 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c222ac03d0ff1 0xf43674459807a 0x98e01e826288c3 0x259a231c03d12f5) (w 0xf43f04465807a 0xaa601e82a888cf 0x722237c03d0bb1 0xf436b41c9807a)) (q (w 0x8de01e823688e3 0x2d8a239c03d0a1d 0xf455e4485807a 0x122e01e86348913) (w 0x4d2130c03d04c1 0xf40874135807a 0xf6601e83d8821f 0x37a246c03d1439))) (q (q (w 0xf433d40df807a 0x129601e86468947 0x7a00dc03d0035 0xf4509401f807a) (w 0x12ae01e85f8894f 0x19f204bc03d012d 0xf453d44ad807a 0x67e01e819e895f)) (q (w 0x222259c03d1255 0xf41fa4089807a 0x12d601e8c0487eb 0x3e2264c03d1501) (w 0x3c4397403d807a 0x1ec05240f18e0e 0x3e641d83a880f7 0x133e051890f16d1)))) (q (q (q (w 0x3f226bc06f01f9 0x9c12644dd80da 0xf8c325402788f6 0x1f418b44e587be) (w 0xcbc219812889d3 0x24e1a0809289d7 0x3f2277c12302d5 0x143e03684f1905a)) (q (w 0x144e300868102d1 0x190228ac4c90666 0x190228bc381014e 0x4a21c4c389013a) (w 0x774415451b90d6 0xaae23d82aa8a47 0x32408a809d0145 0x149e3f7843a813b))) (q (q (w 0x14c633787ef01f9 0xccc0b4886b062d 0x13f458483d8862f 0x13f43de454d8b82) (w 0xd822aac1651612 0xc8a2acc66710da 0x19d41d540e381c6 0x19743f7816a8757)) (q (w 0x73402d822e8abb 0xe9c41d80a2845f 0x27842148355023a 0x16c551455f8602) (w 0x157418a45858012 0x8be11781ca8abb 0x1d122c6c06d02d5 0xb26164875f04c2))))) (q (q (q (q (w 0x1d720a9c82502a5 0xd3a04bc097099e 0x10bc094434f800a 0x254416384b6899f) (w 0x16762eb8458858f 0x113a2d0c66d0751 0x4940e4444f9066 0x16ae21a816c8393)) (q (w 0x5ee0e6894502f5 0xfe22d6c5091739 0x273c30943f9802a 0xca416f829e8b63) (w 0x87214fc347064e 0xd0409440b98172 0x176619981688bab 0x17761a08ae90ba9))) (q (q (w 0x165a127c24f0149 0x156c55445e189c6 0x24442cb45e78326 0x107405b83748bdf) (w 0x14043f840b7871e 0x8440c986aa8bf3 0xb6c1b989868c13 0xd1a1b9c9e9085a)) (q (w 0x2d404385410732 0xdcc20e800b0282 0x11dc28483210656 0xb6c3ee8352810f) (w 0xcac0438081004a 0x142423b8321060a 0x2134234873a804b 0x1aa40cb81e50c36)))) (q (q (q (w 0x27a43bf834905b6 0x1443a78a71119a 0x19c19080250106 0x9623b85090656) (w 0x21e1e783d30c95 0x5061b7836d0439 0xc162dd844308dd 0x2152190c4fb07e9)) (q (w 0x109a19fc33b067e 0x15621a4c423155a 0x98a1a2c34506b6 0x94c37c42638406) (w 0x209403443738dc2 0x16e427c845487eb 0xc4618883a48ab3 0x1b41a085c902d5))) (q (q (w 0x5244de86d48b73 0x2bc32845c98012 0x9ec06784b4815f 0x166448888988c17) (w 0x5b43e980a28c1b 0x183e2d4859f1526 0x11a230bc06d07f5 0x10b230cc0e101f2)) (q (w 0x7a313c429115e 0xe5c0c5463597e2 0xe5e29086cd05c2 0xe9a31ccbbb0e51) (w 0x113441c840f14ea 0x191e2e880868c87 0x82c4b784d912d9 0x6a26cc521042a)))))) (q (q (q (q (q (w 0x136626c864d98be 0x40a328c39106f1 0x1b32081c01508ea 0x7ac31a465782e6) (w 0x7e561801e8c6b 0x7742d78397150d 0x540c7820b042a 0x15821cbc6350cae)) (q (w 0x8540ca81f109b2 0x136400f83970416 0x1afc0db8b24803f 0x200fc01f048e) (w 0x82e2d98b491696 0x1152123c7d302d9 0x9f21cbc28906a2 0x30dc00d44d98a4e))) (q (q (w 0x16ec3a145af8a1a 0x195e06a83a48c6b 0x168c00d465d87ae 0x8cc55445a3950a) (w 0xcac17e83288cbf 0xfd61fa81a885fb 0x6a2d7c5af0c99 0x64c44c401b8b3e)) (q (w 0x5b2326c98509e6 0x1664217866987aa 0x13c2338c57d0b3e 0x1d3c44c80e10386) (w 0x16a42f3807d0036 0x19d62be89d30b4a 0x682040c0810541 0xa941e141a18a0e)))) (q (q (q (w 0x33c070870d0efe 0x165a152c74f018e 0xf0e134864d147a 0x2e613480b9084d) (w 0x76405c814b0399 0x166461c859b1132 0x274c2d7857d0e52 0x76635589d28173)) (q (w 0x147437989390061 0x28f42cb82d903ea 0xa94161832d03b2 0x2a0c20f873b0016) (w 0x4740a481470296 0x16bc4e985a90b3e 0x2e4422844b085e 0xc60c987290afa))) (q (q (w 0xf0c0bbc1770b2d 0xc4134820f0466 0x2e422589d30b5e 0x1712018c57d0e52) (w 0x2264134821d0012 0x2e64e980310b5e 0x2e413286bf03b1 0x274c2d780311132)) (q (w 0x309c29086748063 0x18e44e9857d17ee 0x11e439d84750efe 0x2fd205cc7290062) (w 0xa9645a821d04ca 0x47433a8bbf1241 0xc0430682a504d2 0x1e7c32683330896))))) (q (q (q (q (w 0x274c2be85a90b3e 0x1cec3a780e10c72 0xc423a877f08f2 0x6ac0ec42d98e52) (w 0x2417341d98afa 0x183445a821d054a 0x1fbc26442a588ee 0xa942c986710d1a)) (q (w 0x1434276889703b2 0x15f42d480b905b2 0x38431c89d3179e 0x1dfc23c873b0e9e) (w 0x7c394803108ea 0x40a00fc03113a6 0x1c32018c42908f2 0x11dc10940b9802a))) (q (q (w 0x17e23a805e8207 0xa620ecc54f0a79 0x1604034421388ea 0xa662dd84ae80d3) (w 0x262152c2830991 0x140c274409988ee 0xf0e13f85f885b3 0x16aa20fc5c10ba9)) (q (w 0x9ec27744af8b76 0x13a62e085d88993 0x92a277c4f91101 0x11dc1a1424b90fa) (w 0xd162c183448687 0x129a1fac58107e9 0xa0c25544a78b82 0x12b614184ac8957)))) (q (q (q (w 0x79a13dc27b0969 0xa0409341e78a02 0x2862df80a0824f 0x13c225ac2830a1d) (w 0x13ec18b44f18506 0x143e02c8584862f 0x1452259c5bb0965 0x5942a645158b82)) (q (w 0x22627c80888a9b 0x183a038c33500e1 0x168c1b144f9821a 0x157e184855e86c7) (w 0x79a253c4fd094d 0x170418b41e784fe 0xc862e08320862f 0x16e2141c2830a29))) (q (q (w 0xab424b45158b82 0x11d41b68a4b0796 0x1924051877f018e 0x3922bec01f0b52) (w 0xa0c14d458387e2 0x2a4121849d0996 0x1a74331863f06ca 0xe0432285cd10aa)) (q (w 0xae615c816d0882 0x191431983d104b1 0x88c24a86910d26 0x6741d182430942) (w 0x1354148879505d6 0x130426d8551035e 0x26ec2bc8577032a 0x294c1d483cd056e))))))) (q (q (q (q (q (q (w 0x205c29485a50b52 0x15f430288390d2a 0x7c2b380e1023a 0x1e7c1e684e8835f) (w 0x16b40f8894d0ee2 0x150c4f58497032a 0x1a0435f81af06aa 0x524005857d0c02)) (q (w 0xd6408e82890296 0x2efc14c41af803e 0x1a043d28725035e 0x4f408e857d0c02) (w 0xd640a581490016 0x1a0414c41af8512 0x9a414443a38c02 0x6c3a781af07a3))) (q (q (w 0x15f41e683a2835f 0x524392800b01ca 0xf4408e814b027a 0x1dfc1ac874f0512) (w 0x1e9400f801b035e 0xf462cf863a835f 0xd640d7890b0e75 0x171413341af8512)) (q (w 0x14aa0a1c2690286 0x17f400f44418c8a 0x27c220449d835e 0x45411f8387057e) (w 0x1e8c12984610ade 0x5a421782f3093a 0x18b434086bb02da 0xa1433786650bee)))) (q (q (q (w 0x1d3c06a85a90b3e 0x2572220c3d70036 0x8fc32e82bb013e 0x18b43328117022a) (w 0xe0436286bb0bee 0xaa4050856d05e6 0x1e8c2a082530a8a 0x7c29485a90b3e)) (q (w 0x1d3c06a88790802 0xaee1aa83d70036 0x7c22083551022 0x50e0a18381835e) (w 0x7c24e844b0b61 0xffa220c879035e 0x130c2db41438286 0x24b2250c19d07ff))) (q (q (w 0x7c2a7849d0882 0xa0c3b84441835e 0x166405b85408987 0xf5405044cb84d2) (w 0x36e06d826689b7 0xaec38681890561 0x1fbc332846914a6 0xf540b6868d0d02)) (q (w 0x167c21784410f46 0x1d3c0a1873b073e 0x109a15dc01b01b6 0x135c08e877108ee) (w 0x38443c85a90c92 0x6d458082b88883 0x10f419f86610ada 0x294c1d2816d02d2))))) (q (q (q (q (w 0x205c41c86810ad2 0x110430286010f8a 0x6240c286f30e4a 0x7c29485a90b3e) (w 0xf5407088790802 0xae606d8380836b 0x1ac21e85c3067d 0x1a04234816d02d2)) (q (w 0x47c33786650fde 0x167c2d383a70242 0x15140da406b81c2 0x1c9403583550a82) (w 0x1c340c481850de6 0x1d3c00f83d50572 0x1e8c0a1873b0036 0x1ae06d82bb093a))) (q (q (w 0xa442cc8309154d 0x24120a1c54f09a6 0xba0dac5b30a12 0x1fbc152402f8116) (w 0x22cc171898a8117 0x125c151834d146e 0x292c0728065078a 0x6bc09f847506da)) (q (w 0xae600f806b0efe 0x21e215dc3470d6d 0xc042cd42e381b6 0x6d61b6805f036a) (w 0x1f2438682530141 0x16d40da842f0896 0x125c1e685450e9e 0xdb452582b90a82)))) (q (q (q (w 0x1dfc0d782e308ea 0x6e00f801b00d6 0x6bc1b688110f45 0x6d600f806b0efe) (w 0x272c2fe845314c1 0x153c24b814310e2 0x6c0da87a310ce 0x1ac3bf81af027e)) (q (w 0x94c386401b803e 0x16f437a413f8e9e 0xc1408c41438df2 0x163a08cc467081a) (w 0x10413981fb0a96 0x1d2c19783e507be 0x16ec3b687090e42 0x9cc3924041857a))) (q (q (w 0x4a40b680410736 0x212c34087a50b76 0x8dc2d786030c02 0x1d84020ca9b0a52) (w 0x6d639d8879035f 0x1d3a0fdc47d0e75 0x203215cc2f1063e 0x1c243a582e380fa)) (q (w 0x5b434687ef0572 0x1c940fd84750b5e 0x11f4584847b0ee2 0xc7e45a81948573) (w 0x2de219fc3550679 0x124c3a0434d88f6 0xe0637f87370e86 0xe6e38480cf0e95)))))) (q (q (q (q (q (w 0x1ec438a88ab0ead 0x1e44455874a881b 0x46a21ec4350e12 0x10f420640218042) (w 0x29c456184130d76 0x4d419684de881b 0x1a0400a840d0252 0x11ec2d98a710826)) (q (w 0x2b0c147834d08fa 0xda429e8545070a 0xa344cd847506b2 0x104c340443d8b5e) (w 0x6bc0fd4441826a 0x6be23a835908f6 0xd6456181f10881 0x26b2225c5af14e2))) (q (q (w 0x6540d3845383d6 0x11ec2d9840d0896 0x14f42a28385069a 0x266c21e847506b2) (w 0x16bc523800708fa 0x62401d449386d2 0x54249403b8236 0x27140f584e08927)) (q (w 0x542d9844b032a 0x124c10a8015081a 0x14f42a28359087a 0xda44cd87d9070a) (w 0x11f423a847b051a 0xee45284385869a 0x8541c285b312b2 0x6542688c50881b)))) (q (q (q (w 0xaa221ec5b3161a 0x94c1f28333116e 0x1e8c3cf87710e9e 0x94c20b444b8e1a) (w 0x1e8c1f2874f082f 0x11ec22544938e1a 0x82c21e82150416 0x26840c5440d881a)) (q (w 0x10340c6880501ee 0x74a07bc01508fa 0x18c0b141d3819e 0x28c536871d023a) (w 0x18ac426880d0392 0x33c0e9876d0626 0x82c23e847508f6 0x1d3c2d984bf032e))) (q (q (w 0xe14061870d042a 0x12fc0d181950432 0x2c2400a85b3055a 0x18e0fd847d01ee) (w 0x12dc25f81bb1665 0x16cc03185430772 0x7943fd816a80c7 0x9e439d877100fa)) (q (w 0x3de09887608187 0xd3439d80c30f16 0x12fc1dd8249032e 0x11f403185430772) (w 0x30e2d9847b08ea 0x30c1b885af0435 0x21e4249416380c6 0x70408d888f04f2))))) (q (q (q (q (w 0x153c2a2819509a2 0x63c22941a38972 0x12fc1d9854f0346 0xd3423e84750b66) (w 0x16bc52380b1015a 0x58c29e80c300c6 0x16bc5238007141e 0x6ba0d1c06302c6)) (q (w 0x11f423d873b09fe 0x654105801503b6 0x2b40d18959031a 0x58c2d78a47041a) (w 0x18e1c280630186 0x11f423d813906c5 0x1d8c305870e815b 0xc3c19987510f1a))) (q (q (w 0x8dc21c816a8187 0xdc410c85428273 0x29b400a81b482c7 0x182c382418d83da) (w 0x1f43a7876d0347 0x540fd81af0ec2 0x11d423d818d17e2 0x6362d7847d069a)) (q (w 0x2fc405680c308dd 0x29c423a835908f6 0x29b41a681eb08fa 0x540c6818708f6) (w 0x2fc2056c47d0b5e 0xe6c1e340c383d6 0x221406187a5086a 0x11d41ac834d015a)))) (q (q (q (w 0x61c23d8a7114da 0x11f42d78015031a 0x149c0b540ad8d9a 0x63606784628187) (w 0xd34061c07d0185 0x1d1c0c68704835f 0x1cec1a6847b035e 0xd64056811d1876)) (q (w 0x11f42d78a7108ea 0xcd423740ad802a 0x1e9461786f30b76 0x11ec53883590ee2) (w 0x11f42d78475069a 0x203439d418d8312 0x16ec22a884d0e1a 0x11d41ac847d14e2))) (q (q (w 0x88c05241af869a 0x6ee1218241036b 0x1e438280cf08c6 0x6bc0fd807d00e6) (w 0x14a42dd843b0c5a 0x11d41ac834d08f6 0x1ce0ce847d14e2 0xbec0d7c1f117e1)) (q (w 0x1de43a18715019e 0x1f406780fc8383 0x1ce43b7870b109a 0x7042dd807308aa) (w 0x11d41ac834d08f6 0x96c3a7847d14e2 0x16bc056818d032a 0x26bc373407380c6)))))))) (q (q (q (q (q (q (q (w 0x1d1c397874b0eae 0x200c3b8418d94e2 0x29c41cb8813185e 0x11f423a847b0f3e) (w 0x29b416441c197e2 0x6bc21d81f30c3a 0x1cc0e0819514e2 0x11ec1ac85af015a)) (q (w 0x18c1a6847d08ea 0x1f1445580b880c7 0x1d3c3d185bf089a 0x11d41a68b0910f2) (w 0x18c0cc854f08fa 0x16bc0cc40738b5e 0x1362039c0730a8a 0xeb42bb40ad8b0e))) (q (q (w 0x666031854f03b2 0x706031820b0b31 0x58c23a847d0815 0x6f401741d380e6) (w 0x21640058187036e 0x58c23d847d03a6 0x14e41dc83bb00e6 0x7c4225402f8382)) (q (w 0x66423d80630416 0xbc03988f9002a 0xbc5008194805f 0x4a2017c20b00c6) (w 0x5ac3008681185e 0x1dc40fd807d006a 0x11d423e8b0917e2 0x9ac08e81eb08f6)))) (q (q (q (w 0xbc29b8599032a 0x1a3c51a40358416 0x2a9401a406388ce 0x1ce4e482b8806b) (w 0xd60ca80350d7d 0x3de37980f707f9 0x16ec07b81870081 0x1dc43d28c2f00fa)) (q (w 0x106c43d87610e76 0xd5c3a240418f16 0x2b622a80ad109a 0x11d423d80150081) (w 0x82c500803508fa 0x68c3ac4035832a 0x106399876d0e8e 0x66643c80cf05f5))) (q (q (w 0x21e40cc80ad0e11 0x6663a780ad80fa 0x25fa0d1c51302d5 0x19fa031c46700c6) (w 0x7063b687790ffe 0x16640e9c5370d55 0x76e0f8803483b3 0xd40c7820b03b1)) (q (w 0xf9419041d9805e 0x66439e86ff0e82 0x16bc2fe888f0082 0x1020ccc87910f6) (w 0x10643d888f015a 0x11d423d81d90331 0x76c1a6820b08fa 0x6dc25e40ad802a))))) (q (q (q (q (w 0x10426a894d0766 0x11d423e85af0b66 0xd343a7873b08f6 0x125c2d7801503b6) (w 0x10623e802f006a 0x63c26a81d30ae9 0xbc01a8041092e 0x29c454d8440805f)) (q (w 0x2324031404186b2 0x11ec0178041030e 0x29c400a81db069a 0xd40d7847d0b5e) (w 0x1cec056847506b2 0x57c50d402f88fa 0xd6017820b116a 0x10441e3812f00f5))) (q (q (w 0x106067860b08c6 0x21bc29e84911709 0xc643ab83ad0982 0xbc1a680351376) (w 0x1ec2031c5c10b76 0x1a64031407b8b32 0x1da4067890f0fde 0x1ec01a87570e2a)) (q (w 0x18e2df85bb0416 0x57e2a985570f61 0x27ac31a80630f25 0xd44dd83ad07e2) (w 0x16ec2df815f00f6 0xbc105847d08ea 0x1bec0c3872c80c7 0x1644067891705e2)))) (q (q (q (w 0xeb41f889eb0e2a 0x1e4c3ab8779079a 0x11ec01a89bb0e86 0x18c017847d08ea) (w 0x94c1ac8040806b 0x1e4c3a182210a52 0x10400a87148083 0x1ec2cc87570ef2)) (q (w 0x11d423d8b09006a 0xbc1a6820b08fa 0x1c437d403580c6 0x1e4c0c281891536) (w 0x1c60c38a9a8083 0x94c15480a1156a 0x1de4020871512fe 0x57c53887430eae))) (q (q (w 0xd42a285530aae 0xd3423e847508f6 0x22ac3844035805e 0x1a1420987c50afe) (w 0x16240cf818d0d02 0x25c409c404194e2 0x1a3430e87ef03c6 0x7d454d807d026a)) (q (w 0x1624020807b830e 0x7042a9854514e2 0x542a98a710b12 0x18c1a6847508f6) (w 0x106017847d006a 0x11d402080150701 0xd45388589069a 0x106017855308fa)))))) (q (q (q (q (q (w 0x1be434687ef07e5 0x1c4c03d8139833e 0x1d043aa8777002a 0x11d423d85530082) (w 0x1624031802f069a 0x10623e803514e2 0x1ee38981390eed 0x1d040fa82dd0f51)) (q (w 0x1ddc2ff871300f6 0x1ee2c487410eaa 0x103c27c83ed0835 0x33c1f2867f00e2) (w 0x4d2038ca710b12 0x104c340843503ea 0x29c403887090afe 0x47419f407180f6))) (q (q (w 0x1d1410882690a82 0x1a043f786731756 0x15fc1f284af0d1a 0x1c43a58701086a) (w 0x15fc209407180f6 0x1c241f986ee80f7 0x1a043f7807b0e96 0x1624038819f0d1a)) (q (w 0x29c42c481c114e2 0x1c653885890702 0x1cc0c380f70ee1 0xeb44f58a71086a) (w 0xd402080711376 0x11d423e834d00c6 0x1e2c0fd802f08f6 0xbe2d7801508ea)))) (q (q (q (w 0x65c0ce8a550f29 0x1aec45b83d0806b 0x6c10a874f06b2 0x1662020c8790e52) (w 0x6c1ac80638a72 0xa9439d40718e52 0x1aec455870d1326 0x1d3c3158623109a)) (q (w 0x151414e8771042a 0x1e8c15184970a7a 0x31c1e082cb10e2 0x8441ac80ad078a) (w 0x1ce39488790036 0x166c2da851d0a15 0xf04151829d00f7 0x8441ac80ad00e2))) (q (q (w 0x3de39488790036 0x266c24b84b10b69 0x1c41e080f70522 0x6c1088359015a) (w 0x1e52038c72910f2 0x90c314869709de 0x7e42d4893d006a 0xf1406382150e9e)) (q (w 0xd6405683c10526 0x1ca443c801b0422 0x18a42eb88c481ef 0xccc1ac85a50b3e) (w 0x1abc045873a826b 0x94c38688c51326 0x1dc41998135047e 0x1e7c06380f7104e))))) (q (q (q (q (w 0xc0418384ed078a 0x166c3d185390a6e 0x1c414585fd0b32 0x7e42d285a90b3e) (w 0x1d3c1088359015a 0x21e4394801b042a 0x125c29d895680e3 0xd6405685b4826b)) (q (w 0x1ca443c801b0422 0xa4418485968273 0xf141e48539053a 0x7e42d48243018e) (w 0x8543a78211015a 0x409a899b10f2 0x1ca41ac801b00e2 0x14e407b87a282bf))) (q (q (w 0xa2c1848597154e 0x1e7c284801b026a 0x1ca403880010a0e 0x26143a440f786b2) (w 0x1cec06385970146 0x1cc0be83c90a72 0x3dc1488457053a 0x21e410880ad0b52)) (q (w 0xd6400d81351336 0x1c400081390a0e 0x57c315884d0e52 0x1c40008135006a) (w 0x1ca400d82150e9e 0x1954462403590f2 0x138c2a2802c80e3 0x17f42cd85990f46)))) (q (q (q (w 0x5b2016c72906b2 0xc6c3d185451652 0x167c016842f13de 0x1e543cf872906b2) (w 0xccc0388168805b 0xb428487710002 0xd642d2859f0f3e 0xb601a83cd0e52)) (q (w 0x141c000850500f5 0x8441ac80ad005a 0x16d439488790036 0xd643948211015a) (w 0x10b2016c01b10f2 0x9da038c4291482 0xb9406c40738452 0xb5c149834480f7))) (q (q (w 0xe9a056c3270652 0x1dca06cc66d1596 0x273c2bc40f78f06 0x4e64228878826b) (w 0x184a0afc5af0e9d 0x7c09c8b5b05a6 0x160439641398512 0x4e42fe418d8e36)) (q (w 0x1dda09cc01f0512 0x1464199876f042e 0x2e1a0ccc5a50b3e 0x67e0b681690662) (w 0xa74168821f0209 0xd6c23041058a0e 0xa6c31f85e8835f 0xe0c11280370182))))))) (q (q (q (q (q (q (w 0x2a42f98115022e 0xf6c07e89890c0a 0x4c2f98116806f 0x123407e80370c0a) (w 0x4e12983db019e 0x209c19480550499 0x7424f4037809a 0x2b7421b81ce803b)) (q (w 0x79a026c40f08ce 0xe9a02ac1c700ee 0x1de33286230a22 0x2a600f82110035) (w 0xd0434082990f55 0x48c26481a30c02 0x35c2ef41a380da 0x6cc0b587190086))) (q (q (w 0x16bc049809103ca 0x1794417810f109a 0x1b41e384550876 0x1cb40c6848908ce) (w 0x23c39380d10e2e 0xbe2021c25b1612 0x107c1f083dd03a2 0x30843d885150aaa)) (q (w 0x1a0422a81390b02 0x181c300884d105e 0x1b409184c90346 0x2e8c39e409184b6) (w 0x10c04887431582 0x10e5f8825b1612 0x11c2048c4510335 0xb041c440938b76)))) (q (q (q (w 0xce23a803281a3 0x43e23a802f0e51 0x2ac20c6c33508cd 0x68e27e819b8b3a) (w 0x6ce37a806d0e79 0x1bbc37283d90dc1 0x8c45641c18dda 0x1e441ec8740838f)) (q (w 0x73e2d287850e26 0x1b720e8c6c10815 0x141457941d381f6 0x76e17e829083b3) (w 0xb520e2c1c50001 0x40e282d10f6a 0x71615381da8003 0x76e017895706d2))) (q (q (w 0xa620f3c19714a9 0x6ac35541ed87aa 0x7ce09e82688357 0x119c21883310c95) (w 0x204c27584e5081e 0x146c18a420b88aa 0x10b421382d7085e 0x1a042678422842f)) (q (w 0x5ac2ae860105ae 0x132210bc217023a 0xc12034c069104a 0x195a10cc4fb0666) (w 0x1334163421f87b6 0x14243f542218a46 0x89600f843a8447 0xda082c28d0209))))) (q (q (q (q (w 0x215211bc509054e 0x1e82124c4310866 0x1484387424d9496 0x9de2df85c10e26) (w 0x17720d1c5c10345 0x18a13cc6a50d02 0x16bc6194063816e 0x63c170859a816f)) (q (w 0xaa6476816a831f 0x75644781d50df1 0x223c30086810cd2 0xae432482a88573) (w 0x474217873b0b5e 0x774135859b154e 0x5fc0c481eb03ae 0x2dc2d7877f150a))) (q (q (w 0x1e8c09f84da8553 0x10bc15cc545027f 0x7740c78597154e 0x16bc3bf81eb03d2) (w 0x2aa205bc0b70552 0x63e29080b70a9e 0x1aac0e680090439 0x2dc2d7855b1132)) (q (w 0x148405b8aa9031e 0x13c444f840483bb 0x1141ff86f08553 0x1b437086f90286) (w 0x94c38541438366 0xfec154885d033a 0x128439c41438286 0x1cbc39e87410476)))) (q (q (q (w 0x16bc0a181b38dfe 0x8ee2a285e08287 0x18140e1881706b9 0x67428080fd0956) (w 0x1c145a983fe8553 0x1dcc3a3876f0eee 0x155c10884ca858f 0x2dc32f86aa8423)) (q (w 0x22742af84f28597 0x19a421784030b36 0x217441c8681074e 0xfec1e386050c02) (w 0x223c56580b701fa 0x7740d980f10f76 0x4fa169c5af0efe 0x7bc0e0413f8b5e))) (q (q (w 0x10bc2cd84f313c2 0x2aa42a2863d027e 0x1eec44782d300da 0x6cc05b82cb032a) (w 0x4fe2d7877f03ba 0x1d2a0a1c1ef0285 0xa0c2a682c708ee 0x4fc0a187510e02)) (q (w 0x6543dd888f1596 0x6cc07880b70596 0x1aac2d7877f03ba 0x20c07a413f816e) (w 0xc1c191808502e2 0x166c2b084f30602 0xae455440f5816e 0x2dc07a842f0287)))))) (q (q (q (q (q (w 0x16bc3bf81dd0596 0xdcc12040f5827e 0x16bc5598341033a 0x1fdc0b641718302) (w 0x1994316868102e2 0x24341d287e30cde 0x223c56580f50526 0x6040be877f03ba)) (q (w 0xb940e64171827e 0x5c40a38a99007a 0x7744478acb016e 0x5c609f847f0efe) (w 0x6ce54c80990399 0xae638780d50ea1 0x1c4c37081750e15 0x1d340ba86e68597))) (q (q (w 0xb4e16580d50eaa 0x5b40d284030ddd 0x1994209881301fe 0xae416986a50d5a) (w 0x31c0d980f50526 0x223c56580b702e2 0x16bc3bf81dd0f76 0xae207ac13f0302)) (q (w 0x8ec0cc417185a6 0xb2c3a6879b07a2 0x5c448680f7052e 0x1a1c34285d70f8a) (w 0xb1c464846702d2 0x1dfc09f818101ea 0x7744478acb0b5e 0x1d3a07ac5a30f76)))) (q (q (q (w 0x16bc3bf870d01aa 0x7d45ce81c081ef 0x168c28085070b7e 0x7d437c86f101ea) (w 0x5b209fc0f503ba 0x18ac591881317fa 0x1c742628241024e 0x61c2db825300f2)) (q (w 0x10543b787770552 0x4fc3998b530dd6 0x1dfc0ee8acb0b46 0x1cea09fc0f70b5e) (w 0x1b439d41718552 0x4c43b417182e2 0x1ce43cd801380da 0x23c0c5815502e2))) (q (q (w 0x77456585a3027e 0x1aaa047c0f70efe 0x1f4129840503f2 0x1cea09fc7390f36) (w 0xe9433787ef05c6 0x2dc047813f052e 0x3dc3bf81dd1596 0x9040dc8372811f)) (q (w 0x19bc335862d0cb2 0x4fe0ce8297074a 0x1ddc0b8c47f1485 0x22e42b6419984a6) (w 0x5c420a877702da 0x18ac31188130d76 0x67409f81990482 0x77456580f50b46))))) (q (q (q (q (w 0x23c0c080f70efe 0x1aac4da868c8333 0x5c43b7833502d2 0x1e6c44386f104a6) (w 0x2dc04781810332 0x77456580f50b46 0x5c4382408f81ee 0x1c2c07b8181027e)) (q (w 0x2b2c07a85a3011e 0x1b8209fc77f03ba 0x1bfc154806d03ea 0x168c047870b027e) (w 0x16bc3a780f701ea 0x1aac32f8560811f 0x3de2df816881eb 0x7bc0ca821101e9))) (q (q (w 0x4fe0fa80b703ba 0x5c60d788b9066d 0x1bba0ccc2b108d9 0x1e42009c1990026) (w 0x4c0ccc6f90d36 0x285403685308027 0x4a0d7c7090dc2 0x16fc0cc401385f6)) (q (w 0x1ca439d81af0026 0x29c40c581550856 0x23c24d85af0efe 0x774565813f02be) (w 0x16fc0b840138f42 0x1e2a0aac72b0e42 0x20c432417181da 0x258c08e80ad04d2)))) (q (q (q (w 0x21b420a833d08fe 0x121c333832d066a 0x1e4421b835b142a 0x5f40aa85bf0df2) (w 0x5f4282815502e2 0x1bf40768708815b 0x1ca40be80ad04ee 0x4fc0af808f0efe)) (q (w 0x4c3d081dd1596 0x11e411740ad8422 0x84400980ad1532 0x4e05b88d7016e) (w 0x1dfc00980d50e19 0x3140b6401382be 0x2dc07a40ad834a 0x2a62062c01303ba))) (q (q (w 0x1cec0a3847902f6 0x2b43e683d081db 0x1e8c3cf870d0a8a 0xaba056c88f1552) (w 0x9ac0e681b7000a 0x2dc2d9817308fe 0x142413f804c81eb 0x2b429b80f50b6a)) (q (w 0x5f43558aa90d52 0x8440ca80ed0e76 0x23c2d780b7018a 0x223c565813f02be) (w 0x1c32026c01303ba 0xf1c30081cf0082 0x50c036842f01fa 0x2b2c3bf86a90382))))))))) (q (q (q (q (q (q (q (q (w 0x2dc3838165111e 0xa042d781dd0026 0x10ac09f804d02be 0x4fc02681650316) (w 0x5ac439401383ba 0x186c417884d08b2 0x29b400f8b7903ca 0x14840a782cd0542)) (q (w 0x6540fb81a70422 0x6140cb85d3036e 0x5fc0c485af150a 0x47400980b7002a) (w 0x13600a85b48083 0x53c085408f8026 0xe741fb89e10236 0x222056caa909e6))) (q (q (w 0x22639c873d064a 0x8c071832d0585 0x10bc08e80c70216 0x19c123816a818b) (w 0x46c1e687b501c6 0x12ec2858089018a 0x165c21781610a6e 0x6143bf80ad0b36)) (q (w 0x47400a817f150a 0x6f40df808f0082 0x99c0318a3103ee 0x16bc44c818f111e) (w 0x4c05b81891896 0x1b45f3825e8083 0x9e4022406391da 0x180441781e507d2)))) (q (q (q (w 0x224031816b0c0e 0x1baa031c88f0b5e 0x196416c877304f2 0x23240b586070c02) (w 0x1ccc19283168113 0x142453680890e7a 0x223c020829300c6 0x2a143bf8899031e)) (q (w 0x13dc08e817f0b5e 0x7dc0df8c4b011e 0x26fc05b80130312 0x1aac13285ee8083) (w 0x1040f8851d032a 0x9e2020c0b7011e 0x18e2e085550c2a 0x29b4284804503c1))) (q (q (w 0x13dc37380e109e2 0x38403187508113 0x13dc2d78089096a 0x29b4284873880c7) (w 0x9e430a81e30786 0x1cbc372873d0b82 0x16d42d784f700c6 0x9a40fc826b0386)) (q (w 0x42c1c9803a80c7 0x8bc002845705da 0x8c42cb84ed0b8a 0xc7c1088233041e) (w 0x9a403181f11442 0x5fc00a804104d6 0x4c54281850312 0x4e2d7877f016e))))) (q (q (q (q (w 0x118c1e381231245 0xf5434681a48077 0x1bcc03684690fde 0x1063cf81390f46) (w 0xee1e3803b17c1 0x9a420581d111b1 0x1bca031c5b30026 0x542044c79f0aaa)) (q (w 0x7a047c26f03fe 0x24003801b100a 0x19941888468800f 0x38434686810fde) (w 0x30f428180c2815b 0x2f2c3588612816f 0xfe2061c02f06b2 0x15dc2d989cd09a6))) (q (q (w 0x11dc017853d06d6 0x7a437540c58186 0x1c341eb8283094e 0x16cc00a89c50982) (w 0x6543a7873b01c2 0x8843cf81390152 0x2a42d9894d032a 0x1dfc061847908ee)) (q (w 0x4e400d8215005e 0x38c2b889cc81c7 0x16cc0618477018a 0x6c23580c5805e) (w 0x1e7c07084c281c7 0x38c266873b0e9e 0x4e410a877f079a 0x11dc23c801b005e)))) (q (q (q (w 0x6c06285370aee 0xd64017818e818b 0x2e2062c139018a 0x2ddc3b840e387ae) (w 0xe94045866e81db 0xbc071877e8117 0x1cec3a780e10116 0x11dc076877108f2)) (q (w 0x1dfc06284970186 0xbc00d8139042a 0x30f427d819a8117 0x31657b879e8187) (w 0x103a071c9d50af1 0x30f41f284171172 0x3d61b687a081db 0x1e8207ec53f0f41))) (q (q (w 0x14a42b1411b8a82 0x50e40287a0827f 0x1e820a7c5290931 0x14d43d041518a76) (w 0x586294821c82ab 0x5a20b2c52906f1 0x30f40b64169987a 0x5c661e856c82db)) (q (w 0x15aa0b9cc3d0add 0xda43d0417b987a 0x63e1b587a08317 0xdea0ccc52906ed) (w 0x14e43d0419b8a52 0x4a661e8128834f 0xf1a0d7cc3d0b1d 0x23343d041b3987a)))))) (q (q (q (q (q (w 0x6e629488c0836f 0x103a0decc3d0a91 0x30f449041bf987a 0x73e61e881e8383) (w 0x265a0e8cc3d0d15 0x23943d041dd8a52 0x78e61e841283c3 0x11320f2cc3d0875)) (q (w 0x30f422a41e9987a 0x7de3ec87a083df 0x1e820ffcc3d08c5 0x16543d0406580ca) (w 0x4de09b87a0841f 0x119a108ca4f0f41 0x15943d04215987a 0x39607287a0843b))) (q (q (w 0xb0a110cc3d08dd 0x291c3d04231987a 0x8ee5a787a08467 0x1e82123c6bd0f41) (w 0x2dbc3d0426591a6 0x9de2fe87a084df 0x122a13fc6130f41 0x30f41784281987a)) (q (w 0x98661e82608507 0xbea14bcc3d0d41 0x30f406f42a9987a 0xabe61e84a281bf) (w 0x9ea027c529009d 0x30f401e427b987a 0xae62948342807b 0x1062106c20d0f41)))) (q (q (q (w 0x17c3d042c3987a 0xb1e61e843e80bf 0x13aa166c52905fd 0x14a411742d3987a) (w 0xb562948898845f 0x1e82164cc3d0591 0x14a428742d990e2 0xb862948a3c85bb)) (q (w 0x1e82131cc3d04c5 0x18243d04025804a 0xbc661e866885db 0x193217ccc3d0c85) (w 0x30f408c42fb8a52 0x7e294801e8233 0x113a17fc5830f41 0x14a43284301987a))) (q (q (w 0x1c62948070860f 0x105a187ca1f0f41 0xbc3d04311987a 0x67e61e819e805f) (w 0x1520b1c1630f41 0x43d04055987a 0x24604887a08003 0x1e82105cc3d0415)) (q (w 0x238c3d041db83b6 0x63661e818c8627 0x85a019c0330f41 0x30f41124217987a) (w 0x30f413c42258a52 0xee61e803a84f3 0x1e820d5c5290355 0x3d436a408b8116))))) (q (q (q (q (w 0x2fe42668350862f 0x26e04d872a8633 0x79218dc68102d1 0x15fc110431f8fde) (w 0x1b41304325886a 0x26e04d879084c3 0x93410680b104c9 0x212407b40b18422)) (q (w 0x4141a581a08423 0xd1c191410588f6 0x4c41d5424d80fe 0x16840f74337921e) (w 0x273c292857a867b 0xa341a981b9011a 0x8c17e81c70332 0x2cc085802b08ee))) (q (q (w 0x64c0b041998b5e 0x64e1358269039a 0x16bc04681890331 0x1cec26e86f28333) (w 0xa4416781348373 0xbf40468199031e 0x42c011802b038e 0x4d62d784770166)) (q (w 0x1e8c1ea8211074d 0x1dfc1aa80c70333 0x2cc08581c7065a 0x4d609a85af08ee) (w 0x2320e6c3d510b9 0x185a108c5af0312 0x1d3c3798795033a 0x13dc063873b05fb)))) (q (q (q (w 0x8442d781350a12 0x8c015834e826b 0x42c09a8375051e 0x90a085c5af0166) (w 0x18b41d38847039a 0x7bc0f281f90cda 0x166424b835903ee 0x168c27b85090aee)) (q (w 0x5408541cd8efe 0xdd40cd8391039a 0x23409a88531516 0x16bc0598355018e) (w 0x42e05989a8811b 0x42c19183470371 0x29543dd81ef109a 0x7c06385a30606))) (q (q (w 0xd9c0d080f5029e 0x42e046847b077a 0x4d600f82610de5 0x7de378806d0365) (w 0x4d60fb81350e9d 0x93435486dd0e76 0x168c0d0810b000a 0xef423d85af018e)) (q (w 0x3d40a7801f06ce 0x31c09a410b811a 0x29542d1801f0f76 0x53c08582e50606) (w 0x4d604680f50b5e 0x141c16881c70015 0xd9c23d80b3026a 0x4d6046810b05ca))))))) (q (q (q (q (q (q (w 0x2172040c0810015 0x1514385857704a6 0xed41218533033a 0x2c07787610406) (w 0x1d3c31686b50326 0x2043dd81e503d2 0xd5406385a3026a 0x7c1d8847b0166)) (q (w 0xd9c16f82910842 0x42c172830314aa 0x23407a85af029e 0xb6c0e240818e76) (w 0xec401b8303004e 0x9e23d8509077a 0x42e3a583370e89 0x16bc01486dd0359))) (q (q (w 0x25a014c08d029e 0x21342d184ad0306 0x4045aa809783de 0xb406385a3000a) (w 0x295404080b30e76 0x16bc0a7808d0052 0x8541928a92826b 0x7fc2cc85770b22)) (q (w 0xc8c0c8832d0f76 0x31c2d1802301de 0xba4005802d08f6 0x2cc183873b026a) (w 0xef40ee838f051e 0x2954040847b0762 0x4d60a7808d0052 0x1eec0ff811d0325)))) (q (q (q (w 0x168c00580230322 0x1cec01680b3018e 0x16bc0a7802914aa 0x77414782e9026a) (w 0x23423d83b1077a 0x1d240ff41938102 0x2a6a0d0c05b0b46 0xc8c19681290b32)) (q (w 0x19c0f186810342 0x1bca0d0c5a30366 0x6cc03681a10306 0x64c002810116aa) (w 0xe3c0148a55026a 0x168c0ee8307029e 0x11ec2d780b3018e 0x20401683bd0762))) (q (q (w 0x6ea014c73b011a 0x23b40368079008a 0xfe12d803f0b46 0x7940ff81b30c5a) (w 0x9b2022c7bb0b46 0xb3c4f9813582a2 0xdc19581db00b6 0x1b7201bc47b0a12)) (q (w 0xdc0028053026a 0xdc028845a806f 0x31c0c480450a12 0x20401683b108f6) (w 0xa40c581050e76 0x14080808d077a 0x25a01bc0b30b5e 0x31c2d182370f76))))) (q (q (q (q (w 0x12b2022c02d08f6 0xd1c3548097863e 0x31c2d18037008a 0x1cec040802d0762) (w 0xef4014818b020a 0x16bc0028101011a 0x2d5404b40378166 0x20401680c70b46)) (q (w 0xdc014818b004e 0x902022c08d0e76 0x6743708243049e 0x18b402388ed00da) (w 0x7dc0f281ff0366 0x141c16881c680db 0x3bc5aa806c812f 0x11412d800b001a))) (q (q (w 0x16bc05980c70b46 0x9c39d8081005a 0x234014818b006e 0x1b6135810a808b) (w 0x90c120825d0369 0x11c036819d0786 0x6cc30e862d023a 0x341aa81e503fe)) (q (w 0x4741d580a2801b 0x1e2419b875f04d6 0x171427b82d7001a 0x31c2d182bb0c42) (w 0x20401685af06aa 0xd1c01b80270e76 0x234014818b008a 0x3601b80b30016)))) (q (q (q (w 0xcb4013c6650635 0x41c56581c7074e 0x2cc1aa80c70efe 0xa62d7800d08fe) (w 0xde14782df06e9 0x14844a98b550231 0x141c194832d0052 0x41c042802b0b46)) (q (w 0x3423f80b30b5e 0x15dc06c4029803e 0x7c01486a903de 0x168c1c68391031e) (w 0xa63bf8355018e 0x1841eb80270509 0x1dfc3cf874f0e1a 0x5f40c08029012e))) (q (q (w 0x41c452803705d2 0x16bc23f80b306aa 0x2cc4314027801a 0x267a014c00d01f6) (w 0x1d9a01bc00d01f6 0xb2c38740458136 0x1e2a022c0451156 0x11413f8a9b06c2)) (q (w 0x125c07e826d0a8a 0x7a43e281ef0cf2 0x1163dd81e30d4a 0x22740ce816f06c1) (w 0x19e402281f90486 0x1eec0f4881703de 0x1c6421b841e808b 0x1143a886e70e96)))))) (q (q (q (q (q (w 0x168c3dd81ef1026 0x16c0c0817d157e 0x31c521803700b2 0xb416b85af06aa) (w 0x11fc1d883bd03ba 0xde00680270052 0x11600685af03a5 0x15dc54d83610585)) (q (w 0x2d540f786790b32 0x62c0a7817d008a 0xb401b8391071e 0xb5c1aa85a30052) (w 0x5fc01383b1001a 0x2cc5324027801a 0xf5c01e4029801a 0x267c07d877f0e1a))) (q (q (w 0x3423f80c70052 0x2cc18e4029804e 0xa400285af001a 0x7c19682208053) (w 0xa41de80f50646 0x3423f8429085e 0x9c3e585a309ee 0xcf405d82208053)) (q (w 0x228c01440378b46 0x20c2014c00d0166 0x267a011c32b0046 0x1160068029028a) (w 0x7bc3368ad7074d 0xa2445a821a80c3 0x168c030406d8036 0x3a43bf806d06aa)))) (q (q (q (w 0xcac27b804501f6 0x16bc23f80b3018e 0x51c20e8179004e 0x5144c68029001a) (w 0xa600680b30052 0x2c0cc80830f6d 0x142423f86a903c2 0xd5406385a3067a)) (q (w 0xa4c5178027001a 0xa34159819b0efe 0xef4059802906ea 0x4c43c402b8056) (w 0xa4015804586b2 0x1424011402b877a 0x9c015847f0166 0x5f454d4023801a))) (q (q (w 0x1861ac85a30442 0x168c1968af70345 0x1f0407580948103 0x168c10a827f0102) (w 0xc8c1968061145e 0x20c0c8832b09ee 0x9c015802308fe 0xdd2011c00d0052)) (q (w 0xd40d38a8b039a 0xcac01183550036 0x11fc05980c70106 0xac0148a2f0b5e) (w 0x732011c00d004e 0xcac54583750722 0x8c4cf808501f6 0x11fc0598355018e))))) (q (q (q (q (w 0x28bc01385af001a 0x32011c02b0052 0xc1c2cc84f700c2 0xa40118165071e) (w 0x20c419140358166 0x9c0158035065a 0xa4011819b01f6 0x3ec01c800d0166)) (q (w 0xa401580230336 0x3423f80b3004e 0xedc1f587ec801b 0x614080402388f6) (w 0x45a013c5af000a 0xa6179811501a2 0xaaa015c3af14d5 0x209a01ac957001a))) (q (q (w 0x5aa01cc0350f6a 0x582030c075025e 0x54c0514075916a 0xa5402784468103) (w 0x53c28687bb17f2 0x10cc2188946810b 0x1644598288811b 0x2d4156800b0296)) (q (w 0x3d413288eb0796 0xbe017802d0036 0x12e05b804b01ad 0x5a202cc27f185d) (w 0x35c124409587ae 0x6fc426833100c2 0x25e2d181ef042a 0x168c11f88410145)))) (q (q (q (w 0xd41f8804e8137 0x46c2a281ae809f 0xfd430181f91096 0x2ce13980e10352) (w 0x12bc11382bf0119 0x1a040b8817302da 0x26c30286010f8a 0x2362d180a30382)) (q (w 0x5aa051c5a30145 0x168c11f40b58b46 0x3462d182408177 0x6ca06cc5a30485) (w 0x168c0df40e98b46 0x3ee2d1890281d7 0x70207ec5a30cfd 0x168c0f141018b46))) (q (q (w 0x42e2d181e4820f 0x7ba08cc5a303d1 0x168c0ff411b8b46 0x5462d18214826b) (w 0x8c20a9c5a30441 0x168c04941618b46 0x5962d184728127 0xa0a0b5c5a30909)) (q (w 0x168c157416f8b46 0x5e62d184b282e3 0xb1a0c1c5a30641 0x168c2af418b8b46) (w 0x2762d1809c8323 0xc120c9c5a30ab1 0x168c17c41998b46 0x6862d183008337)))))))) (q (q (q (q (q (q (w 0xc4203bc5a300ed 0x168c2c641a38b46 0x6ce2d1820a835b 0x85a0c6c5a30319) (w 0x168c10c41b58b46 0xee2d1803a8377 0x2da061c5a30185 0x168c11240b78b46)) (q (w 0x3b62d180ec837f 0x6e20e0c5a30649 0x168c03041b98b46 0x2062d1808080c3) (w 0xc4a025c5a30095 0x2401341c588ea 0x71e29085e6804f 0x10920e6c475062d))) (q (q (w 0xa9c01a8105071a 0x3e432441058a0e 0x107c37340f981c2 0x2b2401e41d38ea2) (w 0x10c3b041db81e2 0xa74079807b0de6 0xe3c0a9832d0646 0x24038800d0132)) (q (w 0x10bc21684f7003e 0x1f2c28384770852 0x22439d404385ca 0x1874021826b0386) (w 0x141c27b801f0216 0x10b400680990f96 0xc8a021c2e508ee 0xda03dca6b0f6a)))) (q (q (q (w 0x74c0a987e501c2 0x75201bc11b1026 0x1d02044c2f10aee 0x15cc42383d501c2) (w 0xa4c53480ff0752 0x5d43a040f38efe 0x3fe39e86e50e72 0x104324803f08d1)) (q (w 0xb3c2b980ff01c2 0x3cc19189e90e9e 0x1fbc31686650bae 0x22434686810d0e) (w 0x1ec01b806b034e 0x1402180f50efe 0x10bc1aa850709ee 0x16bc3e585090852))) (q (q (w 0x11dc216800d0132 0xac4034403785ca 0x1d8439d87250406 0x2c7201fc7a50e9e) (w 0x11dc214404185ca 0x75c0e5404385ca 0x2114313830b00ba 0xb9423b80430892)) (q (w 0x1d3c1e187be8087 0x9ac0e1818901d6 0x7c085861d085e 0x2114191802b059a) (w 0xae421489e9119e 0x1423b80410086 0x40c35485af05ca 0xa74038402b806e))))) (q (q (q (q (w 0x11dc015828d049a 0xae01b82e50012 0xa2c214818708b9 0x14240db80050566) (w 0x10b40c7824d0f96 0xb9401b802b08ee 0x1dfc0c481da8083 0x29a402082d9036e)) (q (w 0x63c03d8099049a 0x10b42148509001a 0xdc01581b70f96 0x16bc172800508ee) (w 0x42c30e82c8800b 0xe41358b55003e 0x19c2d784770852 0xb940db800500a6))) (q (q (w 0xde30c874e8057 0xe65aa8bcd05f9 0xe201bc293006d 0xac3bf800500fe) (w 0xdc01240398b5e 0x1dfc00280670072 0xac00480710b5e 0x11dc216842906aa)) (q (w 0x14041873b05ca 0x21340d686f2800b 0x2d2012cb610236 0xae42680e111da) (w 0x1074036811b0076 0x94058877f0466 0x4ec08e85af0012 0x2d5424b80050296)))) (q (q (q (w 0x4d40c480f0804b 0x2c4119841d00da 0x2d540a2811d0012 0x140a58497004a) (w 0x33c24040098b5e 0x245b0813502be 0x52c5aa811d004a 0x140a2873b000a)) (q (w 0x140a2873a8013 0x46c0158134804b 0x47414f82d10d52 0x1dfc23b8509064e) (w 0x1441728009119e 0xae01285af000a 0x1d3c3d280b30e49 0x22cc125842f0ec2))) (q (q (w 0x52c09d802b031e 0x1dfc23b85090f72 0x942d78051119e 0xae004800505ca) (w 0x4e43d183d504bd 0x52c08e802b0e9e 0xa4c2d788cf0efe 0x11dc00485090656)) (q (w 0x94002805105ca 0xd5407c874e8057 0xa4c3dc811d1166 0x9423b85090656) (w 0xb9400488cf0efe 0xde00285af00a2 0x4d43548103007d 0x2d8401b874f01c2)))))) (q (q (q (q (q (w 0x5140a5813b023a 0x233c3bf802b004a 0x1402882e50012 0x7c04540058b5e) (w 0x9607a84268013 0x2ec0de82050c81 0xde0b180b08057 0x6415a82f30a2d)) (q (w 0x192404a80eb008e 0x21340838681101a 0x46c33680d5074e 0x3c21983888073) (w 0x4540b681690582 0x18ac2fa8813022e 0x123405d809b008e 0x4bc014403b819e))) (q (q (w 0x20340b68169001e 0x213440981170146 0x73a007c0cf0bea 0x82409784330a5a) (w 0x187c2e185cd0a56 0x3042f485eb0bda 0xb14008809f0716 0xfe1138117022a)) (q (w 0x10cc15f802b0149 0x5b40b4812f002e 0x180434680a3101a 0x89c01f85f10bee) (w 0x18ac455817301a2 0x33c01d800f0d86 0xccc0da400f87ca 0x33c04d402b80fa)))) (q (q (q (w 0x11ec3b8403f84a6 0x3242e881b28083 0x213403082a9019a 0xe6c15440438236) (w 0x54a028c10d0086 0x196c197831505de 0x16bc02840538236 0xd340fd810f08ea)) (q (w 0x170c12440418082 0x1ecc18a8019056e 0x146030812b0812 0x2152020c0410171) (w 0x18406b809707ba 0x2a02ec11b109a 0x9d40b24061804e 0x39c422834880d3))) (q (q (w 0x3d403281c50546 0x8c01a40658082 0x39c0304023891e 0xb4009835880c3) (w 0x10dc14081530ec2 0x30543d1406b8f16 0x2d5401a877f07aa 0x1e8a038c3cd16f2)) (q (w 0x1ee3cf879512f2 0x6d203fc0410b69 0x62407a86f300de 0x1e7c19981c10f16) (w 0xd460a87710632 0x15e4020817f0e76 0x1be1f8827f0f4a 0x91c05880370741))))) (q (q (q (w 0x424571403785fe 0xbd433c83e706fe 0x70408d8093057a 0x5fc39d810d01fa) (w 0x1e2c016805916aa 0x1e940378497006e 0x159c1cf85af04fe 0x213c2a283f10af2)) (q (w 0x4d440e818a806f 0xd45aa40598082 0x1be1f885790632 0x4fc28f81891895) (w 0xaf417a83e706fa 0x1e940bc8199040e 0x41c3658545021a 0x299c16a4083803e))) (w 0x1c942da80831436 0x1041cf85af030a 0xfc42bc884f0ace 0x41c03700de))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8892371096552592826482),(1,220453289410566),(2,14698537099),(3,12550561915),(4,16711934075),(6,14161666199),(7,299608994709532803707403730969),(9,16980295867),(10,1826969),(13,1458299),(14,59485184133954048623355368225202864200),(15,1007731),(16,7969889740291080093831),(17,8781690628811061928078),(18,8191345281056015335538),(19,86871955923083),(20,46524866334467124885213746017995931654),(21,67103463608334255517196319),(22,14631493755),(23,1040449721489907826),(24,66499000662520686651261062),(25,986406525491798130),(26,127008090284239),(27,136903627317362),(28,302090618292690998554507075609),(29,27506309275421605663858713),(30,67103463572327997010272278),(31,4464359791307088150553),(32,1827031),(33,4501500999977222266905),(34,14631485563),(37,117572537318891282388738071),(38,1949849),(39,72544072590571531473723507),(40,55501069865541801597273180054432768027),(41,549499632980959246),(42,4501469468181418926091),(44,534855081235589565602345508890),(46,20273181379656323534012125382111911959),(47,990912328974811250),(48,7932811606758163406982),(49,626469901239877689665305952412),(50,42041521145599435150644288575350448242),(52,37783396492997435882643485),(53,119854150058013),(54,990894184817901691),(55,136903627317359),(56,16174145625),(57,14905532195049669197853),(58,9335043393282626437235),(59,1022573837773095336522956595222),(61,1657461018422198352),(63,1949911),(64,36874451373270504814362646),(65,136903627595929),(66,74958013047124220634325084),(67,224306345467980),(69,136904163942514),(70,2454453839877118463421898794680342),(71,94905178363248771642662938),(72,139102516387954),(77,2066283061724846440470),(78,86448526675474818955157523),(80,544999332760977464),(81,157232243359766),(84,12550840443),(85,134700644655253),(86,106691799154539989454741535),(87,12550594707),(88,8338914727845095194738),(91,67075511148570),(93,1396146674501828630),(97,549501283926147151),(98,136355549855849),(104,1396146674501730326),(107,1751930493697449994),(108,1396146124410372118),(109,1532082),(110,265742618007527463),(111,4243246565901516333082),(113,108208048306896018057248806),(114,986407080079450226),(116,549499629759283214),(117,67077592023128),(118,9334602006979408224281),(122,120410953375858),(123,193522167382096),(125,563010432668418122),(126,68726859456600),(128,396360749754302486),(130,8892371095452879806603),(131,27716960366),(133,28992028782),(137,846849518421072249273056411654),(140,28186722414),(141,28723593326),(147,2066283055127776673814),(148,23623073872),(153,27202970889757340920266758),(154,549499629759315990),(155,8191345281052122964082),(156,16711630971),(160,8080642294215360282803),(161,842271545871089778),(167,1859699),(168,67077591990352),(169,67077592023120),(170,134705409843314),(174,11585104749883086422042),(176,414375148263784470),(179,9335052420824926757018),(181,549505682375409744),(182,23623073880),(183,409875946682949654),(184,307046006444898092689832861784),(185,1693419987324829752),(187,139104597450974),(188,563017031013302301),(189,1693419988130267192),(193,67077793316943),(197,4501501000527783804954),(198,549499633584955409),(200,586850682084856052814125981718),(201,1927609368179515495),(204,563017031013236765),(205,549711571813479417338653237270),(207,1837662170402979919),(208,4501528034771206815794),(209,36876702132790063360565273),(210,193521630511121),(211,134704335839346),(212,1288061931101593622),(213,1139543209426698355),(215,14020088513050675216444),(218,549711573879460693905315717134),(220,157240767152150),(221,563017031214555165),(223,28991971438),(224,68726859456592),(226,986407080079573106),(227,16980582581),(228,10551947467966604615705),(230,8080642291464701821042),(232,36876296178307006592376863),(236,132506655088799),(243,1040455773166624807),(246,1585335796432035869),(249,120409074057373),(256,13577366650333441097805),(259,14020088513050675347485),(262,124255217016946),(263,9335174018015335997554),(265,990912328974688403),(270,9298276030114096889970),(271,12618117929805699014681),(273,1044962121573064870),(279,8191340774704723353715),(281,8338874179505261527154),(282,1585335795895197713),(284,4612095894375949918225),(285,986406527370879090),(286,1396182408629731369),(290,1253392),(291,1049459124130234482),(293,999920078253867147),(298,3209985700644520189978),(299,1288077327485624345),(304,549495783079272465),(305,36876480744811541320515610),(306,986406526230118514),(311,1139534963089514610),(315,139104932823154),(316,1855622142281760785),(317,495445990749495318),(318,1288079525166702606),(319,139104932790386),(324,16912957563),(331,7707625171273973753493712152436808),(332,193522435817501),(336,8892330556458223648903),(338,157235464626198),(340,67075511148566),(361,193520154042445),(366,7490220367124035100787),(368,1103481976277581939),(369,1288072927828500505),(374,12550840434),(376,193522167414871),(379,11585073225236054728730),(381,8855504620655008465011),(382,8486322008210794602518),(391,139102986346610),(424,15436726383),(458,6288294726163235607563170987892763),(465,157788307914781),(466,1540279456911376406),(467,1540279456911474710),(474,11437499272096421175318),(479,11437373169657520209951),(488,113643565487816607464349721),(515,1040450275608092807),(546,37480131907821365445066780),(559,1288115259294605334),(562,6774859662702258768415709498835023),(564,1288077325875011598),(582,2066283061724846432270),(594,1288149352678932624),(599,193522435842136),(611,37783396483989687744757812),(612,1288061931101593614),(627,37783101318056363772248104),(628,193521630511183),(634,9298244511517264969931),(663,11437499272096421175334),(678,508956791510655001),(727,183),(737,213856219643910),(739,216055242899462),(740,999919527625449619),(741,213308745809960),(743,222652312666118),(744,224851335921670),(749,3547451),(753,1071983720074961031),(761,3449113),(762,3514649),(765,3416349),(768,3383583),(776,3187043),(782,3547439),(785,3383607),(790,3547447),(793,3350841),(795,3416379),(798,136355885244595),(802,222656742391880),(803,3283912300070531317766),(804,1288077325875011610),(809,3099404326940615180298),(813,3514703),(818,3383639),(842,3449191),(852,1966191),(874,8191340772507981660298),(877,10551947485560401289245),(994,3449209),(996,119311441690777),(1006,16175128798),(1015,3547423),(1025,193521630543951),(1031,139104596877450),(1033,3514721),(1035,3449143),(1043,1040449725382910154),(1052,3449175),(1058,139103053766856),(1061,3416445),(1062,3514655),(1063,136905573982361),(1066,213310893555784),(1071,1818735),(1093,16107036775),(1099,8322482288),(1109,1693419988129865753),(1116,16979501149),(1118,968387732693991562),(1131,16174710956),(1134,8191322758109539254407),(1146,999919527894032538),(1165,1040449725517127830),(1179,999917878962176135),(1187,37481017459623294560436276),(1205,968389382498336903),(1223,16711876725),(1243,968358042658750598),(1244,118207768879242),(1253,136903762043084),(1265,999917328870719511),(1277,8191345281055679996051),(1313,16175055055),(1314,98416425255046),(1321,12617969311018801094687),(1365,549710667370013839713662861458),(1375,15503966415),(1387,14362542169),(1393,1253404),(1398,119311374590104),(1425,1841989291971141638),(1450,1884271),(1454,102262299353139),(1468,1687663),(1486,15973703887),(1532,16107815023),(1559,16913219677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2014703 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x6a400580270e49 0xf1449b80c701ce 0x1d8410181a106aa 0x1bc08d884d0106) (w 0x213c2a28037003e 0x1cec2d7874f07e2 0x18201bc04102fe 0x18602083c5126e)) (q (w 0x9c406b823d0b95 0x98c06f808f0092 0x80c0d484c90246 0x16bc3a7876115c6) (w 0x18b43f7817f0e76 0xdc3d181bf0bb6 0x9440bd4049803e 0xf7414b84e7098e))) (q (q (w 0x664103844307c2 0x1b2c35d854702f2 0xf22037c01f020e 0x26e400580ab0042) (w 0x18c02b8149101e 0x1e942da826704d2 0x1d3c0fc81fd00de 0x1e8c020817f0b5e)) (q (w 0x6143928049006e 0xf141aa81a08043 0x15c40789b90a8a 0x10400f826704d2) (w 0xb8405783c480af 0xbea031c0410c7a 0x165c2cc830902ee 0x1042d7805700c6)))) (q (q (q (w 0x110c034806e80af 0x1c9401080570f4a 0x16bc3a78049030a 0x2d54010c0370f46) (w 0x12401a8b788093 0x60c3b840218042 0x7c3cf804f0093 0xf3402087dd029e)) (q (w 0xcd4122404f8042 0x1dc41a8815100af 0x7c031c0411486 0x1a60278021079a) (w 0x222c0a883410489 0x13c3ca80690f3e 0x8601083cd003e 0x1c94058813d0049))) (q (q (w 0x3ac0bc842f185e 0x1292027c7a50082 0x5fc2d780b10312 0x9bc46b40698042) (w 0x140408d884d00d2 0x1e5424b802103d6 0x14c025885480d3 0x187431681f9072a)) (q (w 0x87405b807d0552 0xbb43b8819d0216 0x1d3c2da8a4309ee 0x1040bf873b0b5e) (w 0xf843ca84970042 0xdc3d1806307ba 0x1c402c404b80d2 0x2c43c58c2f0262))))) (q (q (q (q (w 0xf34034804b0ec2 0x5fc39d85af00c6 0x6d2025c4970042 0x290c3b8807d00ae) (w 0x12c2d2802d01ea 0x84020817f0e76 0x50c077896a8097 0x1dc2029c0f5000a)) (q (w 0xb407a80530056 0x912015c0410036 0x16bc3a7802b04c2 0x1e7c010817f0e76) (w 0x14e02587951116 0x125400e833300f5 0xf841ee88550c22 0xe7c3d2804f0402))) (q (q (w 0x3143cf84970f46 0x46434a81070d4a 0x1ea00ec7951116 0x5c41e680590906) (w 0x41c00e86a50b12 0x2c43c5802d0262 0x1e7c44580530ec2 0x16bc24b87950096)) (q (w 0xdc3d1817f0e76 0xb4c02e401d8042 0x12e083868104f6 0x92c03080e70299) (w 0x1e2c07a81c5004a 0x1dc4401842f0096 0x1d3c1e683e1006a 0x1040bf873b0b5e)))) (q (q (q (w 0x7401080370f46 0x14e08386810ec2 0x19c16f827d0f15 0xd401188270f92) (w 0x60c19687710a12 0x5fc39d805302a2 0x46c4268761003a 0x7ac187819480a7)) (q (w 0x4d425489e280af 0x9402f811d09ea 0x15c0278c2f01ea 0x3ac196842f03e2) (w 0x5fc39d85af02a2 0x7428280210082 0x184063845e809f 0x12c3c580f5038a))) (q (q (w 0xf341f080350ee2 0x2134029879f009e 0x1cec2d7874f0236 0x8401b87a302fe) (w 0x26da025c761003a 0x8c48d81050066 0x1aa407a84f716f2 0x15c11c87a48047)) (q (w 0x7d41e686f303e2 0x1e2c0bf873b006a 0x2de400e80210002 0x8402580230d52) (w 0x192000c761003a 0x1b4013884507de 0xa2407780e7148a 0x400d802d005e)))))) (q (q (q (q (q (w 0x74010817f0b5e 0x1cec2d2802a8003 0x43ee879f02fe 0x8e010801d0082) (w 0x2c11d814b04d5 0x8400080ef01ce 0x246c1e680488003 0x3d40118001038a)) (q (w 0x8402087dd0f3e 0x17409a4001803a 0x213432d843300a2 0xccc08d83e102d6) (w 0x1e7c3b88bf90306 0x43c5802d157e 0xdc3d1801d0fba 0x1cec2d7874f0082))) (q (q (w 0x5bc571400182fe 0x43bf80e10f16 0x5fc39d85af0e9e 0x86284804c803b) (w 0x5844258193052d 0x1b6c0928603109a 0x15dc0c285450e4a 0xf3c1ea83d30f46)) (q (w 0x743d28c2f079a 0x43bf80e10026 0x5fc39d85af0e9e 0x7601087950f16) (w 0x743b08b5504f5 0x43bf80e10042 0x5fc39d85af0e9e 0xaa43b8401d8f16)))) (q (q (q (w 0x43bf80e1003a 0x5fc39d85af0e9e 0x36200ec001008a 0x18dc40b815d03be) (w 0x192409a86030c0a 0x1cec000877f01c2 0x1d84101801f02fe 0x2b8a010c5af0e9e)) (q (w 0x5fc39d80210246 0x8b40d740218ec2 0x8ac114815a8047 0x95406c81b104b2) (w 0x205c30185fb01c2 0x912013c6490c0a 0x7e406d402b8676 0xac3228631004e))) (q (q (w 0x110c1e98161079e 0x614392829903da 0x43432486010d02 0x16bc3a7877f01c2) (w 0x4c3d2817f0e76 0x9a2019c0010042 0x5c06c403583f2 0x384300862308d2)) (q (w 0x9640398022802f 0x3841df80d90362 0xac40b86450047 0x1a0423481290c0a) (w 0xd400b86cb00f2 0xf4c0c287251646 0x16bc3a783cf07aa 0x1dfc0bf873b021a))))) (q (q (q (q (w 0x8400987a5003e 0x18cc019811d0002 0xd7c00c85d0802f 0x11a452983a5008e) (w 0x1a3434087ef0cca 0x1d3c00b80e102da 0x1dfc0bf873b0b5e 0x8ba00bc0330002)) (q (w 0x9ac3cf847703d6 0x3ac05680850ee2 0x1d3c2b383d505e2 0x1dfc0bf873b0b5e) (w 0x4c3d2801d003e 0xcc08e80010042 0x13dc5ce8770806f 0x1d3c0b680eb015a))) (q (q (w 0x7400f877f0b5e 0x1260bf873b0002 0x173c31780350045 0x212c23480790b86) (w 0x1a3434187ef0c5a 0x124043802b0252 0x6143928121023e 0x16bc3a78017006e)) (q (w 0x1dfc0bf873b021a 0x8400987a5003e 0x5e019811d0002 0x5c011c44315c5) (w 0x401080130f4a 0x1aa40f88056802f 0x1dfc07081350043 0x1cec2d7874f0002)))) (q (q (q (w 0x1e94217801702fe 0x178c15040338046 0x55427b86a916aa 0xcc08e81670336) (w 0xaa43b880050016 0x4dc0c8806d0522 0x16bc3a780e1002a 0x166c009817f0e76)) (q (w 0xf54048801d0b32 0x1e9400b82770f46 0x43bf842f0046 0x6c4fd806c806b) (w 0x741d3803306aa 0x181441c8123085e 0x1d8401a87250352 0x38401187a50026))) (q (q (w 0x16bc3a780010efe 0xce00a817f0e76 0xf341ea827f0f45 0x1dfc01187a50066) (w 0x1aa2011c0170002 0xac323403380e2 0x54c0238079023e 0x1d3c07080e9026a)) (q (w 0x8c0bf873b0b5e 0x21a01ac0010efe 0x584013802b0c66 0x7e40d38427023a) (w 0x61439280350036 0x38408680150066 0x5fc39d85af0e9e 0x5c2bb8023003a))))))) (q (q (q (q (q (q (w 0x43bf83d50f46 0x54213402b879a 0x19241d3811d06aa 0x1a3434087ef0cca) (w 0x1dfc070802b02da 0x1cec2d7874f0002 0xae011801d02fe 0x67400d81f901b1)) (q (w 0xa94089829b0336 0x198c1b28287002a 0x29c2e380030c9e 0xe940238019023a) (w 0x19942348649074e 0x1a3434087ef0c5a 0x43bf80e102da 0x5fc39d85af0e9e))) (q (q (w 0x8c00e80170802 0x23d408e80268007 0x21c0fc81a70c66 0x117401a82eb0036) (w 0x5401981850e4a 0x1cec08685af0e9e 0x9fc011801d02fe 0xf543d185770732)) (q (w 0xf3400b80010efe 0x742000c02b0006 0xb402240038072 0xf0414980e2802b) (w 0x22f2006c041001a 0x1041e283c906de 0x1fbc0dc4017800a 0x225c25781f50d1a)))) (q (q (q (w 0x1e2c001854d0d52 0x11fc23b80090e76 0x1dfc56b80d50b6a 0x1c342d7874f00fe) (w 0x194a004c5670002 0x1cec0c580fb025e 0x341e2818106aa 0x2b5c1f186f30672)) (q (w 0x10d40e083cd07be 0x438680fd046a 0x141c3cf85b3061a 0x1a043a78795033a) (w 0x13dc08c8695020e 0x662d780090a12 0xbf400ec1870e49 0x21343a780cf0392))) (q (q (w 0x1bca011c5af0236 0x8c39d818104f2 0x438680190f4a 0x13dc08385070f3e) (w 0x5a00cc0090a12 0x361e68ad7001a 0x7e41348b5d0161 0xc06c811d0efe)) (q (w 0x60439d80cf026a 0x69437984970e1a 0x1a5400c878b001a 0x674085862d0232) (w 0x1e7c3a780010f2a 0x13dc08386810a0e 0xe2d780090a12 0x3543bf814111b9))))) (q (q (q (q (w 0x72006c74f018e 0x10bc13b87a50532 0x1e7c0d2816d0de6 0x36431588130a0e) (w 0x7c0028143001a 0x16cc09c80a9002a 0x1e540ce80010e1a 0x16bc00485090e9e)) (q (w 0x26001801b03f2 0x241e680e515ad 0x4e400a80050286 0x4001801b003e) (w 0x51c12385788007 0xf3456b81411556 0x2a4045801b0b5e 0x1609c801f000e))) (q (q (w 0x23d412389cb0af1 0x50400f808b0296 0x4e405485af0036 0xb8c1d187a4800f) (w 0x39439d8725041e 0x7340a18147027a 0x1c342d7874f000e 0x7c00d80030ee2)) (q (w 0x1e00080050272 0x1cec39283a304ad 0x43868147027a 0x69c57685768013) (w 0x9aa006c6d505ce 0x2401e800d00b6 0x1dfc00980d50f4a 0x22c09c8005000e)))) (q (q (q (w 0x16bc3a7801b003e 0xc3b880010e1a 0x1bcc0fa879e800b 0x456b818d0306) (w 0x1e0018b790ee2 0x1bcc44b84430039 0x159c0c6818301d6 0x140018b790ee2)) (q (w 0x940e382dc8013 0x119421787a50062 0x2c19988030376 0x16d428284070f3e) (w 0x51c32d81070d02 0xb8c39d817d0e4a 0x241e6811b109a 0x16bc3a78b790b92))) (q (q (w 0x438680030ee2 0x2600280070082 0x66419a81810de5 0x24285850d112e) (w 0xb8c39d817d0e4a 0x1d3c2da811b109a 0x159c000870d0b5e 0x1040018b790ee2)) (q (w 0x225a004c005000e 0x4442e88183033e 0x14bc06c80d30196 0x2c40ce80550406) (w 0x16bc3a784970f2a 0x1dc42b380010e1a 0x1a040048761000e 0x2de4085862d020e)))))) (q (q (q (q (q (w 0x30a003c0050006 0xccc1e685790982 0x1c0ec879f09d2 0x1a0442682e30e76) (w 0x16bc3a781070236 0x2de43b880010e1a 0xa5a002c0050006 0xf341ef8897131e)) (q (w 0x1ac0758803057a 0x159c0be8725086e 0x1cec08386cb0d02 0x143c580150086) (w 0x1dc4000870d16f2 0x80c04640038006 0x33c007803b0262 0x1d3c129817d0e76))) (q (q (w 0xc3d183e50b5e 0x1639280010e1a 0xafc179858b0889 0x22ac0b9816d070e) (w 0x6c04087c50d02 0x7e406e86050c02 0x40404d81270146 0x1e06783e504a6)) (q (w 0xa2004c1870371 0x34407b816d0022 0x17cc40b8681022e 0xf9412986050c02) (w 0x1e8c003812d0012 0x33c00287250006 0x1c342d7874f0e76 0x27409940078002)))) (q (q (q (w 0x11c03c85f5109a 0xfc05d848d0c56 0x1c3b081f303f2 0x1d3c129873b019e) (w 0xc3d183e50b5e 0x1e2c39280010e1a 0x16392817d000a 0x1e92003c04110bd)) (q (w 0xf94003817901da 0x1dfc00280030f46 0x1c342d7874f01aa 0x51c11940078002) (w 0x99407a8497041a 0x1c00f8015005e 0x354067877f0e76 0x1c342d7874f018e))) (q (q (w 0xbcc4a340078002 0x5cc05f80bd058a 0x3dc0b6829907a2 0x204c35d8115022e) (w 0x2ec31586230bea 0x94c00d801f03f2 0x22e43d2400987ca 0x68a005c0050886)) (q (w 0x110c3d2800b0042 0x1c00483e5085e 0x1c3400187a3000a 0x2e2d7874f0002) (w 0x12f43bf8293043d 0x5cc0cb84c10446 0x18b433287c501a2 0x2de434686810d0a))))) (q (q (q (w 0x3ac0b684f716aa 0x241f282530016 0xc3d18005000e 0x16bc3a780010e1a) (w 0x3440f3877e8017 0x1a34340862d00ee 0x5b40508b5516f2 0x241f2825301d6)) (q (w 0xc3d18005000e 0x16bc3a780010e1a 0xbda006c00b029e 0x18dc08a815702b2) (w 0xed431586250bea 0x1d40d586a8801f 0x1d84009821301da 0x110c3c587a5001e))) (q (w 0x2c006842f086e 0xf9400280070012 0x1c3400187a304a6 0x2d7874f0002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  intro h53 h59 h87 h92 h94 h95 h96 h112 h117 h123 h125 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u23 := (R (R (R Z4029 u53 53) u87 87) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s2014703 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1247,Z2276,Z3460⟩,⟨Z333,(R u63 Z1572 63),(R Z2430 u112 112),Z3758⟩,⟨Z559,(R u98 Z1937 98),(R u63 (R u23 Z2824 23) 63),Z3923⟩,⟨(R u96 (R u80 Z811 80) 96),(R u34 Z2122 34),(R u63 Z3128 63),Z4120⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2320,Z3560⟩,⟨(R u1 Z417 1),Z1779,(R Z2616 u59 59),Z3816⟩,⟨Z620,Z2005,(R u88 Z2898 88),Z3951⟩,⟨Z952,Z2174,(R u63 Z3234 63),(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1366 u59 59),(R u48 Z2344 48),Z3632⟩,⟨(R Z484 u2 2),(R u34 Z1812 34),Z2647,Z3861⟩,⟨Z657,(R u48 Z2031 48),(R (R Z2961 u123 123) u125 125),Z3979⟩,⟨(R u82 Z1012 82),(R Z2217 u123 123),(R u63 (R u48 Z3272 48) 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z281,Z1471,(R u63 (R u48 Z2385 48) 63),Z3697⟩,⟨Z531,Z1882,(R Z2699 u114 114),Z3895⟩,⟨Z704,Z2083,(R Z3015 u114 114),(R (R Z4060 u53 53) u117 117)⟩,⟨(R (R u23 Z1151 23) u24 24),(R u48 Z2240 48),Z3359,(R (R u23 Z1151 23) u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1260 u17 17),Z2285,Z3465⟩,⟨(R Z349 u87 87),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u48 (R Z2458 u16 16) 48),Z3762⟩,⟨Z563,(R u98 Z1948 98),(R u127 Z2849 127),Z3930⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z2135 34),Z3177,Z4127⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),(R Z2326 u125 125),Z3577⟩,⟨(R u1 Z426 1),Z1790,Z2623,Z3829⟩,⟨Z630,Z2009,Z2912,Z3958⟩,⟨(R (R Z965 u81 81) u87 87),(R Z2195 u59 59),(R u63 Z3240 63),Z4163⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2362,Z3639⟩,⟨Z513,(R u98 Z1827 98),Z2665,Z3868⟩,⟨Z663,Z2043,Z2968,Z4039⟩,⟨Z1057,(R Z2221 u123 123),Z3321,Z1057⟩⟩,⟨⟨Z302,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 Z2394 63),Z3719⟩,⟨Z543,(R (R Z1903 u97 97) u117 117),(R (R Z2776 u50 50) u53 53),Z3902⟩,⟨(R Z747 u16 16),Z2093,(R Z3092 u59 59),Z4064⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2252,Z3412,(R u96 (R u88 Z1222 88) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1268,Z2297,Z3495⟩,⟨(R (R Z377 u16 16) u24 24),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3773⟩,⟨Z575,Z1977,Z2862,Z3937⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3201,Z4131⟩⟩,⟨⟨Z141,(R u82 Z1322 82),(R u48 Z2330 48),Z3586⟩,⟨(R u65 Z446 65),(R Z1795 u97 97),Z2632,Z3833⟩,⟨Z634,(R u48 Z2016 48),(R Z2934 u59 59),Z3965⟩,⟨(R u18 Z972 18),Z2200,(R u63 (R Z3247 u59 59) 63),Z4167⟩⟩,⟨⟨(R u65 Z231 65),Z1403,Z2374,Z3651⟩,⟨Z519,(R u98 Z1838 98),Z2680,Z3878⟩,⟨Z669,(R Z2062 u112 112),Z2994,Z4046⟩,⟨(R u18 Z1083 18),Z2227,Z3327,(R u18 Z1083 18)⟩⟩,⟨⟨(R u23 Z310 23),Z1508,(R u63 Z2401 63),Z3726⟩,⟨Z548,(R u34 Z1911 34),Z2799,Z3912⟩,⟨(R u80 Z752 80),Z2106,Z3111,(R (R Z4109 u53 53) u117 117)⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2259,Z3432,(R u96 (R u88 Z1226 88) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1280,Z2303,Z3540⟩,⟨(R u88 (R u80 Z399 80) 88),(R Z1768 u33 33),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3792⟩,⟨(R u80 Z598 80),Z1984,(R Z2883 u24 24),Z3944⟩,⟨(R u23 Z922 23),(R u98 Z2160 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4155⟩⟩,⟨⟨(R Z165 u2 2),Z1341,Z2339,Z3595⟩,⟨(R u65 Z452 65),(R u34 Z1802 34),(R Z2642 u123 123),Z3854⟩,⟨Z652,(R u48 Z2025 48),Z2948,Z3975⟩,⟨(R u82 Z999 82),Z2207,(R u63 Z3266 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1420 u32 32),(R Z2378 u112 112),Z3684⟩,⟨Z525,Z1854,Z2691,Z3883⟩,⟨Z690,Z2074,Z3003,Z4053⟩,⟨(R u82 Z1109 82),Z2231,Z3337,(R u82 Z1109 82)⟩⟩,⟨⟨(R u23 Z317 23),(R u63 Z1566 63),(R u127 Z2424 127),Z3739⟩,⟨Z555,(R u34 Z1922 34),(R u63 Z2811 63),Z3916⟩,⟨Z761,(R Z2115 u97 97),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4113⟩,⟨Z1235,(R Z2271 u112 112),Z3445,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1248,Z2282,Z3462⟩,⟨Z341,(R u63 (R u23 Z1573 23) 63),(R u48 Z2446 48),Z3759⟩,⟨Z560,(R u98 Z1938 98),(R u63 (R u23 Z2826 23) 63),Z3924⟩,⟨(R u80 Z814 80),(R u34 Z2126 34),(R u63 Z3136 63),Z4121⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1290 18),(R Z2323 u125 125),Z3572⟩,⟨(R u1 Z421 1),Z1780,(R Z2619 u59 59),Z3823⟩,⟨Z621,Z2006,(R u88 Z2901 88),Z3955⟩,⟨Z953,Z2179,(R u63 Z3236 63),(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z199 1),(R Z1367 u59 59),(R u48 Z2345 48),Z3633⟩,⟨(R Z509 u66 66),(R u34 Z1814 34),Z2652,Z3863⟩,⟨Z658,Z2034,(R (R Z2964 u123 123) u125 125),Z3980⟩,⟨Z1023,Z2218,Z3317,Z1023⟩⟩,⟨⟨Z287,Z1473,(R u63 (R u48 Z2388 48) 63),Z3703⟩,⟨Z532,Z1887,Z2753,Z3896⟩,⟨(R Z722 u94 94),(R Z2088 u33 33),(R Z3016 u114 114),Z4061⟩,⟨(R (R u23 Z1153 23) u24 24),(R u48 Z2241 48),Z3375,(R (R u23 Z1153 23) u24 24)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1262,Z2286,Z3467⟩,⟨(R Z350 u87 87),(R u98 Z1735 98),(R u48 (R Z2459 u16 16) 48),Z3763⟩,⟨Z564,(R u98 Z1949 98),(R (R Z2855 u87 87) u117 117),Z3934⟩,⟨(R (R u80 Z825 80) u112 112),(R u34 Z2137 34),Z3196,(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1302 18),(R Z2327 u125 125),Z3578⟩,⟨(R u65 Z437 65),Z1791,Z2626,Z3830⟩,⟨Z631,Z2010,Z2919,Z3959⟩,⟨(R (R Z966 u81 81) u87 87),(R Z2196 u59 59),(R u63 Z3244 63),Z4164⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2363,Z3641⟩,⟨Z515,(R u98 Z1828 98),(R Z2670 u50 50),Z3873⟩,⟨Z664,Z2044,(R Z2989 u50 50),Z4040⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R Z2222 u123 123),Z3323,(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z305,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 Z2396 63),Z3721⟩,⟨Z545,Z1905,(R (R Z2778 u50 50) u53 53),Z3906⟩,⟨(R Z748 u16 16),Z2096,(R Z3093 u59 59),Z4103⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2253,Z3417,(R u96 (R u88 Z1223 88) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1273,Z2299,Z3496⟩,⟨(R (R Z378 u16 16) u24 24),Z1746,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3774⟩,⟨(R Z587 u16 16),Z1979,Z2865,Z3938⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z3220,Z4132⟩⟩,⟨⟨Z146,(R u82 Z1323 82),(R u48 Z2331 48),Z3587⟩,⟨(R u65 Z447 65),(R Z1796 u97 97),Z2633,Z3835⟩,⟨Z643,(R u48 Z2019 48),(R Z2935 u59 59),Z3969⟩,⟨(R u18 Z973 18),Z2201,(R u127 Z3260 127),(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1404,Z2375,Z3661⟩,⟨Z520,(R u98 Z1839 98),Z2681,Z3880⟩,⟨Z670,(R Z2063 u112 112),Z2995,Z4047⟩,⟨(R u18 Z1094 18),(R u48 Z2228 48),Z3328,(R u18 Z1094 18)⟩⟩,⟨⟨(R u23 Z314 23),Z1510,(R u63 Z2402 63),Z3733⟩,⟨Z550,(R u34 Z1916 34),(R (R Z2802 u114 114) u117 117),(R (R Z3913 u53 53) u117 117)⟩,⟨(R u80 Z754 80),Z2109,(R (R Z3118 u123 123) u128 128),Z4110⟩,⟨(R u88 Z1227 88),Z2265,Z3434,(R u88 Z1227 88)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1282 u81 81),Z2306,Z3542⟩,⟨(R u1 Z408 1),(R Z1769 u33 33),Z2594,Z3794⟩,⟨(R Z615 u92 92),Z1996,(R Z2884 u24 24),Z3945⟩,⟨(R u23 Z934 23),(R u98 Z2161 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4156⟩⟩,⟨⟨(R Z190 u66 66),Z1342,(R u48 Z2341 48),Z3596⟩,⟨Z459,(R u34 Z1803 34),(R Z2644 u123 123),Z3858⟩,⟨Z653,(R u48 Z2026 48),Z2958,(R (R Z3976 u53 53) u117 117)⟩,⟨(R u82 Z1000 82),Z2209,(R u63 (R u48 Z3267 48) 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1447,(R Z2379 u112 112),Z3686⟩,⟨Z528,Z1867,Z2693,Z3884⟩,⟨(R Z694 u16 16),Z2076,Z3004,Z4054⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2233,Z3339,(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨Z318,(R u63 (R u23 Z1568 23) 63),(R u127 Z2425 127),Z3741⟩,⟨Z556,(R u34 Z1924 34),(R u63 Z2814 63),Z3917⟩,⟨(R Z776 u95 95),(R Z2116 u97 97),(R (R Z3123 u92 92) u128 128),Z4114⟩,⟨Z1236,(R Z2272 u112 112),Z3452,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1251,Z2283,Z3463⟩,⟨Z344,(R u34 Z1719 34),(R u48 Z2456 48),Z3760⟩,⟨Z561,(R u98 Z1942 98),(R u127 Z2837 127),Z3928⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z2131 34),(R u63 Z3137 63),Z4122⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1296 18),Z2324,Z3574⟩,⟨(R u1 Z423 1),Z1781,(R Z2620 u59 59),Z3826⟩,⟨Z622,Z2007,(R u88 Z2904 88),(R (R Z3956 u53 53) u117 117)⟩,⟨Z963,(R Z2191 u59 59),(R u63 Z3238 63),(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z200 1),Z1381,Z2354,Z3635⟩,⟨(R Z510 u66 66),(R u34 Z1815 34),Z2655,Z3864⟩,⟨Z659,Z2040,Z2965,Z4034⟩,⟨(R u23 Z1025 23),(R Z2219 u123 123),Z3318,(R u23 Z1025 23)⟩⟩,⟨⟨(R Z296 u66 66),Z1490,(R u63 (R u48 Z2390 48) 63),Z3716⟩,⟨Z541,Z1893,Z2767,Z3897⟩,⟨Z724,(R Z2089 u33 33),(R Z3017 u114 114),Z4062⟩,⟨(R (R u23 Z1154 23) u24 24),(R u48 Z2242 48),Z3395,(R (R u23 Z1154 23) u24 24)⟩⟩⟩,⟨⟨⟨Z88,Z1265,Z2295,Z3488⟩,⟨(R Z351 u87 87),(R u98 Z1736 98),(R u48 (R Z2460 u16 16) 48),Z3764⟩,⟨Z565,Z1958,Z2859,(R (R Z3935 u53 53) u117 117)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2145 98),Z3198,Z4129⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1303 18),(R Z2328 u125 125),Z3579⟩,⟨(R u65 Z440 65),Z1792,Z2627,Z3831⟩,⟨Z632,Z2011,Z2922,Z3960⟩,⟨(R (R Z969 u81 81) u87 87),Z2197,(R u63 Z3245 63),Z4165⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1393 u95 95) u123 123),Z2364,Z3642⟩,⟨Z517,(R u98 Z1836 98),Z2678,Z3874⟩,⟨Z665,Z2047,(R Z2990 u50 50),Z4044⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2223,Z3324,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z1499 u95 95) u125 125),(R u63 Z2398 63),Z3722⟩,⟨Z546,(R u34 Z1906 34),Z2793,Z3907⟩,⟨(R Z749 u16 16),Z2102,(R Z3094 u59 59),Z4104⟩,⟨(R u88 Z1224 88),Z2257,Z3418,(R u88 Z1224 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1274,Z2300,Z3536⟩,⟨(R u88 (R u80 Z387 80) 88),Z1751,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3787⟩,⟨(R Z588 u16 16),Z1982,Z2880,Z3939⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128),(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨Z158,(R u82 Z1334 82),(R u48 Z2332 48),Z3589⟩,⟨(R u65 Z449 65),(R u34 Z1800 34),Z2639,Z3837⟩,⟨Z650,(R u48 Z2020 48),Z2946,Z3970⟩,⟨(R u18 Z985 18),Z2203,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1410,(R Z2376 u112 112),Z3670⟩,⟨Z522,Z1850,Z2682,Z3881⟩,⟨Z671,Z2064,Z2997,Z4048⟩,⟨(R u18 Z1095 18),(R u48 Z2229 48),Z3333,(R u18 Z1095 18)⟩⟩,⟨⟨Z315,Z1519,(R u127 Z2420 127),Z3735⟩,⟨Z551,(R u34 Z1917 34),(R (R Z2804 u114 114) u117 117),Z3914⟩,⟨(R u80 Z755 80),(R Z2112 u97 97),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4111⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2269,Z3437,(R u96 (R u88 Z1228 88) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1285 u81 81),Z2309,Z3543⟩,⟨(R u1 Z411 1),Z1777,Z2604,Z3799⟩,⟨Z618,Z1997,(R u88 Z2889 88),Z3949⟩,⟨(R u23 Z935 23),(R u98 Z2163 98),(R (R Z3229 u94 94) u128 128),Z4157⟩⟩,⟨⟨(R Z193 u66 66),(R Z1363 u59 59),(R u48 Z2342 48),Z3613⟩,⟨Z471,(R u34 Z1810 34),(R Z2645 u123 123),Z3859⟩,⟨Z654,(R u48 Z2028 48),(R (R Z2959 u123 123) u125 125),Z3977⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2211,(R u63 Z3269 63),(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨Z244,Z1464,(R Z2381 u112 112),Z3688⟩,⟨Z529,(R (R Z1875 u33 33) u53 53),(R Z2696 u114 114),Z3885⟩,⟨(R Z695 u16 16),Z2077,Z3010,Z4055⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u48 Z2235 48),Z3341,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨(R u23 Z320 23),(R u63 Z1569 63),(R u127 Z2427 127),Z3745⟩,⟨Z557,(R u98 Z1932 98),(R u63 (R u23 Z2815 23) 63),Z3918⟩,⟨(R u96 (R u80 Z806 80) 96),Z2117,(R u63 Z3125 63),Z4118⟩,⟨Z1239,(R Z2274 u112 112),Z3456,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1256 u17 17),Z2284,Z3464⟩,⟨(R Z347 u87 87),(R u34 Z1720 34),(R u48 (R Z2457 u16 16) 48),Z3761⟩,⟨Z562,(R u98 Z1943 98),(R u127 Z2840 127),Z3929⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z2134 34),(R u63 Z3140 63),Z4123⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),(R Z2325 u125 125),Z3575⟩,⟨(R u1 Z424 1),Z1789,Z2621,Z3828⟩,⟨Z628,Z2008,(R Z2906 u128 128),Z3957⟩,⟨(R (R Z964 u81 81) u87 87),(R Z2193 u59 59),(R u63 Z3239 63),Z4162⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2361,Z3637⟩,⟨Z512,(R u98 Z1826 98),Z2664,Z3866⟩,⟨Z660,Z2041,Z2966,Z4038⟩,⟨(R u23 Z1037 23),(R Z2220 u123 123),Z3319,(R u23 Z1037 23)⟩⟩,⟨⟨Z300,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 (R u48 Z2392 48) 63),Z3718⟩,⟨Z542,(R (R Z1901 u97 97) u117 117),Z2768,Z3901⟩,⟨Z735,Z2091,Z3071,Z4063⟩,⟨(R u23 Z1155 23),Z2247,Z3399,(R u23 Z1155 23)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1267,Z2296,Z3491⟩,⟨Z353,(R u98 Z1739 98),(R u48 (R Z2461 u16 16) 48),Z3765⟩,⟨Z574,Z1962,Z2860,Z3936⟩,⟨(R u82 Z906 82),(R u98 Z2148 98),Z3200,Z4130⟩⟩,⟨⟨Z139,(R u18 Z1306 18),Z2329,Z3581⟩,⟨(R u65 Z443 65),(R Z1794 u97 97),Z2630,Z3832⟩,⟨Z633,(R u48 Z2013 48),(R Z2933 u59 59),Z3964⟩,⟨Z970,Z2198,(R u63 Z3246 63),Z4166⟩⟩,⟨⟨(R u65 Z227 65),Z1397,Z2365,Z3644⟩,⟨Z518,(R u98 Z1837 98),Z2679,Z3875⟩,⟨Z666,(R Z2061 u112 112),Z2992,(R (R Z4045 u53 53) u117 117)⟩,⟨Z1076,(R u48 Z2224 48),Z3325,Z1076⟩⟩,⟨⟨Z309,Z1506,(R u63 Z2399 63),Z3724⟩,⟨Z547,(R u34 Z1910 34),Z2794,Z3908⟩,⟨(R u80 Z751 80),Z2103,(R Z3096 u59 59),Z4108⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2258,Z3420,(R u96 (R u88 Z1225 88) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1277,Z2302,Z3539⟩,⟨(R u88 (R u80 Z393 80) 88),Z1763,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3789⟩,⟨(R Z590 u16 16),Z1983,(R Z2881 u24 24),Z3940⟩,⟨Z917,(R u98 Z2158 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4154⟩⟩,⟨⟨Z159,(R (R Z1337 u92 92) u94 94),(R u48 Z2333 48),Z3591⟩,⟨(R u65 Z450 65),(R u34 Z1801 34),(R Z2641 u123 123),Z3848⟩,⟨Z651,Z2021,Z2947,Z3971⟩,⟨(R u88 (R u82 Z997 82) 88),Z2205,(R u63 Z3265 63),(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R u65 Z237 65),Z1414,(R Z2377 u112 112),Z3680⟩,⟨Z524,Z1852,Z2690,Z3882⟩,⟨Z678,Z2065,Z2998,Z4049⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u48 Z2230 48),Z3335,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨(R u23 Z316 23),Z1520,(R u127 Z2422 127),Z3737⟩,⟨Z554,(R u34 Z1918 34),Z2806,Z3915⟩,⟨(R u80 Z757 80),(R Z2114 u97 97),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4112⟩,⟨(R u88 (R Z1231 u87 87) 88),(R Z2270 u112 112),Z3439,(R u88 (R Z1231 u87 87) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1286 u81 81),Z2311,Z3553⟩,⟨(R u1 Z414 1),Z1778,(R Z2615 u59 59),Z3813⟩,⟨Z619,Z2003,(R u88 Z2892 88),Z3950⟩,⟨Z951,Z2170,(R u63 Z3232 63),(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨Z194,(R Z1364 u59 59),(R u48 Z2343 48),Z3620⟩,⟨Z472,(R u34 Z1811 34),(R Z2646 u123 123),Z3860⟩,⟨Z656,(R u48 Z2029 48),(R (R Z2960 u123 123) u125 125),Z3978⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2214,(R u63 (R u48 Z3270 48) 63),(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R Z270 u2 2),Z1470,Z2382,Z3691⟩,⟨Z530,Z1880,(R Z2697 u114 114),Z3886⟩,⟨(R u80 Z701 80),Z2080,(R Z3013 u114 114),Z4059⟩,⟨(R u23 Z1142 23),(R u48 Z2236 48),Z3351,(R u23 Z1142 23)⟩⟩,⟨⟨Z330,(R u63 (R u23 Z1571 23) 63),(R u127 Z2428 127),Z3756⟩,⟨Z558,(R u98 Z1936 98),(R u63 Z2823 63),Z3919⟩,⟨(R u96 (R u80 Z809 80) 96),(R u34 Z2119 34),(R u63 Z3127 63),(R (R Z4119 u53 53) u117 117)⟩,⟨Z1242,(R Z2275 u112 112),Z3458,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
