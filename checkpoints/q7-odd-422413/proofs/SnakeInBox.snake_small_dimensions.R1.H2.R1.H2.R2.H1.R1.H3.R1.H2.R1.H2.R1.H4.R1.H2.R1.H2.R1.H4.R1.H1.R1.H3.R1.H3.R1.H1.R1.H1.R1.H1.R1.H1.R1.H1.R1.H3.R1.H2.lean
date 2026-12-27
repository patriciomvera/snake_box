import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1491695 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 5436465169) (lf 102264782405656) (lf 9518817198302440800262)) (node (lf 14429905047) (lf 68725987057755) (lf 136354475212896) (lf 14429905047)) (node (lf 12684992683) (lf 8389500973) (lf 12684992683) (lf 12684992683)) (node (lf 1548475) (lf 3178821) (lf 1548475) (lf 1548475))) (node (node (lf 13355901063) (lf 1089990970819895442) (lf 16241680498) (lf 13355901063)) (node (lf 12550627467) (lf 1843297) (lf 12550627467) (lf 12550627467)) (node (lf 11879686289) (lf 202317387923504) (lf 11879686289) (lf 11879686289)) (node (lf 1679561) (lf 3408225) (lf 1679561) (lf 1679561))) (node (node (lf 13892722831) (lf 118761685926038) (lf 138550143057966) (lf 13892722831)) (node (lf 811043) (lf 1876195) (lf 811043) (lf 811043)) (node (lf 16443220149) (lf 68727597867061) (lf 16443220149) (lf 16443220149)) (node (lf 14564335817) (lf 3375473) (lf 14564335817) (lf 14564335817))) (node (node (lf 12013756563) (lf 136904298930377) (lf 126456320278586) (lf 12013756563)) (node (lf 8486322021408760414342) (lf 8121032777) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1116992775226982552) (lf 1711436585663037500) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 14832771277) (lf 3219847) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1204363) (lf 123709085556881) (lf 128653061865496) (lf 1204363)) (node (lf 14563877013) (lf 139103322218715) (lf 16644874360) (lf 14563877013)) (node (lf 15906250925) (lf 130307900154029) (lf 15906250925) (lf 15906250925)) (node (lf 16980091061) (lf 3440975) (lf 16980091061) (lf 16980091061))) (node (node (lf 10403045515) (lf 16443416787) (lf 102266258800686) (lf 10403045515)) (node (lf 103364428988556) (lf 1585320401054597152) (lf 103364428988556) (lf 103364428988556)) (node (lf 133602945179827) (lf 1666395641519685682) (lf 133602945179827) (lf 133602945179827)) (node (lf 1876181) (lf 3514795) (lf 1876181) (lf 1876181))) (node (node (lf 13892706439) (lf 66526963769431) (lf 119858981978166) (lf 13892706439)) (node (lf 1859747) (lf 1892455) (lf 1859747) (lf 1859747)) (node (lf 12282290327) (lf 139104664576213) (lf 12282290327) (lf 12282290327)) (node (lf 50033081294923) (lf 3482023) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 954862087250813074) (lf 1794139) (lf 138550948364346) (lf 954862087250813074)) (node (lf 1908905) (lf 1925227) (lf 1908905) (lf 1908905)) (node (lf 103916399648939) (lf 139104664395965) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832738445) (lf 3506557) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 1105927) (lf 63228026216531) (lf 12215148598) (lf 1105927)) (node (lf 1532059) (lf 139103053766861) (lf 1532059) (lf 1532059)) (node (lf 97318524477583) (lf 1925327) (lf 97318524477583) (lf 97318524477583)) (node (lf 16980091053) (lf 3424599) (lf 16980091053) (lf 16980091053))) (node (node (lf 13624369291) (lf 14564368533) (lf 119858445107246) (lf 13624369291)) (node (lf 120958896734348) (lf 1859683) (lf 120958896734348) (lf 120958896734348)) (node (lf 8929043885775664726162) (lf 133605898215603) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 113812943986823) (lf 3359079) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 26940249612303) (lf 123709622509781) (lf 133053121708086) (lf 26940249612303)) (node (lf 1482921) (lf 1612345848116068390) (lf 1482921) (lf 1482921)) (node (lf 1499289) (lf 9298276040562678857908) (lf 1499289) (lf 1499289)) (node (lf 129206375243915) (lf 3424627) (lf 129206375243915) (lf 129206375243915))) (node (node (lf 10268893331) (lf 1558295504352788506) (lf 15369683030) (lf 10268893331)) (node (lf 129205167022219) (lf 15906726115) (lf 129205167022219) (lf 129205167022219)) (node (lf 103366643826858) (lf 139104060407996) (lf 103366643826858) (lf 103366643826858)) (node (lf 1504246261309063182) (lf 100065222246416) (lf 1504246261309063182) (lf 1504246261309063182)))) (node (node (node (lf 10134610055) (lf 133605361377491) (lf 14631067738) (lf 10134610055)) (node (lf 12550627467) (lf 15101305045) (lf 12550627467) (lf 12550627467)) (node (lf 3288719377) (lf 1695919) (lf 3288719377) (lf 3288719377)) (node (lf 1548465) (lf 3440987) (lf 1548465) (lf 1548465))) (node (node (lf 43433863553039) (lf 1540279456911474758) (lf 126455514972206) (lf 43433863553039)) (node (lf 1261710) (lf 1053968771944571042) (lf 1261710) (lf 1261710)) (node (lf 16443154611) (lf 133605831098546) (lf 16443154611) (lf 16443154611)) (node (lf 99135754527527676485877768) (lf 3359083) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 10134659219) (lf 123709622509721) (lf 117660227125306) (lf 10134659219)) (node (lf 100617059360903) (lf 1044962122311188646) (lf 100617059360903) (lf 100617059360903)) (node (lf 1384601) (lf 16712114393) (lf 1384601) (lf 1384601)) (node (lf 1053962173263995018) (lf 3449251) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 12282159251) (lf 120960977617050) (lf 138552827412566) (lf 12282159251)) (node (lf 1417261) (lf 1062978719843958954) (lf 1417261) (lf 1417261)) (node (lf 1548349) (lf 3482023) (lf 1548349) (lf 1548349)) (node (lf 936862535504150670) (lf 136349106503696) (lf 936862535504150670) (lf 936862535504150670))))) (node (node (node (node (lf 1138823) (lf 6510223377) (lf 117657945423896) (lf 1138823)) (node (lf 118209782145159) (lf 68725718605901) (lf 15436914790) (lf 118209782145159)) (node (lf 15906218155) (lf 110016824868412175078228012) (lf 15906218155) (lf 15906218155)) (node (lf 16980091067) (lf 3342661) (lf 16980091067) (lf 16980091067))) (node (node (lf 7305658333200028598407) (lf 1744981) (lf 16644333688) (lf 7305658333200028598407)) (node (lf 14698373275) (lf 1585320401323098192) (lf 14698373275) (lf 14698373275)) (node (lf 11879653521) (lf 202317119488048) (lf 11879653521) (lf 11879653521)) (node (lf 1745097) (lf 3440993) (lf 1745097) (lf 1745097))) (node (node (lf 11745222795) (lf 118761685827734) (lf 102266795671606) (lf 11745222795)) (node (lf 1368227) (lf 1908965) (lf 1368227) (lf 1368227)) (node (lf 1499191) (lf 139104933028083) (lf 1499191) (lf 1499191)) (node (lf 14027399305) (lf 3408241) (lf 14027399305) (lf 14027399305))) (node (node (lf 14161240211) (lf 136904298930329) (lf 128655343566906) (lf 14161240211)) (node (lf 11879653543) (lf 8121032745) (lf 11879653543) (lf 11879653543)) (node (lf 1531963) (lf 1711436585662906428) (lf 1531963) (lf 1531963)) (node (lf 15906513101) (lf 3375485) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1335435) (lf 941365585509941392) (lf 136349643374616) (lf 1335435)) (node (lf 1269787) (lf 15101305051) (lf 16913309820) (lf 1269787)) (node (lf 1433647) (lf 1067481769849749676) (lf 1433647) (lf 1433647)) (node (lf 1548461) (lf 3490127) (lf 1548461) (lf 1548461))) (node (node (lf 11476787339) (lf 14295916693) (lf 11677491246) (lf 11476787339)) (node (lf 120956615032972) (lf 15101296856) (lf 120956615032972) (lf 120956615032972)) (node (lf 133603213631667) (lf 134706483716307) (lf 133603213631667) (lf 133603213631667)) (node (lf 125358554317000) (lf 3162467) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 13892968591) (lf 53332287348761) (lf 15369420854) (lf 13892968591)) (node (lf 10773348927599370633250) (lf 57731273482311) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 100617260679318) (lf 139104664576181) (lf 100617260679318) (lf 100617260679318)) (node (lf 58829979639883) (lf 3506545) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1237015) (lf 1558296054712647754) (lf 15369617486) (lf 1237015)) (node (lf 96218878664843) (lf 59930565173323) (lf 96218878664843) (lf 96218878664843)) (node (lf 103916399648923) (lf 139104597410012) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906480269) (lf 3383707) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 1543626759) (lf 50033618214931) (lf 12483584058) (lf 1543626759)) (node (lf 1794203) (lf 14832853197) (lf 1794203) (lf 1794203)) (node (lf 11745419407) (lf 1925295) (lf 11745419407) (lf 11745419407)) (node (lf 483383) (lf 3473751) (lf 483383) (lf 483383))) (node (node (lf 13758472331) (lf 16443482325) (lf 123156980039726) (lf 13758472331)) (node (lf 10403111055) (lf 63229100089443) (lf 10403111055) (lf 10403111055)) (node (lf 8929061900174174208146) (lf 134156727894226) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 127008023109831) (lf 3424615) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 97316511015053) (lf 136903762043093) (lf 136351656640566) (lf 97316511015053)) (node (lf 1482925) (lf 1612345298024710182) (lf 1482925) (lf 1482925)) (node (lf 2039991) (lf 1693419988130267224) (lf 2039991) (lf 2039991)) (node (lf 129207314800843) (lf 3375481) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 10268893319) (lf 121510733439131) (lf 126458199326806) (lf 10268893319)) (node (lf 6862972516324592599178) (lf 15906726091) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103366643826842) (lf 3162371) (lf 103366643826842) (lf 103366643826842)) (node (lf 1504246261309030414) (lf 102264245534736) (lf 1504246261309030414) (lf 1504246261309030414)))) (node (node (node (lf 11208351879) (lf 133605092909203) (lf 15033720928) (lf 11208351879)) (node (lf 14698111115) (lf 139103322218701) (lf 14698111115) (lf 14698111115)) (node (lf 11879702701) (lf 128658297176238) (lf 11879702701) (lf 11879702701)) (node (lf 1540272) (lf 3473755) (lf 1540272) (lf 1540272))) (node (node (lf 9731956875) (lf 1540279456911376406) (lf 128654538260526) (lf 9731956875)) (node (lf 1228942) (lf 1089997568963535010) (lf 1228942) (lf 1228942)) (node (lf 1548469) (lf 2007157) (lf 1548469) (lf 1548469)) (node (lf 14027399367) (lf 3391851) (lf 14027399367) (lf 14027399367))) (node (node (lf 10403111059) (lf 136903762043081) (lf 119859250413626) (lf 10403111059)) (node (lf 127005875298439) (lf 1908841) (lf 127005875298439) (lf 127005875298439)) (node (lf 2039977) (lf 136905574121688) (lf 2039977) (lf 2039977)) (node (lf 1679437) (lf 3473785) (lf 1679437) (lf 1679437))) (node (node (lf 14429642899) (lf 120960977551514) (lf 15369715802) (lf 14429642899)) (node (lf 4094042157) (lf 1941613) (lf 4094042157) (lf 4094042157)) (node (lf 68723570860085) (lf 3211543) (lf 68723570860085) (lf 68723570860085)) (node (lf 1712209) (lf 10939990040) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1204359) (lf 123709085573325) (lf 123155503644696) (lf 1204359)) (node (lf 7896026202252887867526) (lf 123709890978005) (lf 15705350250) (lf 7896026202252887867526)) (node (lf 12685025453) (lf 139104127639757) (lf 12685025453) (lf 12685025453)) (node (lf 139100906021037) (lf 3375433) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 40133852274697) (lf 14564368595) (lf 16912769148) (lf 40133852274697)) (node (lf 120409073868939) (lf 1585320401323098144) (lf 120409073868939) (lf 120409073868939)) (node (lf 797232803100295312) (lf 1990771) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1876169) (lf 3473761) (lf 1876169) (lf 1876169))) (node (node (lf 13892706443) (lf 118211594469526) (lf 113261912113206) (lf 13892706443)) (node (lf 1400995) (lf 1941733) (lf 1400995) (lf 1400995)) (node (lf 3691307031) (lf 136905641320661) (lf 3691307031) (lf 3691307031)) (node (lf 15638143177) (lf 3441009) (lf 15638143177) (lf 15638143177))) (node (node (lf 14161436819) (lf 9150562459341049888920) (lf 133053390143546) (lf 14161436819)) (node (lf 1384615) (lf 1049465172316979368) (lf 1384615) (lf 1384615)) (node (lf 4094124075) (lf 1711436585126035516) (lf 4094124075) (lf 4094124075)) (node (lf 14027432077) (lf 3391869) (lf 14027432077) (lf 14027432077)))) (node (node (node (lf 1335443) (lf 1728595) (lf 11677319203) (lf 1335443)) (node (lf 1269907) (lf 139103053766869) (lf 128658296356966) (lf 1269907)) (node (lf 3154468903) (lf 1135037413527748780) (lf 3154468903) (lf 3154468903)) (node (lf 16980091053) (lf 3359063) (lf 16980091053) (lf 16980091053))) (node (node (lf 13624270987) (lf 14832836821) (lf 113261375242286) (lf 13624270987)) (node (lf 120958896783508) (lf 15101296848) (lf 120958896783508) (lf 120958896783508)) (node (lf 133603213598867) (lf 134706483716275) (lf 133603213598867) (lf 133603213598867)) (node (lf 1630279) (lf 3195235) (lf 1630279) (lf 1630279))) (node (node (lf 7600842263877932630150) (lf 66526426882073) (lf 126456051843126) (lf 7600842263877932630150)) (node (lf 1417379) (lf 1612345848116297798) (lf 1417379) (lf 1417379)) (node (lf 1499317) (lf 9298276040563618513076) (lf 1499317) (lf 1499317)) (node (lf 50033081278475) (lf 3359091) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 47832447000599) (lf 1558296054712647706) (lf 136353267253326) (lf 47832447000599)) (node (lf 129205167038635) (lf 1630362445917470794) (lf 129205167038635) (lf 129205167038635)) (node (lf 102816351084699) (lf 139104597409980) (lf 102816351084699) (lf 102816351084699)) (node (lf 1695823) (lf 10939924496) (lf 1695823) (lf 1695823)))) (node (node (node (lf 2617434119) (lf 133605092925651) (lf 13825761358) (lf 2617434119)) (node (lf 12550627475) (lf 16980353243) (lf 12550627475) (lf 12550627475)) (node (lf 792729753094504590) (lf 1892559) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 483375) (lf 3359067) (lf 483375) (lf 483375))) (node (node (lf 918828891648401546) (lf 14832803989) (lf 11677769774) (lf 918828891648401546)) (node (lf 10335993998) (lf 106994141352965631956762658) (lf 10335993998) (lf 10335993998)) (node (lf 1482931) (lf 134156727894194) (lf 1482931) (lf 1482931)) (node (lf 127008023044231) (lf 3457383) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 936828446616682632) (lf 123709622509769) (lf 138550679928886) (lf 936828446616682632)) (node (lf 1026919682631073954) (lf 15504007367) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1482905) (lf 206716307144792) (lf 1482905) (lf 1482905)) (node (lf 981897982156300426) (lf 3408249) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 12282175639) (lf 120960977617098) (lf 128657222615126) (lf 12282175639)) (node (lf 8633859947400709554314) (lf 15772442827) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103366643761306) (lf 3293443) (lf 103366643761306) (lf 103366643761306)) (node (lf 1504245711217672206) (lf 113259361976336) (lf 1504245711217672206) (lf 1504245711217672206)))) (node (node (node (lf 13355835527) (lf 981902380739747986) (lf 15436374118) (lf 13355835527)) (node (lf 12550627475) (lf 15101305037) (lf 12550627475) (lf 12550627475)) (node (lf 11879702697) (lf 202317388120144) (lf 11879702697) (lf 11879702697)) (node (lf 811075) (lf 3318163) (lf 811075) (lf 811075))) (node (node (lf 9731956871) (lf 119311441748119) (lf 133052584837166) (lf 9731956871)) (node (lf 10335993998) (lf 827491) (lf 10335993998) (lf 10335993998)) (node (lf 2007221) (lf 68727597867123) (lf 2007221) (lf 2007221)) (node (lf 14564270279) (lf 3506539) (lf 14564270279) (lf 14564270279))) (node (node (lf 12013723795) (lf 136903762043033) (lf 123157785346106) (lf 12013723795)) (node (lf 6715398561535624495238) (lf 8121032807) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 2039961) (lf 2072701) (lf 2039961) (lf 2039961)) (node (lf 14027432139) (lf 3506553) (lf 14027432139) (lf 14027432139))) (node (node (lf 12282159239) (lf 120410617757850) (lf 128657491050586) (lf 12282159239)) (node (lf 7315267629) (lf 8389501035) (lf 7315267629) (lf 7315267629)) (node (lf 12685107381) (lf 3178789) (lf 12685107381) (lf 12685107381)) (node (lf 6510223439) (lf 95667712540696) (lf 6510223439) (lf 6510223439))))) (node (node (node (node (lf 1335431) (lf 123709085573321) (lf 15369175064) (lf 1335431)) (node (lf 1253401) (lf 123709890977997) (lf 16242221170) (lf 1253401)) (node (lf 11879686285) (lf 139104127639725) (lf 11879686285) (lf 11879686285)) (node (lf 1548469) (lf 3359055) (lf 1548469) (lf 1548469))) (node (node (lf 9597722763) (lf 14832804051) (lf 100067235512366) (lf 9597722763)) (node (lf 14832607387) (lf 1585320401323032608) (lf 14832607387) (lf 14832607387)) (node (lf 102816619602099) (lf 1666395641519816786) (lf 102816619602099) (lf 102816619602099)) (node (lf 1745101) (lf 3490145) (lf 1745101) (lf 1745101))) (node (node (lf 11745222791) (lf 1777753) (lf 117659958689846) (lf 11745222791)) (node (lf 1466531) (lf 2007269) (lf 1466531) (lf 1466531)) (node (lf 12282388631) (lf 136905641320629) (lf 12282388631) (lf 12282388631)) (node (lf 1663051) (lf 3457393) (lf 1663051) (lf 1663051))) (node (node (lf 12147925139) (lf 9150593986187708924056) (lf 136351925076026) (lf 12147925139)) (node (lf 1450153) (lf 1117020815994978472) (lf 1450153) (lf 1450153)) (node (lf 3959840795) (lf 139104664527037) (lf 3959840795) (lf 3959840795)) (node (lf 15906611405) (lf 3416479) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 89070240874630) (lf 50033618231379) (lf 11678277678) (lf 89070240874630)) (node (lf 1269899) (lf 14832853205) (lf 136354877866086) (lf 1269899)) (node (lf 97318524510351) (lf 1925351) (lf 97318524510351) (lf 97318524510351)) (node (lf 2072765) (lf 3408215) (lf 2072765) (lf 2072765))) (node (node (lf 11476885643) (lf 16443449557) (lf 117659421818926) (lf 11476885643)) (node (lf 120958896783500) (lf 15101264080) (lf 120958896783500) (lf 120958896783500)) (node (lf 6863008549520194945170) (lf 134706483585203) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 56630687948871) (lf 3309923) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1187857) (lf 66526963769369) (lf 128655075131446) (lf 1187857)) (node (lf 1417385) (lf 1612345848116297766) (lf 1417385) (lf 1417385)) (node (lf 1499305) (lf 9150688575524852891828) (lf 1499305) (lf 1499305)) (node (lf 129207314784459) (lf 3391859) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 10256632912558071889926) (lf 1558296054712582170) (lf 123159664394326) (lf 10256632912558071889926)) (node (lf 102816082649227) (lf 1630362445917470762) (lf 102816082649227) (lf 102816082649227)) (node (lf 846779546229620890) (lf 139104597278908) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1504246261309063238) (lf 95667175669776) (lf 1504246261309063238) (lf 1504246261309063238)))) (node (node (node (lf 10134560903) (lf 133605361361107) (lf 14362632278) (lf 10134560903)) (node (lf 14698111123) (lf 139103322218709) (lf 14698111123) (lf 14698111123)) (node (lf 1450033) (lf 1892527) (lf 1450033) (lf 1450033)) (node (lf 450607) (lf 3391835) (lf 450607) (lf 450607))) (node (node (lf 1171471) (lf 1761367) (lf 15369355310) (lf 1171471)) (node (lf 1261718) (lf 106994141370980030466244642) (lf 1261718) (lf 1261718)) (node (lf 12685058227) (lf 134156727763122) (lf 12685058227) (lf 12685058227)) (node (lf 1035941177416278150) (lf 3506535) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 936845489248256140) (lf 136904298930391) (lf 113262180548666) (lf 936845489248256140)) (node (lf 100616656707719) (lf 15503777959) (lf 100616656707719) (lf 100616656707719)) (node (lf 2039989) (lf 206716307046488) (lf 2039989) (lf 2039989)) (node (lf 1053955576194228362) (lf 3424633) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 14429659287) (lf 990912328639266970) (lf 136353804124246) (lf 14429659287)) (node (lf 8633913990596238000266) (lf 15772442795) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102816283967642) (lf 3350935) (lf 102816283967642) (lf 102816283967642)) (node (lf 14027448523) (lf 15369109520) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 11208417415) (lf 1089988771796639890) (lf 15704809578) (lf 11208417415)) (node (lf 14698111123) (lf 16980386013) (lf 14698111123) (lf 14698111123)) (node (lf 11879702673) (lf 202317388120112) (lf 11879702673) (lf 11879702673)) (node (lf 11953940565911115726914) (lf 3375457) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 11745239183) (lf 118761685926086) (lf 136351119769646) (lf 11745239183)) (node (lf 53328528744465) (lf 893029) (lf 53328528744465) (lf 53328528744465)) (node (lf 12685058197) (lf 68727597867093) (lf 12685058197) (lf 12685058197)) (node (lf 15638012103) (lf 3178861) (lf 15638012103) (lf 15638012103))) (node (node (lf 14161207443) (lf 136904298930389) (lf 15369453626) (lf 14161207443)) (node (lf 8486285992611741450374) (lf 7047274569) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16711491737) (lf 1711436585663037532) (lf 16711491737) (lf 16711491737)) (node (lf 14832738507) (lf 3187075) (lf 14832738507) (lf 14832738507))) (node (node (lf 14429642887) (lf 1810525) (lf 15369764960) (lf 14429642887)) (node (lf 11879686315) (lf 8389501005) (lf 11879686315) (lf 11879686315)) (node (lf 12685107373) (lf 3326245) (lf 12685107373) (lf 12685107373)) (node (lf 53331750412305) (lf 100065759117336) (lf 53331750412305) (lf 53331750412305))))))
set_option maxRecDepth 65536 in
private def p1491695 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6aa248c1fd03dd 0xfac1d844938382 0x125e1ec83d6892b 0x12661eb83d90789) (w 0xaa41eb83d90745 0x127616e83528937 0xf4a24fc3eb07a5 0x127416684a1892a)) (q (w 0x77424944a385ba 0x12961f583c08927 0x129e05d805b0171 0x12a610180bf0551) (w 0x4b6063812d001d 0x5ee1a0817b06c1 0x12ae0dd81c10485 0x12b618e84a50761))) (q (q (w 0xb741ab8499063d 0x4d409744af85fa 0xab411284928963 0x12ce13d82790556) (w 0x2da25ac15501a9 0x3a25bc42f00ee 0x12c22244b9882e 0x10c00744bb884e)) (q (w 0xe2a25ec4270822 0x26c007438b8752 0x2640074097812e 0xfac1ca409b812a) (w 0x3a25fc39f072b 0xe541f144198832 0x130e212800e8983 0x3a20dc41b001d)))) (q (q (q (w 0xddc1c144c58826 0x6aa1bbc37f033e 0x66a1bfc29b052e 0xe0e0c683710212) (w 0x6aa25ac1590969 0xb1c1b544c7840a 0xf641c844c9858a 0x13361f5838c8997)) (q (w 0x104400744cf87a6 0x134626583888823 0x6aa269c11b0335 0xf9c1f242918522) (w 0x65c08d842889ab 0x104c22f8443096a 0x11c420b80d48827 0xb14163836c882f))) (q (q (w 0x122c21280d4896b 0x135e050812c884b 0x136604e8071016d 0x136e06180c70295) (w 0xe1a26ec09f016d 0xf9c1cb44df87d6 0xe3e136838f072f 0x3a270c1df0559)) (q (w 0x136c00744e3881e 0x105620a800e89b7 0x5c2272c0c301bd 0xf1a273c17d024e) (w 0x92421f437986f2 0xfac1dc44e9885e 0x13ae24c83568773 0x33e06780d302c1))))) (q (q (q (q (w 0xf42276c0930171 0xfac1e643d187b2 0x9f40ef81d6879b 0x23405b44ef84f2) (w 0x13ce1e9835689e3 0x13d603f807b001d 0x13de09a813b02e5 0xf3a1b9c3df06e5)) (q (w 0x1ec05b43cf87ce 0x13ee03c80b689f3 0xf0a27ec019016d 0x17c05b44ff89aa) (w 0x32416082ba8a03 0x140e02480ba8577 0xc8a252c4a5070d 0xa34148450589d6))) (q (q (w 0x25c13e428d84ea 0xa46117834e812f 0x9e21ddc3e70775 0xa5413d45078126) (w 0x14261198370852b 0xc82285c4cd0781 0x127c1c3450d85fa 0x94412a81aa893f)) (q (w 0x98613081aa8a1f 0xd6a288c24d06a9 0xb92289c2db0676 0x131a172c35b01d2) (w 0x3942724207840e 0xfee1fd800e898f 0x49428ac13b0335 0xc8a28bc0d101a6)))) (q (q (q (w 0xdcc1c04519878a 0xae20cfc19f0002 0xd421b9c3170626 0xaaa1b4c3690282) (w 0x44c2724381844e 0x53c122814b05ae 0xa426d806300c2 0x582089c0bb016e)) (q (w 0xaaa16bc19b01ce 0x99428dc2af03c2 0xdaa28ec1a1034e 0x147e0d5822f0616) (w 0xc440ec81f709c1 0x124c15541d983f2 0xddc06541f7855a 0xab40e082aa83f3))) (q (q (w 0xae616082b88383 0x2ea1bbc2030551 0xea41e54493808a 0xa400d84e28797) (w 0x138605b80bb00c2 0x75a290c2090559 0xc613c82750062 0x67a0ebc2fd05d9)) (q (w 0x9820cfc213041e 0xd1c097420f84be 0xd5a130c3330672 0x9e616e824f0936) (w 0x9ba0d9c1b30489 0x12fc15242ed8502 0xf2c1d342a584da 0x126e0ad80d48797)))))) (q (q (q (q (q (w 0x12fe1d782b70599 0xf941f383d506a9 0xd24220828106be 0x51411d43e58676) (w 0xfac1db838d05a6 0x5161d3839f0752 0xb7416684a106ad 0x12b416642d38872)) (q (w 0x1286178833287cf 0x148e11f84ad845e 0xf9a292c3450941 0x12821f3c2dd03fa) (w 0x4b2293c2fb07ca 0x13a4293452981e2 0x8cc155452b887e 0x1284297c22f0a5b))) (q (q (w 0x148c292852b0866 0x148e2188311036e 0x1496123852d0941 0xbcc20780970a45) (w 0x127424c831c812f 0x10ca24cc43905ba 0x60c21445238556 0x902295c4270326)) (q (w 0x12b4010c23f0042 0x14b6188842c895b 0x149e1a28527087d 0x10ca298c22f0555) (w 0x10c425085270a5e 0xd1421b82e48943 0x91c04b84ad09d2 0x25c2928432812f)))) (q (q (q (w 0xa3c13a40978942 0x7f424c4097812e 0x25e1798096851f 0xbce18e83cb0545) (w 0x5d2250c1790335 0x91c15544ad8122 0x25e18780968a4b 0x149e01081b7047d)) (q (w 0x14408b805707dd 0x126c1a84051806e 0x103c19983390272 0x2041224057886e) (w 0xc2417880568a67 0x10dc04b81ab060a 0x103c09a849a80af 0x95c1724097886e))) (q (q (w 0x13a40fe82f28a6b 0xd1c24d45378502 0xcd224dc437081e 0xc2424d82f1012e) (w 0xbc611482e4812f 0x10dc04b81ab044a 0x22c25b409780ae 0xf241fe839b04da)) (q (w 0xbcc11b83c7049e 0x10b40fe8537063a 0x1104140843f0622 0x15c10682fb060a) (w 0x10cc04b843f05ba 0x142c11c42378872 0x14b40fe81af063a 0x85421784e905e7))))) (q (q (q (q (w 0x10fc16e82370356 0x83417d8437012e 0x25e219843900ae 0xaa4190805103e5) (w 0xf641cf83c10712 0x8e41c6839107d6 0x57c06a405183fa 0x92c17283fd068e)) (q (w 0x10b40d78051048e 0xbec21b840f0622 0xc2421c8057041a 0x86421781e303d6) (w 0x10c410b81ab0866 0x14621b8057012e 0xbca0afc0a30851 0x14421f84e905ba))) (q (q (w 0x25c2188219085e 0x15c10682fb0866 0x83c17840518872 0x79c15640978356) (w 0xf404d41eb83c6 0x7ae0f58050846f 0x6ac178c2250701 0x14402b843703d6)) (q (w 0x15e16e82cc80a3 0xff2028c30f00a1 0xbe20f5c24b02ba 0x746007852903a2) (w 0x2f40e3816d05f1 0x9140d6801d0922 0x54c13081d100fe 0x103c1cf83eb070e)))) (q (q (q (w 0xc44216833900a2 0x1740db824483a3 0x91c15181d1000a 0xc4421681fd0a4e) (w 0xd0c22082810672 0x6040ba41d18666 0x64c21484d704c3 0x2a2179c533084e)) (q (w 0x1a40bc808f0066 0xcdc19d834706c6 0xe9c1d483e905e6 0x103c00782810546) (w 0x103c0c1812e8067 0xcdc1b68533026e 0x6dc01984410686 0x6ac0e882f700a2))) (q (q (w 0x149c12e8247086e 0xce188842d03fa 0x914097c01d0175 0xcc001840f09ea) (w 0x6dc03d82448067 0xce1888033000a 0x57a09bc34306d5 0xa4c13a415f8326)) (q (w 0xcc0bcc431039e 0x149a019c4370356 0x10cc12b81d18622 0x4c00040338066) (w 0x8ec1ba81cd0426 0xe7424881f30472 0xfac1d78387071a 0xa8c0a2839f056e))))))) (q (q (q (q (q (q (w 0x10b40f581fd035e 0x10d4206842b0622 0x10bc213843905d2 0x10dc0d581790502) (w 0x5e6123851a828b 0x7ae05b82370175 0x2e402a80170135 0xbdc19c401783d6)) (q (w 0x2cc01d812d02ee 0x7a40f580170032 0x7ec10082ad07de 0x940dc4055881e) (w 0x9b4008819f05be 0x5c045809b07de 0x7bc01b81cd0172 0xe141c4839903e6))) (q (q (w 0xe341c883eb07b2 0x98c1fe806d0476 0x9fc0f481e1055e 0x10d4207840d0856) (w 0x2e2008c1af03b6 0x7cc01b80178122 0x8ec1c883d90712 0xaac13183fd00da)) (q (w 0x64c21481af0022 0x64c214805502f2 0x109c21781ab0872 0x5142198311085a) (w 0x460198437064a 0x10c40e7828704e9 0xc940a284330022 0x4601984370356)))) (q (q (q (w 0x11041a1852b06d9 0x12fa008c0510022 0x67c1ba82df073a 0x73410980130002) (w 0x12440f982390476 0xfac1db8387071a 0xa8c1d3839f0752 0xab2000c1fd035e)) (q (w 0x149411c401383f6 0x460a98010804b 0xe9c1d483dd06ad 0xce0fe82dd0546) (w 0xccc19c813906a1 0xac4169843e80ab 0x2ce21b835d00aa 0x10a404d80f104c1))) (q (q (w 0x13d404084270326 0x2cc0d6824500fe 0xc442938247081e 0xcc296409b8022) (w 0x10e421f84e90502 0x10fc12382d28167 0xc4421681af0a36 0x10e40d580b30866)) (q (w 0x441ae80550562 0x2ce04d842f086e 0x10cc21684e90065 0x9d413f82870622) (w 0x26c0598431039e 0x10fc21b81ab0872 0x3f428c409b8022 0xefc1eb830307b2))))) (q (q (q (q (w 0xcec1ef8353051e 0xac415b83330756 0xc9421a840d0856 0x7f421c82dd05d2) (w 0xa8c13f836a8167 0xec419d83eb073e 0x10e416e82cd0946 0x1dc12240f183fa)) (q (w 0x99c05980f1035a 0xc442168527048e 0x6ac0ed80510866 0x1104008843f086e) (w 0x4bc0db40778136 0xc442958081048a 0x14403b837f06e2 0x1de04d8441086e))) (q (q (w 0x3c207ec1cf0519 0xc4421681af0166 0x76c21c805109d2 0x2ce220842f087e) (w 0x84c00a808700dd 0x8ec168851d06f6 0xe341d883e10472 0xadc0a183eb075a)) (q (w 0xd4c251852b07a6 0xc9421a840d0856 0x10bc21f82dd05d2 0xdc40d7833b0a4a) (w 0xc441bf842d06d6 0x1dc21780b30866 0x26c22080fd0862 0x10dc0d5843900a2)))) (q (q (q (w 0x63c1b840118022 0x1be12981d0802b 0x7241f583870921 0xa041518001073e) (w 0x91c11681370882 0x10b417281af03fa 0x10d4206842b0622 0x1441748325086e)) (q (w 0x10cc21783450872 0x1dc10782e480ef 0xd140d3843700de 0x8b413a406f8022) (w 0x9f203bc2f505ca 0x1dc2184087814a 0xd14199843700de 0x62c0cd406f8022))) (q (q (w 0xa0417f800080ef 0xc4421683e50137 0x10ac0e8842f09d2 0xba41928435081a) (w 0x8bc21c806f087e 0x29600883490882 0x6bc248849f0939 0x10b4293842f09d2)) (q (w 0x10c413a81c703a6 0x10e4037843f014a 0x44119822f0676 0x44119822f0a46) (w 0x10c41408032814b 0xc4421682f504ea 0x1bc21f82510866 0x110412383330872)))))) (q (q (q (q (q (w 0x294008822d06d6 0x6bc169403380a2 0xac421c8311085a 0xcc21782470666) (w 0xce052806f087e 0x10ac274809b07cd 0x6bc21f8435081a 0x64c214409b885e)) (q (w 0x1d426b84270167 0xdc05d80b900e6 0xff415781fb03e6 0x26c21982d3049a) (w 0xecc1ec8389064a 0x10bc0d782dd059a 0x3c204dc43f0872 0xdac14b843309d2))) (q (q (w 0x10fc174809b0882 0x6bc19982b1066e 0x10e4188842d085e 0x13a40fe82a28137) (w 0x9d413f82850866 0xfac1cf809b0862 0xb740d782cd0762 0xbd42168527085e)) (q (w 0x4421c80510622 0xccc158806f087e 0x2da008c033014a 0x15c21c403380c2) (w 0x1be0c0819a80af 0x26e156822d055d 0x296048818102e5 0x3c60b4810101e5)))) (q (q (q (w 0xbc4008c30f0021 0x4b603180b681fb 0x2ea02fc21d00be 0x6aa097c0b70052) (w 0x10dc07e8137853a 0x64c05284288273 0x6c0a580a5884e 0xcc4207800f0176)) (q (w 0xaac008823d0436 0x4407e805f0272 0xaac11e812e828b 0x3f4008805f028a) (w 0xe4c01241458272 0x6bc02b83b50792 0x4e40a28219085e 0xc442168439041a))) (q (q (w 0x109a012c0110562 0x4e60af805782a6 0x89402f828704f6 0x10fc1728535012e) (w 0x10dc19582f5004a 0x77c0fb40258022 0x52c07280de812f 0x4407e805e81bf)) (q (w 0x3f6267823880bf 0x94028809705f1 0x4402f82150356 0x85409b4097886e) (w 0x4de008805f086e 0x1a40f280f10161 0x148428b82ad025e 0xaac11e8259081e))))) (q (q (q (q (w 0x10dc10a81ab0436 0x37c06b814a825f 0xd44080852b01aa 0xc8c08b85170336) (w 0x103c15681fb0412 0x10e421f82dd086e 0x12741eb83d9078a 0x10e419d8257087e)) (q (w 0xaac11e82ab048e 0x25c09b812f066a 0x10dc02f82150356 0x66a02fc0250022) (w 0x5b407880f301fe 0xaaa04bc02f081e 0xd6421f40d7850e 0xe341f583d3093a))) (q (q (w 0x6bc06b82470472 0x9ec04b83350676 0x6ac0e7828705f2 0x17c10c8217085e) (w 0x441068051086e 0x94188842d0872 0x14606482b8804b 0x37202fc0c70265)) (q (w 0xb1c1a740978186 0x376063813081af 0x3d206fc0c501ed 0x30c07040f1818a) (w 0x3ce163834c81c3 0xc2a07ac2c706a1 0xb0c17340f7858a 0x4c6162830c825f)))) (q (q (q (w 0xa42099c0c70961 0x3241b94137858e 0x5a61198368828b 0xad20afc19702bd) (w 0x54420940c18182 0x32e1be80ca82db 0x3a0bcc3df0755 0x32400740c38186)) (q (w 0x316062800e8193 0x3a063c0c7001d 0x107400740cd819a 0x6b6210800e833f) (w 0x3a0dcc423001d 0xfb400741cd883e 0x1e00380d4801f 0x352005c00b01a9))) (q (q (w 0x674060400d801a 0xb040a240c1857a 0x516163816881ab 0x12720b4c2250555) (w 0xc3c01240fd81fa 0x1442978332804b 0x64c02b419d804a 0x10dc0ce81aa80af)) (q (w 0x67621b81ab05e2 0x31a032c0650669 0x8720e7c00b000e 0xc6a032c33300ca) (w 0x67414e82ad040a 0xbc078419d804a 0x10dc14c81aa83a3 0x60404880ac83a7)))))))) (q (q (q (q (q (q (q (w 0x77e26881f483b7 0x109c21b815f0965 0xcd4114833882bf 0x51c0b5813283d7) (w 0x2e405d819b00c2 0x7c41908037022e 0xef41dd838b0786 0x147a0b5c2fd03ae)) (q (w 0x5ac22081d78706 0x10ec15682ab03f6 0x9421b81ab0532 0x7d4298833683eb) (w 0x7b401884310396 0x10ec21b81ab0532 0x10b2018c2b1004a 0x67401881ed862a))) (q (q (w 0xc429883328063 0x5a421b81ab0532 0xc621b81ab0532 0xa404680db0185) (w 0x5a605d80b70296 0x23c05c80270155 0x81628d803083eb 0xcda107c29d0061)) (q (w 0xac40b5851701ea 0x8740fd820900aa 0x10dc13284d9055a 0xc40d380250876) (w 0x67418a842d06ba 0x64c0a8842680ab 0x69c13280550852 0x4fc03440558062)))) (q (q (q (w 0x2dc05580af00b2 0x15e02b842880b3 0x2ae13180590122 0xcc416c80e9025d) (w 0x109c0b4824509c2 0x138c0c981b500fe 0x244047808d0852 0x2ac02a825900b2)) (q (w 0x72c10782ad03ca 0x67421d8315085a 0x8141348031034e 0x1c2714025804a) (w 0x5202ac00b001a 0x94220829b03c6 0x110414d82ad0062 0x2aa00ac031004a))) (q (q (w 0x960d381e103ca 0x8640af81510a39 0x146a02cc28704ea 0xab40ee8059004a) (w 0xc400a8431050e 0x960da8244802b 0x72c1af84c104d5 0xc5421d842d05fa)) (q (w 0x56c02a4031861e 0xd7a02cc43702ae 0x1354135832705d6 0x4fe0e982aa8157) (w 0xc720afc0910851 0x11041bc836b05f6 0x3f411c833d0726 0x7e207ec2dd035e))))) (q (q (q (q (w 0x5ec17082e301f6 0xf8c18e832106c2 0x59c19440fb8782 0x3ec1ca83cd04e2) (w 0xc414181db0852 0x75c220833d05fa 0x10e4187843b0396 0x10ac21a842d01fa)) (q (w 0x8c41238223081a 0x84421b81ab045e 0xbf424c403183f6 0x10ec0eb8441067a) (w 0x7ec0188311062a 0x74c00a843d055a 0x6ac128842f048e 0xc609f843f086e))) (q (q (w 0x141a07dc03d0175 0x10dc0d582ab044a 0xc6018843103a6 0x904010805b09c5) (w 0xc0417f81f88043 0xc412f813e81fb 0x492018c4370356 0x50406b413f829e)) (q (w 0x59e00e82448283 0x5061b5814106e1 0xd7a02ac43700a9 0xc3c21c416985fa) (w 0x854199416b85ba 0xd2c19a419d8692 0x20c01241298252 0x20e19e8168804b)))) (q (q (q (w 0x8e20b4c09902e9 0xa2c0e041d3835e 0x76e0d7823a83af 0x5d2060c1790181) (w 0x17a0bcc17f01da 0x36c02fc14b026a 0x6141b841dd80fa 0xc3c15d41e1860e)) (q (w 0xd7c289831c83c7 0xe8426a83a506f2 0x9b4106802083cb 0xc1c0c883708043) (w 0x68c0d3803083f3 0x74e10881d2840b 0x646183819106d9 0x5c2104c3cb0641))) (q (q (w 0x16c0d9420f8306 0x38c04b41b380c6 0x38e0d380f6812f 0x80c1bb83cb0645) (w 0x84e1088238834f 0xdda10bc10906d9 0x10ba104c2030412 0x834000801104b6)) (q (w 0xbb415283250392 0x10e4216843101ba 0xc440458139013a 0x3b40ba830f02e2) (w 0x1034215843505d2 0x1640bf8157048e 0x10c2000c15300ae 0x40bc82810272)))))) (q (q (q (q (q (w 0xe7c17e83950876 0xfbc05f84a90412 0xff40cd81170242 0x15c02c815d02fe) (w 0x612384330882 0x460a681350149 0xff413f80890161 0xfbc10184a90546)) (q (w 0x4402a8121020e 0x66c07382470023 0x125c0b583568113 0x22612380890746) (w 0xde419081fd03d9 0x12bc21c82fd074a 0x22421d8011014b 0x66c0738117048e))) (q (q (w 0x64c0a784268023 0x6040c5842900aa 0x10fc00880898276 0x621984410002) (w 0x461a0833f01f9 0xb4034822b04ed 0x1d400c84e303ea 0x24c21380b709f6)) (q (w 0x61c214819309da 0x9fc14084310302 0xd6c19682f880eb 0x10c406e826f038e) (w 0x5c40458139013a 0x10ec191817905b6 0xe9417e839506f2 0x80c2548209073e)))) (q (q (q (w 0x3fc1fe83ef017e 0x55c0ae81090242 0x45c02b815300b2 0xc3c052843a81bb) (w 0x125c1ab82dd0872 0x64c0af40a58746 0x2e402a814d084e 0x10b41f780410242)) (q (w 0x29415181fd0406 0x45c07380dd087e 0x5fc02c40418336 0x22402040a580ae) (w 0x4e408380ae8083 0x14c092408980b2 0x24c27680af020e 0x1d4218819b01ce))) (q (q (w 0x106020827f0502 0x4e405080210861 0xbf421d81790116 0xa9c1cf81e5072a) (w 0x92c10180bf085e 0x57409083fd07de 0x12da010c05700b2 0x109c0c984290122)) (q (w 0x93c12483fd02a2 0x2242184053887e 0x66c010827f0502 0x11040208053014a) (w 0x1042000c0010866 0x1060148021811a 0x82029c091016d 0x2c2084021811e))))) (q (q (q (q (w 0x25a02cc44b001a 0x16203ac01b0222 0x8441c74059800e 0x133427940898426) (w 0x6bc0ef81d2812f 0x1662258058814b 0x16206ec12100ed 0x5c207ec18b030e)) (q (w 0xfc209ac17500c2 0x56402c41398402 0x64063415d82aa 0x174063415f80ba) (w 0x5ae0de81b680bb 0x17a0bcc2450482 0x4641f941b7898e 0x7140df82428393))) (q (q (w 0x90400e816a837f 0x6c02f416b848a 0x24c14a41b7836e 0x1f403c84b88127) (w 0x87c113827a838b 0x240424087810e 0x80419141d38006 0x2c00381ac83bf)) (q (w 0x46c00341ad890e 0x40406f41e5823a 0x2c00384c48203 0x64c26241f588be) (w 0x1cc02380ba843f 0x87e10f841080e7 0x88e22d81930891 0x382059c1970165)))) (q (q (q (w 0x3f2070c115062e 0x8960a8819b02b2 0x1dc114c00d03e9 0x1bc112819308be) (w 0x109a112c15902aa 0x64c0ca815d0236 0x43c09a422b82a2 0x1c6038809d016a)) (q (w 0x43c02180c702dd 0x24403880730172 0x894115816d0332 0x1ce07f84ac80e3) (w 0x1cc0ae40b580aa 0x5b403880b5032e 0x54411281990456 0x882038c15902aa))) (q (q (w 0x7c2039c273044e 0x8040e5850d094a 0xdb411980d6816b 0x31209ac371021f) (w 0x43c0f04159808e 0x35a087c185060e 0x79c07b415d8a12 0x52a07bc36f06da)) (q (w 0x39408a406180c2 0x57407940e581ce 0x576012816a81e7 0xcd20b6c01b0175) (w 0x80c13c416f81aa 0x44e0408112830b 0xb6407481bf025d 0x940da814b0662))))))) (q (q (q (q (q (q (w 0x1404081dd01b6 0x3a605f8184804b 0xff41f784390866 0x1dc003412f887e) (w 0x1de0388267034a 0x66c0ca818b03e9 0x1403b8255002a 0x41c14e80b080ef)) (q (w 0x65422f81f50a1e 0xc6a00ac255002a 0x1c07f810905f2 0x99c0d081a503aa) (w 0x1a403b8199002a 0x90c1988219042a 0x2ec023801d02ba 0x1c40a5805f0a06))) (q (q (w 0x53401280050006 0x5b40408113029e 0x560a981130102 0x760238043043d) (w 0x162012c0150176 0x9203bc1f50326 0x454075821f00fe 0x56c00e80770236)) (q (w 0x5e2012c01502ae 0x2f403183170632 0x117a058c07b000a 0x2f600680590326) (w 0x12c18b812d02d5 0x96012807b0162 0x2f2020c041016d 0x1d400e819b0316)))) (q (q (q (w 0x46c07580e080eb 0x1ec00f8077043e 0x56c01280750176 0x110a012c01502ae) (w 0x940598057032a 0x1fc0104025802a 0x64c00a80bb0172 0x12f403d804080eb)) (q (w 0x6542138075008e 0x7c2020c193002a 0x4f40b040758396 0xbc03980e502de) (w 0x4cc00e84c50172 0x12ac11f807b00fe 0x146c157820b0376 0x13c01280710556))) (q (q (w 0x10422180b30632 0xbc06f404f802a 0x5e2039c0b901ca 0x11c00e807b0436) (w 0xdfc0b0814100e6 0xbf40cd84690276 0xc8c18e811705f6 0x9441ab83db06f2)) (q (w 0x33c027824704aa 0xc4c231845f00e2 0x119c18b846105ba 0xc6422b8201004a) (w 0x10400a84430166 0x13c074845c809f 0x1c4200831708c2 0x110c059802508ce))))) (q (q (q (q (w 0x382012c0150082 0x1fc262802f01ca 0xfc05d80b900f6 0x2cc01283f3023e) (w 0x9600a80410886 0x3a020c09d09f1 0x13e023803f0086 0x562039c08109b5)) (q (w 0x9400b80ef0082 0x2ce00b80248163 0x5da067c0910049 0x10c06780b700ba) (w 0x9405880b3008e 0xec01e84da80bb 0x65c208403b8102 0x5d201ec07309c6))) (q (q (w 0xae05080b90056 0x14e012807f00a5 0x14c01e81810055 0xf6012804100ba) (w 0x5ca029c09109ed 0x24402ec0b902be 0x1ce038803d03a6 0x1ca050c0390169)) (q (w 0x1ce04880b70302 0x5da02ec02b00b9 0x7a401a40b1818e 0x13ba01ac0a9015a) (w 0x822056c0090a02 0xc7a059c24f017e 0x13440f740b585ba 0x93420040cf8472)))) (q (q (q (w 0x9422340df88ce 0x114c12683fe804b 0x3f4269805881c3 0x654213815b02ae) (w 0x38401240598326 0x960c9816300b2 0x2e202cc1490229 0x29e12382ab014e)) (q (w 0x3861fd824d0371 0x29c025803f0415 0x29e123851b055e 0x66c08f83190415) (w 0x91c28d82af014e 0x1660758058814f 0x11c03e80d90045 0x39604684fa8047))) (q (q (w 0x2c05d811b00b1 0x38425c40598086 0x53401180e500b2 0x6ec0e1801502a6) (w 0x91c15780a7034a 0x1012011c02502c6 0x1202053c249049a 0x29e053840b0496)) (q (w 0x100a070c01508ed 0x54075c46f049e 0x8c0a980a701c2 0x940a7802502c6) (w 0x1e403084fa802b 0x29c07584768047 0x10bc04084aa80c3 0x6ac0a9843f049a)))))) (q (q (q (q (q (w 0x91c102851b055e 0x15c21f40a7886e 0x29c219824f00af 0x58c012801507fa) (w 0x71200ac071032a 0x340e740258102 0x1de05e8076814f 0x77205ec0d3021d)) (q (w 0x27c05640e1800a 0x4615f8010813f 0xc6422681db0889 0xe40f940ad862e) (w 0x8a2075c1af03fe 0x3d419a40ef88be 0x640b340f583d6 0x43e01080b681fb))) (q (q (w 0x8ec111806b09b9 0x7cc1c484cb0426 0x6bc18b844c8227 0x43a089c113025b) (w 0x44c223407b80f6 0x12ec01b801500f6 0x109c0b18047003a 0xca03dc193032a)) (q (w 0x83411d833900d6 0x72c1c480cf0996 0x27c0d7844903e6 0xc4c06a844d089e) (w 0x6542138015062e 0x114401e84470326 0x12c25d801d00f6 0x64c0ca8427006e)))) (q (q (q (w 0x12841b0403382c6 0x115428682fd022e 0xcec24e84530686 0x4cc226844f066a) (w 0x5418b831301aa 0xf040c98195084e 0x2e402d83e307a6 0x1ee01981630176)) (q (w 0xd541b6833d08a9 0x64c00a8187027a 0x40408a409f85f6 0x2140e9801f0626) (w 0x16c0cd8071007a 0x114a00fc0bb0172 0x11441e9809f02ae 0x47403b832100f6))) (q (q (w 0xcc00f81170236 0x64c0b18195084e 0x23401a40338782 0x26004818700ce) (w 0x47c08d811d00ee 0x64c0ca842702c6 0x1fc0568446806b 0x65421380150042)) (q (w 0x2ec03580b90326 0x6542138035003a 0x64c0b18033099a 0xdc09681f2803b) (w 0x7c25d803309be 0x58c00e803d088e 0x760c98195084e 0x111400f811f0271))))) (q (q (q (q (w 0x58c0ca84270632 0x4e200fc01d0326 0x7400f84bb007e 0x760c98195084e) (w 0x10fa00fc1cb0149 0x152010c15306ae 0x62c019c14f029a 0x7201ac01d0336)) (q (w 0x1e4062403f82a6 0x2e4017811480ab 0x25c11d402f8086 0x67c021c1af05ba) (w 0x1f401284150372 0x9600e801500d6 0x52c05d8047018d 0x74011802f004a))) (q (q (w 0x9618c8317007e 0x2dc05d80290185 0x9406c814909e2 0x960ca8035003a) (w 0x44220818f06d9 0xb8c17083550676 0x125c0ca842b081a 0xde419082fb0746)) (q (w 0x45c00a82a3074a 0x6540b18057004a 0xfbc09080328023 0xcc00e402f8406) (w 0x9fc1b84035832a 0xd408281090002 0x74150802f0022 0xbba000c195004a)))) (q (q (q (w 0x20c0b280cb0182 0xee426a836502f6 0xbf428683c10786 0x10d42068025022e) (w 0x8040f64011832a 0xb24187843b0022 0xc40e0827f087e 0x54c038803d0a3a)) (q (w 0x1102008c195003a 0x704008802f853e 0x10fc28e82e30062 0xfbc0388153007a) (w 0x7401280f90242 0xcc0ca80010866 0x82000c01d032a 0x460ca801d002a))) (q (q (w 0xfbc1bc81df03d9 0xcc008812107b6 0x40128117003a 0xbf40174001832a) (w 0x77c21683110876 0xc41bc81c1063e 0x4bc008851d07b6 0x10fc09082dd07de)) (q (w 0x1c40a98033007a 0x10e40128117003a 0x3a000c1950002 0x3e05d84a700fa) (w 0x3c02781110045 0x4440118414801f 0x1052008c0470096 0xc6405d84a700fa))))))))) (q (q (q (q (q (q (q (w 0x7400782010022 0x9408f8001004a 0x8041fb400f8002 0xc640a6805908d6) (w 0x3c08e811f003a 0x67a007c0250002 0x46c0f2800b001a 0x542824011823a)) (q (w 0x3e0078025022e 0x46241814d0021 0x1c005800d0371 0x5340a980158912) (w 0x9400e80e70236 0xc5c00840218002 0x8400e800f05ba 0x5ca000c0250002))) (q (q (w 0x5f406984e703a2 0x121c19e848a801f 0xcf40d640118912 0x2c00681b90986) (w 0x322008c011000e 0xb04003800b001a 0x8609380a6803b 0xbe2012c4ff0a19)) (q (w 0x4ac0b8402f83c6 0x5fc07680bd0063 0x4d407180d68067 0x42409a403581ee) (w 0x341fd403f806a 0x101c00384070016 0x2c00381cc808f 0x312025c485001a)))) (q (q (q (w 0x3d2027c00d000e 0x15e0a9814f003a 0x116202cc0010851 0x1194230845b003e) (w 0x65c221401f88c6 0x1c20d405b8002 0x19e23f800b001a 0xc2035c00d0359)) (q (w 0x1cc22b407981da 0x4840cd407b8002 0x1240d881d880ff 0x17405b4049840e) (w 0x23604a84b880bb 0x2560c0809100b9 0x25e19c81eb0439 0x1162009c0130a19))) (q (q (w 0x7f41fa409f8002 0x2c02740a58406 0x1ae243806a809f 0x123a046c0990119) (w 0x3fc027409981d6 0xd60c18034815b 0x760c681890039 0x2f606880d30249)) (q (w 0x16e039805b00b1 0x1062060c17f00fd 0x11ec006800b000e 0x30e027820e800f) (w 0x1fa063c4b50042 0x26423b40c9831a 0x8d4034409987f2 0x1e2034c0a9015e))))) (q (q (q (q (w 0x53402b407982fe 0x2a6000846680af 0x17e02f80db09b5 0x99a007c127001d) (w 0x9140de82d5033a 0x85c07b40af8482 0x9140de82668197 0x3cc0c840cf8482)) (q (w 0x13a068c18d060e 0x1e417b8129029e 0x60c01884b50636 0x356084812480f3) (w 0x119c08c82fd0165 0x2ce20083f308c6 0x131206cc07d01f5 0xc3c23040db8002))) (q (q (w 0xfcc23380b301d2 0x544000840108d2 0x6cc26d40b382a6 0x8a026c029009a) (w 0x3ba002c00509ca 0x38e0c580238002 0x23c05c802700d2 0x384013c0e501b6)) (q (w 0x36e0a78151029a 0x20400281b70175 0x2cc06c802681d3 0x9e0a68151029e) (w 0x22059c0d301a1 0x68c024400981a6 0x26423640038006 0x2660ff81f08093)))) (q (q (q (w 0x152016c02d010d 0x6401680b100fa 0x28c05c80b709f6 0x9e04a8026805b) (w 0x60405b814702e5 0x42401a40558122 0x3e0c1800f026a 0x30a01ac103009d)) (q (w 0x53c0a68033014e 0x12d40cd8153001e 0x3e013810b0306 0x69a019c0bd007d) (w 0x119c1f9811905ba 0x2fc200408788c2 0xcc0cd40a387e6 0x3240114033831e))) (q (q (w 0x42c0a7814d0066 0x8a019c00f004e 0x2cc0a780b1829a 0x54c00780270066) (w 0x115c01c8098801f 0x3fc078403387e6 0x60c018819b0056 0x26400080868133)) (q (w 0x21e0858027001e 0x71c0e5809308b5 0x423184570066 0x294154839f09be) (w 0x3c04c8087062a 0x182019c10b004e 0x544051406182a2 0xa8403080330002)))))) (q (q (q (q (q (w 0x42c013800f0132 0x21e0a780228067 0x26401980938192 0x9c0a6800f0216) (w 0x125c1aa80488067 0xa8c1cf83a309be 0x7e40c8827f0676 0x53c0c7819b024a)) (q (w 0x1841878311014a 0x42c15080270066 0xc3c18880790126 0x534007810b0066) (w 0x4fa007c153004e 0x1040cd81090076 0xce0a68183026a 0x32020c14f01d1))) (q (q (w 0x53c0a880cf0352 0x17c02680630192 0x534019804101c2 0x20405b80bb0052) (w 0xdb406a819a8067 0x6c0a5832f031e 0xa401d84db01fa 0x53c04080b70176)) (q (w 0x86c05780048037 0x53c04080330036 0x9c007815302a2 0x2aa007c10b0542) (w 0xc9a00dc397079e 0x125c1e883530596 0x84413680890732 0xa61448064804f)))) (q (q (q (w 0xacc177810d059d 0x2d41e084950772 0x422e403385fa 0x10600780950077) (w 0x992019c2dd0065 0x732024c2af0136 0x122026c19f0066 0x11d2024c51d0416)) (q (w 0x17e23c84730066 0x9a012c0250105 0x1234204847d049a 0x118a012c33d004a) (w 0x125c00083c50a1a 0x9fc155824706aa 0x722012c33d004a 0x7c22b40278002))) (q (q (w 0xabc01b82470002 0x1f40fd80bb0a06 0x22c047804d004a 0x11418d401f81ca) (w 0x2e405b8019009a 0x9c02f80e5003e 0x42c054804102a2 0x42344019812a)) (q (w 0x6604a8019003f 0x96017831103a9 0x41c07f8069011e 0x38c0cd812501aa) (w 0x54428e801901ca 0x53c08580950082 0xcc2314019829a 0x9c00f800108c2))))) (q (q (q (q (w 0x37c22c401f8152 0xbe0eb8048804f 0x54400c801f0622 0x119200cc0950082) (w 0x36c04a80190002 0x340264019812a 0x93425784830016 0x11c00a84170096)) (q (w 0x66c03f8117084a 0x9404e80c48017 0x2c098802b00ba 0x4a005c18100fe) (w 0x6c1bc811704fe 0xf541ed804b0336 0x1444108830f0302 0x5400384170016))) (q (q (w 0x1ac21280470022 0x53c06c851d029a 0x10400c80c1005a 0x53406e8022800f) (w 0x640a78151000e 0x84107400782a6 0x4d401f8307006a 0x4dc1b7400b896a)) (q (w 0x2cc065400d8556 0x3414b80d70046 0x53c0cd800b0076 0x63c003814d001e) (w 0x15a003c153000e 0x2e095803101fe 0x116c050831508ad 0x36000846108c6)))) (q (q (q (w 0x11840068315005d 0x37c2338463095e 0x3600083f308b2 0x115c16e84eb03bd) (w 0xc3c188801188c2 0x11a406f83f3001a 0x36000845908ce 0x119c06f801107e5)) (q (w 0x484006401188b2 0x2c01d81170162 0x1c0a7819b02a2 0x5fc02b400b801e) (w 0x62c058400d8256 0x1c005800d029e 0x66c07f80c68017 0x360a681830062))) (q (q (w 0x25c06681470925 0x14418d80050006 0x80401c80748007 0x116c001831508ae) (w 0xf4c1f9828909be 0x14440d581210706 0x119c23180ef0802 0xb1c19d810b08b2)) (q (w 0xec28e80cb0692 0x5340a7800d0336 0x2c0a8800f000e 0xe005818f0002) (w 0x45c07781210021 0x5340cd81510002 0xc187831100f2 0x53c085800b000e))))))) (q (q (q (q (w 0x6a401484c8800b 0x7dc17c400d858e 0x7ac19a8367028a 0x19c006804f014e) (w 0x53c002818d003a 0x534003800f0006 0x47405840038016 0x62c04340058236)) (q (w 0x1540028058800f 0x15400340038006 0xe001819b0a2a 0xa002c18b09a5) (w 0x27a001c153007a 0x48c037400780a6 0x27c0608007082e 0x24427e8016800f))) (q (q (w 0x2b4256400b813e 0x39c04f847102ae 0x5a425c400d8336 0x2b404f800b09b2) (w 0x39c001847105ae 0x212006c00d0336 0x55404680b70012 0x27c0058007001a)) (q (w 0x1e04f81810006 0x2600080730885 0x2e0a1831900f5 0x65c00580730851) (w 0x22005c0010286 0x26021800b0006 0x1da005c00300b5 0xc0ad8157000a)))) (q (w 0xc5c23040058016 0x9c200806d0012 0x119c01e8071000e 0xc0008443000a) (w 0x180730016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1491695 : (runProg 5 (evenMask 217) (s1491695,get4 s1491695 0) p1491695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h31 h55 h56 h59 h61 h78 h79 h92 h96 h97 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1491695 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u56 Z2021 56),Z3924,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z557 79),Z2332,Z4139,(R u79 Z557 79)⟩,⟨(R u82 Z1107 82),(R u56 Z2768 56),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z3632,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩⟩,⟨⟨(R u65 Z129 65),(R Z2115 u97 97),Z4012,(R u65 Z129 65)⟩,⟨(R u79 Z658 79),Z2435,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1222 96),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u98 Z1735 98),Z3759,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z2219 u111 111) u123 123),Z4033,(R u79 Z335 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u82 Z2577 82) 98),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1332 82),Z2978,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1836 98),Z3826,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2266,Z4059,(R u65 Z449 65)⟩,⟨Z967,(R u56 Z2664 56),Z967,Z967⟩,⟨(R u92 Z1444 92),(R (R Z3199 u61 61) u64 64),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u98 Z1942 98),Z3868,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2052,Z3935,(R u65 Z28 65)⟩,⟨(R u92 Z607 92),Z2358,Z4150,(R u92 Z607 92)⟩,⟨(R u82 Z1115 82),Z2789,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 Z1539 96),Z3683,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z2151 98),Z4018,(R u65 Z231 65)⟩,⟨(R (R u78 Z718 78) u80 80),(R (R Z2460 u47 47) u64 64),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1265,(R (R Z2935 u59 59) u61 61),Z1265,Z1265⟩,⟨(R u98 Z1742 98),Z3763,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u79 Z344 79),Z2229,Z4040,(R u79 Z344 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2594,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u92 Z1375 92),Z2997,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z1854,Z3830,Z1854,Z1854⟩⟩,⟨⟨(R Z509 u66 66),Z2276,Z4064,(R Z509 u66 66)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2700,(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1478,Z3222,Z1478,Z1478⟩,⟨(R u98 Z1949 98),Z3878,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩,⟨⟨⟨Z88,Z2076,Z3984,Z88⟩,⟨(R u79 (R u78 Z647 78) 79),Z2363,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1161,(R u127 (R u119 Z2846 119) 127),Z1161,Z1161⟩,⟨(R u78 Z1546 78),Z3719,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2158 98),Z4024,(R u65 Z238 65)⟩,⟨(R (R u78 Z723 78) u80 80),Z2488,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1285,Z2958,Z1285,Z1285⟩,⟨Z1779,Z3784,Z1779,Z1779⟩⟩,⟨⟨Z361,Z2250,Z4047,Z361⟩,⟨(R u82 Z907 82),(R (R Z2619 u55 55) u59 59),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z3017,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z1888,Z3837,Z1888,Z1888⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z2302 u47 47) u61 61),Z4117,(R u79 Z539 79)⟩,⟨Z1069,(R u119 Z2727 119),Z1069,Z1069⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z1982 u47 47) u55 55),Z3901,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2102,Z3998,(R u65 Z125 65)⟩,⟨(R u78 Z652 78),(R u78 Z2368 78),(R u78 Z652 78),(R u78 Z652 78)⟩,⟨(R u56 Z1192 56),(R u127 (R u119 Z2852 119) 127),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z3737,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩⟩,⟨⟨Z310,(R (R Z2191 u47 47) u59 59),Z4028,Z310⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z2537 u97 97),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1323 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1824,Z3801,Z1824,Z1824⟩⟩,⟨⟨(R u65 Z434 65),Z2256,Z4054,(R u65 Z434 65)⟩,⟨Z960,(R Z2644 u123 123),Z960,Z960⟩,⟨(R u96 (R u92 Z1437 92) 96),(R u92 Z3113 92),(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩,⟨(R Z1903 u97 97),Z3861,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2325 u111 111) u125 125),Z4123,(R u79 Z550 79)⟩,⟨Z1076,(R Z2751 u125 125),Z1076,Z1076⟩,⟨Z1500,Z3335,Z1500,Z1500⟩,⟨(R Z2006 u111 111),Z3916,(R Z2006 u111 111),(R Z2006 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u56 Z2031 56),Z3929,(R u65 Z24 65)⟩,⟨Z558,Z2337,Z4142,Z558⟩,⟨(R u82 Z1109 82),Z2778,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1530 96),Z3641,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨Z139,Z2117,Z4014,Z139⟩,⟨(R u79 Z660 79),(R (R Z2456 u47 47) u64 64),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1225 96),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u98 Z1736 98),Z3760,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2221 u111 111) u123 123),Z4034,(R u79 Z340 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u82 Z2583 82) 98),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1341,Z2992,Z1341,Z1341⟩,⟨(R u98 Z1838 98),Z3827,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2268,Z4060,(R u65 Z450 65)⟩,⟨(R u82 Z997 82),(R u56 Z2665 56),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1447,(R (R Z3200 u61 61) u64 64),Z1447,Z1447⟩,⟨(R u98 Z1943 98),Z3873,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2060 u120 120),Z3938,(R u65 Z29 65)⟩,⟨Z618,(R u78 Z2359 78),Z4152,Z618⟩,⟨Z1129,(R Z2802 u120 120),Z1129,Z1129⟩,⟨(R u96 (R u78 Z1540 78) 96),Z3686,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2152 98),Z4020,(R u65 Z232 65)⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1274,Z2946,Z1274,Z1274⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3765,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u79 Z346 79),Z2230,Z4043,(R u79 Z346 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2597,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2998,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1866,Z3831,Z1866,Z1866⟩⟩,⟨⟨Z512,(R (R Z2297 u47 47) u61 61),Z4107,Z512⟩,⟨Z1052,Z2706,Z1052,Z1052⟩,⟨Z1479,(R (R Z3224 u125 125) u128 128),Z1479,Z1479⟩,⟨(R u98 Z1950 98),Z3881,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2077,Z3986,(R u1 Z99 1)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z2364 78),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u119 Z1174 119),(R u127 (R u119 Z2847 119) 127),(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3721,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨(R u78 Z282 78),(R u98 Z2160 98),Z4025,(R u78 Z282 78)⟩,⟨(R u79 Z761 79),Z2499,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1286,(R (R Z2959 u123 123) u125 125),Z1286,Z1286⟩,⟨Z1789,Z3787,Z1789,Z1789⟩⟩,⟨⟨Z382,Z2252,Z4048,Z382⟩,⟨(R u82 Z910 82),(R (R Z2620 u55 55) u59 59),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z3092 u59 59) u64 64),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z1892,Z3858,Z1892,Z1892⟩⟩,⟨⟨(R u79 Z543 79),Z2309,Z4118,(R u79 Z543 79)⟩,⟨Z1070,(R u119 Z2729 119),Z1070,Z1070⟩,⟨(R (R Z1496 u95 95) u125 125),Z3317,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z1983 u47 47) u55 55),Z3902,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2106,Z4000,(R u65 Z126 65)⟩,⟨(R u78 Z653 78),Z2369,(R u78 Z653 78),(R u78 Z653 78)⟩,⟨(R u96 Z1210 96),(R (R u119 Z2855 119) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3738,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z2195 u47 47) u59 59),Z4029,(R u79 Z328 79)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z2538 u97 97),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2965,(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩,⟨(R u98 Z1826 98),Z3803,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2257,Z4055,(R u65 Z443 65)⟩,⟨Z963,Z2647,Z963,Z963⟩,⟨(R u96 (R u92 Z1438 92) 96),(R (R Z3118 u123 123) u128 128),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z1905,Z3862,Z1905,Z1905⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z2326 u111 111) u125 125),Z4126,(R u79 Z551 79)⟩,⟨(R u18 Z1087 18),Z2753,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1507,Z3424,Z1507,Z1507⟩,⟨Z2011,Z3921,Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2039,Z3931,(R u65 Z25 65)⟩,⟨Z562,Z2356,Z4144,Z562⟩,⟨(R u82 Z1113 82),Z2787,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1535,Z3652,Z1535,Z1535⟩⟩,⟨⟨Z159,(R u98 Z2145 98),Z4016,Z159⟩,⟨Z664,(R (R Z2458 u47 47) u64 64),Z664,Z664⟩,⟨(R Z1231 u120 120),Z2912,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u98 Z1737 98),Z3761,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2222 u111 111) u123 123),Z4038,(R u79 Z341 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u82 Z2586 82) 98),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u31 Z1358 31),Z2994,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u98 Z1839 98),Z3828,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2273,Z4062,(R u65 Z452 65)⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2696 u120 120),(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨(R u31 Z1449 31),(R (R Z3201 u61 61) u64 64),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u98 Z1944 98),Z3874,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2064,Z3981,(R u65 Z31 65)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2361,Z4153,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u31 Z1140 31),(R Z2805 u120 120),(R u31 Z1140 31),(R u31 Z1140 31)⟩,⟨(R u96 Z1541 96),Z3716,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2154 98),Z4022,(R u65 Z233 65)⟩,⟨(R (R u78 Z720 78) u80 80),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1280,Z2947,Z1280,Z1280⟩,⟨Z1746,Z3767,Z1746,Z1746⟩⟩,⟨⟨Z349,Z2233,Z4044,Z349⟩,⟨(R u82 Z902 82),(R (R Z2615 u55 55) u59 59),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z3013,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z1867,Z3833,Z1867,Z1867⟩⟩,⟨⟨Z522,(R (R Z2299 u47 47) u61 61),Z4112,Z522⟩,⟨Z1058,(R (R Z2721 u55 55) u61 61),Z1058,Z1058⟩,⟨Z1490,(R (R Z3225 u125 125) u128 128),Z1490,Z1490⟩,⟨Z1958,Z3899,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2093,Z3994,(R u1 Z102 1)⟩,⟨(R u78 Z650 78),(R u78 Z2365 78),(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R Z1176 u95 95),(R u127 (R u119 Z2849 119) 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3733,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z2161 98),Z4026,(R Z296 u66 66)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2512,(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z2960 u123 123) u125 125),(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,⟨Z1792,Z3789,Z1792,Z1792⟩⟩,⟨⟨(R Z401 u80 80),Z2254,Z4049,(R Z401 u80 80)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u119 Z2632 119),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R (R (R Z3094 u28 28) u59 59) u64 64),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R Z1900 u97 97),Z3859,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2323 u111 111) u125 125),Z4119,(R u79 Z544 79)⟩,⟨Z1072,(R u119 Z2738 119),Z1072,Z1072⟩,⟨(R (R Z1497 u95 95) u125 125),Z3325,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z1984 u47 47) u55 55),Z3906,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2112 u97 97),Z4006,(R u65 Z127 65)⟩,⟨(R u79 Z656 79),(R u78 Z2370 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1213 96),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3756,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u79 Z331 79),Z2200,Z4031,(R u79 Z331 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 (R u18 Z2551 18) 34),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2966,(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,⟨(R u98 Z1827 98),Z3808,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z446 65),Z2259,Z4056,(R u65 Z446 65)⟩,⟨Z964,(R u56 Z2652 56),Z964,Z964⟩,⟨(R u96 (R u92 Z1439 92) 96),Z3177,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u98 Z1932 98),Z3863,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z2328 u111 111) u125 125),Z4128,(R u79 Z555 79)⟩,⟨(R u18 Z1089 18),(R u56 Z2755 56),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u96 Z1527 96),Z3488,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u56 Z2019 56),Z3922,(R u56 Z2019 56),(R u56 Z2019 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2042,Z3933,(R u65 Z26 65)⟩,⟨Z565,Z2357,Z4148,Z565⟩,⟨(R u82 Z1114 82),Z2788,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z3680,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z2148 98),Z4017,(R u65 Z221 65)⟩,⟨(R u78 Z707 78),(R (R Z2459 u47 47) u64 64),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1262,(R (R Z2933 u59 59) u61 61),Z1262,Z1262⟩,⟨(R u98 Z1739 98),Z3762,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z343 79),Z2223,Z4039,(R u79 Z343 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u82 Z2587 82) 98),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u92 Z1370 92),Z2995,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z1852,Z3829,Z1852,Z1852⟩⟩,⟨⟨(R u78 Z491 78),Z2275,Z4063,(R u78 Z491 78)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2699 u120 120),(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u31 Z1459 31),Z3221,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u98 Z1948 98),Z3875,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2065,Z3982,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 (R u78 Z646 78) 79),(R u78 Z2362 78),Z4156,(R u79 (R u78 Z646 78) 79)⟩,⟨Z1158,(R u127 (R u119 Z2843 119) 127),Z1158,Z1158⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3718,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2157 98),Z4023,(R u65 Z237 65)⟩,⟨(R (R u78 Z721 78) u80 80),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1282,Z2948,Z1282,Z1282⟩,⟨Z1763,Z3773,Z1763,Z1763⟩⟩,⟨⟨Z353,Z2242,Z4045,Z353⟩,⟨(R u82 Z906 82),(R (R Z2616 u55 55) u59 59),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z3015,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z1886,Z3835,Z1886,Z1886⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z2300 u47 47) u61 61),Z4115,(R Z533 u15 15)⟩,⟨Z1063,(R (R Z2722 u55 55) u61 61),Z1063,Z1063⟩,⟨(R Z1494 u95 95),(R (R Z3226 u125 125) u128 128),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3900,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2096,Z3996,(R u65 Z116 65)⟩,⟨(R u78 Z651 78),Z2367,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨Z1182,(R u127 (R u119 Z2850 119) 127),Z1182,Z1182⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3735,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨Z300,Z2170,Z4027,Z300⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2513,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1319 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z1795 u97 97),Z3791,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R Z403 u80 80),Z2255,Z4053,(R Z403 u80 80)⟩,⟨Z951,(R u119 Z2639 119),Z951,Z951⟩,⟨(R u96 (R u92 Z1433 92) 96),(R (R (R Z3096 u28 28) u59 59) u64 64),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R Z1901 u97 97),Z3860,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨(R u79 Z545 79),(R Z2324 u111 111),Z4122,(R u79 Z545 79)⟩,⟨Z1074,(R u119 Z2739 119),Z1074,Z1074⟩,⟨(R (R Z1499 u95 95) u125 125),Z3328,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u119 Z1987 119),Z3911,(R u119 Z1987 119),(R u119 Z1987 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2114 u97 97),Z4008,(R u65 Z128 65)⟩,⟨(R u79 Z657 79),(R u78 Z2371 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1216 96),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3758,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2217 u111 111) u123 123),Z4032,(R u79 Z334 79)⟩,⟨Z795,(R u34 (R u18 Z2560 18) 34),Z795,Z795⟩,⟨(R u82 Z1331 82),Z2977,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1828 98),Z3810,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2261,Z4058,(R u65 Z447 65)⟩,⟨Z966,(R u56 Z2653 56),Z966,Z966⟩,⟨(R u92 Z1440 92),(R (R Z3198 u61 61) u64 64),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u98 Z1936 98),Z3866,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u79 Z556 79),Z2329,Z4134,(R u79 Z556 79)⟩,⟨(R u82 Z1103 82),(R u56 Z2767 56),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 Z1528 96),Z3496,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2020,Z3923,Z2020,Z2020⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1491695 ok1491695)
